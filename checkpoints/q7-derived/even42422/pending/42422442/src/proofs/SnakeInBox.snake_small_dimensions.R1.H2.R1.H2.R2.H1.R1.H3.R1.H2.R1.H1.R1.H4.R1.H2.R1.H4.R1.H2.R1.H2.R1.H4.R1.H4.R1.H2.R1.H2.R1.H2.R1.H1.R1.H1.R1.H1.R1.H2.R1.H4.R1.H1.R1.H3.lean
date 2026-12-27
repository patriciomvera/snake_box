import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s29222 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 1144019868133081152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027664485213765386246) (lf 1130504670667014152) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108807456308923179341512744) (lf 1062926485121794060) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1122313) (lf 1179683) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 92369580261406) (lf 7315234829) (lf 7315234829)) (node (lf 12396716473473078755400) (lf 10403102742) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584194665) (lf 134151425392676) (lf 7584194665) (lf 7584194665))) (node (node (lf 96217938911371) (lf 900814488306475052) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 9371846801737359360040) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056413) (lf 1130534359494672422) (lf 2056413) (lf 2056413)) (node (lf 8658083953) (lf 8781397866791225835556) (lf 8658083953) (lf 8658083953))) (node (node (lf 14429708439) (lf 14228414548) (lf 14429708439) (lf 14429708439)) (node (lf 4094074925) (lf 900818886621462580) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 1130537662458789992) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 1153040260453302342) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 17046831230) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 698139315498287116) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 140747018862606) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490004101) (lf 85767007789084) (lf 13490004101) (lf 13490004101)) (node (lf 3154468879) (lf 810734799445983262) (lf 3154468879) (lf 3154468879)) (node (lf 134704738771141) (lf 573467) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986896979) (lf 127555697705016) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422740499) (lf 900815587818102830) (lf 3422740499) (lf 3422740499)) (node (lf 12416508055) (lf 8264925065921484406828) (lf 12416508055) (lf 12416508055)) (node (lf 6510321693) (lf 138001863278660) (lf 6510321693) (lf 6510321693)) (node (lf 141304291655872) (lf 9003074047650059616292) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 237595) (lf 16107462768) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 109964048269376) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315)) (lf 3391803))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 7046766601) (lf 92369446043676) (lf 7046766601) (lf 7046766601)) (node (lf 127556839309448) (lf 137998105182220) (lf 127556839309448) (lf 127556839309448)) (node (lf 131957302051044) (lf 9002893894868871446548) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1155085) (lf 864777994370547742) (lf 1155085) (lf 1155085)) (node (lf 7583686701) (lf 9371909846634584522782) (lf 7583686701) (lf 7583686701)) (node (lf 103367511432038939215151174) (lf 16846340214) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 15838576710) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 1080969471201927232) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 963864884029259820) (lf 12953526453) (lf 12953526453)) (node (lf 8523603999) (lf 138004279394374) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 1062950674377605176) (lf 3211529) (lf 3211529))) (node (node (lf 10551960965571011592206) (lf 774706006990356510) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197744825) (lf 117661166649416) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 972852292208869384) (lf 15906709733) (lf 15906709733)) (lf 3260743))) (node (node (node (lf 1006706695) (lf 107212853870620) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962452104) (lf 105563585773596) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827885064449117683724) (lf 1130531059349127182) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114734831) (lf 8560172038198548529174) (lf 17114734831) (lf 17114734831))) (node (node (lf 774698310208405636) (lf 878296496611885096) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308936883) (lf 7084333443002902364200) (lf 16308936883) (lf 16308936883)) (node (lf 119311441764553) (lf 1130534359360454692) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056427) (lf 140751984918616) (lf 2056427) (lf 2056427))) (node (node (lf 47830836371463) (lf 13422362659) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056381) (lf 9371810776238875213870) (lf 2056381) (lf 2056381)) (node (lf 12986944728738600517712) (lf 138004682096720) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 1107993268392165444) (lf 3277079) (lf 3277079))) (node (node (lf 1466531) (lf 94567664287788) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 139652204838996) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 118756651761676) (lf 7986864231) (lf 7986864231)) (lf 3424597)))) (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 88859811084653856798556166) (lf 13422952520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 85221278613512) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404873) (lf 82472901722126) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9740205152082650513412) (lf 139648916652158) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739125925) (lf 7822194193255813709854) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 85222218137622) (lf 14295916691) (lf 14295916691)) (node (lf 7584161873) (lf 11140726822) (lf 7584161873) (lf 7584161873))) (node (node (lf 10671480967) (lf 107213927055404) (lf 10671480967) (lf 10671480967)) (node (lf 103915996881045) (lf 11274911784) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056415) (lf 101165472202808) (lf 2056415) (lf 2056415)) (node (lf 70927023743041) (lf 8560118002699601379364) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 14563860617) (lf 1080981565829988419) (lf 14563860617) (lf 14563860617)) (node (lf 499757) (lf 109963242962996) (lf 499757) (lf 499757)) (node (lf 942147) (lf 1130538762373087342) (lf 942147) (lf 942147)) (node (lf 3227943) (lf 1071975465952673872) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 7084261378811794538524) (lf 7046766631) (lf 7046766631)) (node (lf 57730333810761) (lf 10403020812) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444023324234301610) (lf 9076536752677232869390) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261177481) (lf 1080949679992627228) (lf 110512261177481) (lf 110512261177481)) (node (lf 7449468943) (lf 7822284265248361283614) (lf 7449468943) (lf 7449468943)) (node (lf 9003002018649834406084) (lf 2056272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 13153910852) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 11677319203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454247) (lf 7822230229749414133804) (lf 16577454247) (lf 16577454247)) (node (lf 761933) (lf 1130531062973005892) (lf 761933) (lf 761933)) (node (lf 3195139) (lf 7969876236634862157862) (lf 3195139) (lf 3195139))) (node (node (lf 1269907) (lf 17046986878) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 116561118134336) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 9002749773083725561864) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 774704902915325980) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328511995280900106) (lf 1062934733606715404) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307833233580) (lf 10066984982) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 42333143932933) (lf 107212987531294) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362444841) (lf 9372026940224896368670) (lf 4362444841) (lf 4362444841)) (node (lf 999917878962176150) (lf 1130494776941264932) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1684415537856004198) (lf 17180917830) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 12147990677) (lf 12885450816) (lf 12147990677) (lf 12147990677)) (node (lf 1581241) (lf 1144008871808434220) (lf 1581241) (lf 1581241)) (node (lf 15101321375) (lf 138004682096710) (lf 15101321375) (lf 15101321375)) (node (lf 3326217) (lf 9076770962947600744504) (lf 3326217) (lf 3326217))) (node (node (lf 855771350710796430) (lf 774711504548495400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 14227767372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 972852292208951304) (lf 16443613413) (lf 16443613413)) (lf 3408201))) (node (node (node (lf 1543626759) (lf 107213659177000) (lf 1543626759) (lf 1543626759)) (node (lf 7181017131) (lf 10469605404) (lf 7181017131) (lf 7181017131)) (node (lf 15973728458) (lf 1130493676355878932) (lf 15973728458) (lf 15973728458)) (node (lf 17114718439) (lf 1107967979624726550) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 107213658619944) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 7084360464600666636328) (lf 1482805) (lf 1482805)) (node (lf 123709622493385) (lf 1130504672680280102) (lf 123709622493385) (lf 123709622493385)) (node (lf 1711431637323710524) (lf 140753058660456) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10671546515) (lf 116553870311491) (lf 10671546515) (lf 10671546515)) (node (lf 2056383) (lf 11677564974) (lf 2056383) (lf 2056383)) (node (lf 12987084341976316444752) (lf 138005219033168) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3440925) (lf 8781623064364780814404) (lf 3440925) (lf 3440925))) (node (node (lf 88255274378863047984037892) (lf 864786795630952494) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 131956428636256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 738667309400621068) (lf 7986798631) (lf 7986798631)) (lf 3178841)))) (node (node (node (node (lf 286739) (lf 3178857) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 1179724) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852103) (lf 1130531058946473992) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108474212521) (lf 107761669537806) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 92918464454791) (lf 878294296783290396) (lf 92918464454791) (lf 92918464454791)) (node (lf 846771849111306380) (lf 7084333437505344225310) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 16845668388) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363565) (lf 130853024677926) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 79724190736521) (lf 1080971124496269356) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 9371909852132142661672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728667) (lf 1044936279022436408) (lf 1728667) (lf 1728667)) (node (lf 8657838145) (lf 972867685371658276) (lf 8657838145) (lf 8657838145))) (node (node (lf 14564139157) (lf 1144031961552699459) (lf 14564139157) (lf 14564139157)) (node (lf 12953559197) (lf 12080218164) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 90169080578056) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 1062977062656868432) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 7895918118056491204636) (lf 3825541157) (lf 3825541157)) (node (lf 99135754527527676485877828) (lf 1130494775330652172) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7584194605) (lf 9932685332) (lf 7584194605) (lf 7584194605))) (node (node (lf 1006739467) (lf 10469531676) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 109961766567966) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 16846225512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706483601589) (lf 129755526299716) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29139004465157) (lf 900818886352986164) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107989974287270038) (lf 7822284272944942678060) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101304989) (lf 1130537660042870852) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 9003074048749571244070) (lf 3293443) (lf 3293443))) (node (node (lf 10478164998020038606860) (lf 783712106733486108) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564831) (lf 131954281152576) (lf 1564831) (lf 1564831)) (node (lf 7047258181) (lf 828737103596027912) (lf 7047258181) (lf 7047258181)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 9371720694350722990108) (lf 128105521160357) (lf 128105521160357)) (node (lf 42336231399437) (lf 1098963530625744908) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324271) (lf 6125057705276382412822) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95117487743115) (lf 1080953531370700830) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369155862459154472) (lf 7379472340983537303592) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1108007568553951382) (lf 1130511269615927332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310421719) (lf 15972810832) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14295670933) (lf 109956263641123) (lf 14295670933) (lf 14295670933)) (node (lf 12416622761) (lf 117659287601196) (lf 12416622761) (lf 12416622761)) (node (lf 2089183) (lf 138005219033158) (lf 2089183) (lf 2089183)) (node (lf 3162383) (lf 1062957271447289924) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 92368641032232) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 15033172044) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1098953083654373384) (lf 16443547813) (lf 16443547813)) (lf 3440973))) (node (node (node (lf 4765048839) (lf 109964250185800) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 123155772080156) (lf 11745452171) (lf 11745452171)) (node (lf 15973728398) (lf 85222083837972) (lf 15973728398) (lf 15973728398)) (node (lf 1974385) (lf 91270471270436) (lf 1974385) (lf 1974385))) (node (node (lf 1215997190170861574) (lf 1080956280485314600) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 64324987412517) (lf 8265006128515753967656) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008925627905638600) (lf 137999849930790) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 14093889002892771967038) (lf 135255903092846) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1302679) (lf 123158389325900) (lf 1302679) (lf 1302679)) (node (lf 1400987) (lf 117659421818926) (lf 1400987) (lf 1400987)) (node (lf 123709958095064) (lf 1130534362850115672) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359007) (lf 127550328799302) (lf 3359007) (lf 3359007))) (node (node (lf 125905692598437) (lf 11678122030) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 1130480481410842632) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 882782498147827724) (lf 15638257831) (lf 15638257831)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 14362476630) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 1130534357481406472) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855486620552901755048) (lf 129751902421006) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731907717) (lf 810733699330375708) (lf 9731907717) (lf 9731907717)) (node (lf 8707709974640019669132) (lf 8264925058224903012382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762089264516544363790356) (lf 16845832248) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753663541484) (lf 107764488110136) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731948684) (lf 13087637548) (lf 9731948684) (lf 9731948684)) (node (lf 9002857885867424645268) (lf 131952670539816) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 1130538758749208632) (lf 1810525) (lf 1810525)) (node (lf 141304358772929) (lf 8707836070477622345764) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 118759605059732) (lf 15033720928) (lf 118759605059732) (lf 118759605059732)) (node (lf 1564735) (lf 131953475846196) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 9127378952) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 1153056753127964752) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 7379454319987958022172) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 1130511268005314572) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 134150351650836) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 1144021518205829148) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 1144001175227039774) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 16846274670) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706416484532) (lf 140750642741316) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 10182981059645083369476) (lf 1144013272338382900) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 900814488574951468) (lf 1515577) (lf 1515577)) (node (lf 8523620447) (lf 16844980294) (lf 8523620447) (lf 8523620447)) (node (lf 3482023) (lf 101160439038008) (lf 3482023) (lf 3482023))) (node (node (lf 990878240020267148) (lf 1080949682140479516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325151) (lf 7896161336625625464904) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 8560172030501967134728) (lf 7315693605) (lf 7315693605)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468516) (lf 8855247889082935050268) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928820162573) (lf 1153006726154289164) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194347) (lf 828744799506333718) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293082253) (lf 13087522846) (lf 95118293082253) (lf 95118293082253)) (node (lf 7717953587) (lf 8264916056523206393896) (lf 7717953587) (lf 7717953587)) (node (lf 53332287348809) (lf 1044925283906158628) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783959) (lf 127557845188696) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136283269) (lf 963880277192015939) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 131952938975276) (lf 1564861) (lf 1564861)) (node (lf 53332690018385) (lf 127553751547984) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 1044942872669454404) (lf 3195157) (lf 3195157))) (node (node (lf 417827) (lf 783720902826508332) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 17046683724) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 9003074032256896827400) (lf 7449944167) (lf 7449944167)) (lf 3211601))) (node (node (node (lf 10134610055) (lf 117657408553027) (lf 10134610055) (lf 10134610055)) (node (lf 3020251149) (lf 6420223629252828135454) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192781) (lf 1130531059751780372) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211049) (lf 11006509092) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731956871) (lf 810742494416699427) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864341) (lf 7896107275837910876200) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765570287955020955674) (lf 1130531060959739942) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445881521099733975230) (lf 6789149506826970382372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1761431) (lf 1597516) (lf 1761431) (lf 1761431)) (node (lf 4362575925) (lf 131953073193006) (lf 4362575925) (lf 4362575925)) (node (lf 140752589652184) (lf 1130533264412213352) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178789) (lf 135247849717830) (lf 3178789) (lf 3178789))) (node (node (lf 125906229502117) (lf 1144013271063314484) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 738675560167014408) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 1044912086343794700) (lf 1908841) (lf 1908841)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 8412526037914533249156) (lf 109960827076680) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736542807803314182) (lf 882790748243132424) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282128667113555558440) (lf 1098955282677628940) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1188972292462395396) (lf 1335440) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926403915789) (lf 6420241643651337650206) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 16845553686) (lf 1728595) (lf 1728595)) (node (lf 70926084186193) (lf 135250937036836) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10671480971) (lf 900827139401121836) (lf 10671480971) (lf 10671480971)) (node (lf 101716973625493) (lf 954855485617045544) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810587) (lf 1098969578946330662) (lf 1810587) (lf 1810587)) (node (lf 8658083937) (lf 9002758795676143108132) (lf 8658083937) (lf 8658083937))) (node (node (lf 10134659209) (lf 14227767363) (lf 10134659209) (lf 10134659209)) (node (lf 4094074909) (lf 7822320306140008218676) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 1153059508886437992) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 1108013059601662022) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 6346391615862070296604) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 1130484879725854732) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960523) (lf 6125057700878335901710) (lf 7449960523) (lf 7449960523))) (node (node (lf 110512261111941) (lf 107212853313564) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468971) (lf 98966650126366) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 1269830) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 129754720993336) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 95662612439086) (lf 10134659219) (lf 10134659219)) (node (lf 16577405095) (lf 95669054717996) (lf 16577405095) (lf 16577405095)) (node (lf 6241820749) (lf 972885282054144068) (lf 6241820749) (lf 6241820749)) (node (lf 141303352131776) (lf 9445831934216913190948) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 253979) (lf 16107044931) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 954868679756578880) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 134149546344456) (lf 1925283) (lf 1925283)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335525) (lf 6420241642551826022428) (lf 101716168335525) (lf 101716168335525)) (node (lf 127557845983368) (lf 972862741059141644) (lf 127557845983368) (lf 127557845983368)) (node (lf 1080994218402152620) (lf 1098959680724140052) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 24740957888523) (lf 878307491057238046) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362461225) (lf 123155906297886) (lf 4362461225) (lf 4362461225)) (node (lf 103366625961301253300994070) (lf 17181139072) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975260759) (lf 15972810822) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117108525670547) (lf 1080971125838446656) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622761) (lf 1008900880974053420) (lf 12416622761) (lf 12416622761)) (node (lf 15101321431) (lf 129752774836294) (lf 15101321431) (lf 15101321431)) (node (lf 3227913) (lf 1071957873766563896) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613777399830) (lf 86871082893342) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197728441) (lf 123158724870216) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 1044909887320539144) (lf 16443580645) (lf 16443580645)) (lf 3293511))) (node (node (node (lf 1543577607) (lf 89620802043934) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 900805692481929244) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 9932333076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735727) (lf 82468741365782) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 774704907479523466) (lf 783718705078321192) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1466515) (lf 7379481348182792060968) (lf 1466515) (lf 1466515)) (node (lf 14564384981) (lf 1130537657895387172) (lf 14564384981) (lf 14564384981)) (node (lf 8658002029) (lf 129757942218856) (lf 8658002029) (lf 8658002029))) (node (node (lf 1252047977422446610) (lf 13422362691) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1564851) (lf 8855337970971087274030) (lf 1564851) (lf 1564851)) (node (lf 12987084341976450695256) (lf 134150821412944) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3326231) (lf 1153029265336959044) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 1080958478233501740) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 123159664394326) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 129751768203276) (lf 7449927751) (lf 7449927751)) (lf 3539285)))) (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 10847144904496058220550) (lf 1144024266179592264) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 48933166964805) (lf 137997836746760) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789404841) (lf 90169483231246) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1188989886728839174) (lf 734173611149213724) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 103915460010125) (lf 8264916051025648255006) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 137998776270870) (lf 14430134419) (lf 14430134419)) (node (lf 8657969233) (lf 118758396592166) (lf 8657969233) (lf 8657969233))) (node (node (lf 11745222791) (lf 954857684640038947) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460757) (lf 8855392010868080934952) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826971) (lf 101165472284728) (lf 1826971) (lf 1826971)) (node (lf 70927023611969) (lf 882795691616272420) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14564139159) (lf 14362632278) (lf 14564139159) (lf 14564139159)) (node (lf 499741) (lf 9371846808334429126708) (lf 499741) (lf 499741)) (node (lf 106994141370981130044981282) (lf 630578719320277000) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260711) (lf 1098997064119550032) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3309935) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 7379409283991684235292) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852041) (lf 738675560435449868) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 8559964871516177481748) (lf 1941613) (lf 1941613))) (node (node (lf 13490266249) (lf 1080971123422527516) (lf 13490266249) (lf 13490266249)) (node (lf 96218744414351) (lf 7896071241543333707806) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117540287063797563540) (lf 14496784472) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679253) (lf 13153992772) (lf 7852679253) (lf 7852679253))) (node (node (lf 1220629) (lf 11678277678) (lf 1220629) (lf 1220629)) (node (lf 16577257623) (lf 8855247897879028072492) (lf 16577257623) (lf 16577257623)) (node (lf 6241755165) (lf 1062957274601717828) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 972868784883286054) (lf 3219847) (lf 3219847))) (node (node (lf 1269899) (lf 17046683715) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 9371900858127027437632) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 747672310303211528) (lf 1876069) (lf 1876069)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 7822194192156302082076) (lf 128105521160359) (lf 128105521160359)) (node (lf 1925323) (lf 1130533258238197772) (lf 1925323) (lf 1925323)) (node (lf 131957302001836) (lf 118757322850326) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 42334217805837) (lf 954849988058832926) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583670313) (lf 139648580960286) (lf 7583670313) (lf 7583670313)) (node (lf 9076798002144061571222) (lf 828752501791981604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1684415537856004182) (lf 14496235600) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 14295474325) (lf 13087801408) (lf 14295474325) (lf 14295474325)) (node (lf 1515689) (lf 8855392013067104190508) (lf 1515689) (lf 1515689)) (node (lf 1827031) (lf 134150821412934) (lf 1827031) (lf 1827031)) (node (lf 3178765) (lf 9445831945212029468728) (lf 3178765) (lf 3178765))) (node (node (lf 999886538786652302) (lf 783718703803252776) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922748) (lf 1144030862041055308) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676933) (lf 1044909887320621064) (lf 15906676933) (lf 15906676933)) (lf 3244363))) (node (node (node (lf 2617368583) (lf 94568939913260) (lf 2617368583) (lf 2617368583)) (node (lf 11745468587) (lf 1144000075715411996) (lf 11745468587) (lf 11745468587)) (node (lf 14899822734) (lf 747682760227078164) (lf 14899822734) (lf 14899822734)) (node (lf 16040911023) (lf 8560262110191096102934) (lf 16040911023) (lf 16040911023))) (node (node (lf 25840603750411) (lf 954870334661230632) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638579221) (lf 7379508369780556333096) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272277) (lf 882796796832153638) (lf 15101272277) (lf 15101272277)) (node (lf 2089087) (lf 134156257230956) (lf 2089087) (lf 2089087))) (node (node (lf 1237139) (lf 116561319460940) (lf 1237139) (lf 1237139)) (node (lf 1466539) (lf 116559910174766) (lf 1466539) (lf 1466539)) (node (lf 141302345490649) (lf 140747891277904) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473693) (lf 9002983993249698086980) (lf 3473693) (lf 3473693))) (node (node (lf 88255274414891845003001860) (lf 95667175915566) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 139653010145376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 7969732107153134878732) (lf 6912794663) (lf 6912794663)) (lf 3277145)))) (node (node (node (node (lf 548883) (lf 3211625) (lf 548883) (lf 548883)) (node (lf 11342766215) (lf 139647641436236) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874311) (lf 1062934733338279944) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789159081) (lf 9530114062) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110510650499207) (lf 774704902311346204) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877763674276) (lf 7379481342685233922078) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610133) (lf 11141341222) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419363561) (lf 134151559610406) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 79724123619464) (lf 11543085091) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 8855446054063609479208) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056395) (lf 1130531062167699512) (lf 2056395) (lf 2056395)) (node (lf 70926084087873) (lf 1044925280483328036) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 14564139145) (lf 1144031966183538774) (lf 14564139145) (lf 14564139145)) (node (lf 12685058221) (lf 116560312827956) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 91268592222216) (lf 1876163) (lf 1876163)) (node (lf 3178801) (lf 1099008059235991632) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 2751766537) (lf 86871887822876) (lf 2751766537) (lf 2751766537)) (node (lf 99135164195684672269221896) (lf 828747552983023628) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129722466349) (lf 9932767252) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5033287691) (lf 13087506460) (lf 5033287691) (lf 5033287691)) (node (lf 855780147877691534) (lf 954849988058906654) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834291348) (lf 15838961772) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134705544077493) (lf 130855037943876) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190509573) (lf 963869282075697204) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107986675349635222) (lf 8265006130714777223212) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14832803997) (lf 1130538759554515012) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 882806687403638840) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663780156267462668) (lf 864776900026302492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2089151) (lf 139650862661696) (lf 2089151) (lf 2089151)) (node (lf 7047258149) (lf 882780298453483528) (lf 7047258149) (lf 7047258149)) (lf 3227973))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 8855220867485170778140) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710733) (lf 1130537656284774412) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291503) (lf 6789140491931134230550) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95118293049483) (lf 1080950779504255006) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369155863667130408) (lf 774711499985092648) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1777753) (lf 90170355925028) (lf 1777753) (lf 1777753)) (node (lf 17114783987) (lf 16375513168) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516339626117) (lf 109962102145096) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526441) (lf 8855446056262632734764) (lf 12953526441) (lf 12953526441)) (node (lf 1826975) (lf 140747891277894) (lf 1826975) (lf 1826975)) (node (lf 3244303) (lf 1098986069003124804) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 1080956279210246184) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1144037459110920268) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1107960283043332104) (lf 15369543845) (lf 15369543845)) (lf 3457357))) (node (node (node (lf 9597689991) (lf 9664299075) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 131951865233436) (lf 15772016811) (lf 15772016811)) (node (lf 130856783528078) (lf 85222083919892) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856946257) (lf 101166076067876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96216999387275) (lf 11275624488) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987412501) (lf 105564391079976) (lf 64324987412501) (lf 64324987412501)) (node (lf 778333) (lf 91269867634726) (lf 778333) (lf 778333)) (node (lf 141304358953199) (lf 135256305746036) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14429708439) (lf 131954482479180) (lf 14429708439) (lf 14429708439)) (node (lf 2056363) (lf 9371909855430677545006) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942040) (lf 1130537661385048152) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408159) (lf 129749620490310) (lf 3408159) (lf 3408159))) (node (node (lf 99517145063557) (lf 1144009972528431150) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111478853765) (lf 698136016694919176) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 7969876222341210996748) (lf 16577847527) (lf 16577847527)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 15033565280) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 1130537656016338952) (lf 57729259986953) (lf 57729259986953)) (node (lf 1049465172316979368) (lf 130851414065166) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 92918464454789) (lf 864776894858919964) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062952877763625100) (lf 8855220868584682405918) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632852) (lf 13153894427) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541480) (lf 12348604472) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731948680) (lf 1144021519279570988) (lf 9731948680) (lf 9731948680)) (node (lf 12416606375) (lf 139649252048936) (lf 12416606375) (lf 12416606375)) (node (lf 6510321749) (lf 107762541969476) (lf 6510321749) (lf 6510321749)) (node (lf 141303419248833) (lf 9076770951952484466724) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 972878684649324680) (lf 15033172035) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362592303) (lf 139650057355316) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 9127460872) (lf 1892547) (lf 1892547)) (node (lf 3211577) (lf 9076843038133824847960) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630585349) (lf 3277175) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 7895963154052764991516) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 85221546967052) (lf 128107668906121) (lf 128107668906121)) (node (lf 110016382146554406048989228) (lf 135249863294996) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 756694358199435294) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 116558836432926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254295) (lf 16375513115) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 655430) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10537312403) (lf 954868679756505152) (lf 10537312403) (lf 10537312403)) (node (lf 35737953542185) (lf 7896107278036934131756) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338079) (lf 118757658394694) (lf 6510338079) (lf 6510338079)) (node (lf 3514795) (lf 972878680487936056) (lf 3514795) (lf 3514795))) (node (node (lf 990895282651873428) (lf 10470162460) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581121) (lf 8855392028460266979400) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 8707745983091911983112) (lf 7852564549) (lf 7852564549)) (lf 3162439))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 1044928033423917192) (lf 98966515908636) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551661581) (lf 16845488142) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090799) (lf 7969822184643240591382) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95118293049477) (lf 1144003926154002462) (lf 95118293049477) (lf 95118293049477)) (node (lf 11289920812058490978322) (lf 8855211866882985787432) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 53332287332425) (lf 1130531060825522212) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280365782) (lf 130856380121176) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7822230220957683957892) (lf 1080973872671359048) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548467) (lf 139649520484396) (lf 1548467) (lf 1548467)) (node (lf 53332555800657) (lf 138004279394384) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277077) (lf 1062957271447371844) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 810742500590780460) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 117661971955796) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 90169349013516) (lf 7986815079) (lf 7986815079)) (lf 3244369))) (node (node (node (lf 11208351879) (lf 131952335257712) (lf 11208351879) (lf 11208351879)) (node (lf 7315234859) (lf 7084306415907579953182) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192777) (lf 1130533258775068692) (lf 62128917192777) (lf 62128917192777)) (node (lf 8657969263) (lf 118758262374436) (lf 8657969263) (lf 8657969263))) (node (node (lf 96217938927759) (lf 810742501865848876) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 8265042157312772997160) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827037) (lf 1062940781927301158) (lf 1827037) (lf 1827037)) (node (lf 9445881521099197104318) (lf 747687702794911780) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10671546515) (lf 139646433067075) (lf 10671546515) (lf 10671546515)) (node (lf 4362575917) (lf 139649654702126) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 1071984265065775208) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 140746078945350) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436549) (lf 105562780565568) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 1130493675550572552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129453998121) (lf 1062926485121712140) (lf 62129453998121) (lf 62129453998121)) (lf 3375457))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 963880281084444744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 1130511267736879112) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960348811304) (lf 8560262104693537964044) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1188989884648439812) (lf 1179715) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90673421238057828838834188) (lf 6641602572536254922782) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 1130511268676403222) (lf 5839167571) (lf 5839167571)) (node (lf 8657969261) (lf 140748495257636) (lf 8657969261) (lf 8657969261))) (node (node (lf 11745222795) (lf 94568939356204) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 1008898681950797864) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827027) (lf 882806692436803640) (lf 1827027) (lf 1827027)) (node (lf 8658083905) (lf 9445480653445977653284) (lf 8658083905) (lf 8658083905))) (node (node (lf 14563860629) (lf 14228676692) (lf 14563860629) (lf 14563860629)) (node (lf 499765) (lf 7896107282434980642868) (lf 499765) (lf 499765)) (node (lf 843843) (lf 1130534364192292972) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 1044953867785797712) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 3825541159) (lf 6420178592157042720796) (lf 3825541159) (lf 3825541159)) (node (lf 48933166948361) (lf 698140415009931276) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 738668408912248846) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342585993) (lf 954848888547205148) (lf 11342585993) (lf 11342585993)) (node (lf 3154436111) (lf 7379562407478526738462) (lf 3154436111) (lf 3154436111)) (node (lf 121510330671253) (lf 2056262) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 135252279214136) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 107214061273134) (lf 12013707411) (lf 12013707411)) (node (lf 16577405079) (lf 7084360466799689891884) (lf 16577405079) (lf 16577405079)) (node (lf 761941) (lf 1130522266879852612) (lf 761941) (lf 761941)) (node (lf 3162371) (lf 8560118003799113007142) (lf 3162371) (lf 3162371))) (node (node (lf 1286299) (lf 16107724912) (lf 1286299) (lf 1286299)) (node (lf 8523341855) (lf 1008911876090331200) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 135249057988616) (lf 1990851) (lf 1990851)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 6641602571436743295004) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874296242312) (lf 1044920335097200652) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080994218402152620) (lf 90170020102166) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 42333143932939) (lf 900806791725080606) (lf 42333143932939) (lf 42333143932939)) (node (lf 7583686697) (lf 9371954882630858309662) (lf 7583686697) (lf 7583686697)) (node (lf 103367511432038939215151126) (lf 17181925504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975162455) (lf 16375513158) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117110136283283) (lf 12885426211) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515701) (lf 1080958476085723180) (lf 1515701) (lf 1515701)) (node (lf 1843423) (lf 138004547862598) (lf 1843423) (lf 1843423)) (node (lf 3260681) (lf 1098979471933440056) (lf 3260681) (lf 3260681))) (node (node (lf 10551960982613777399822) (lf 10604380190) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304824) (lf 131954818023496) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 1062924286098456584) (lf 15638241477) (lf 15638241477)) (lf 3342663))) (node (node (node (lf 2617319431) (lf 86871082819614) (lf 2617319431) (lf 2617319431)) (node (lf 3154485291) (lf 109961632350236) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 10403086356) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194287) (lf 1044917583901933590) (lf 16175194287) (lf 16175194287))) (node (node (lf 774704907278172292) (lf 810740302842593320) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1990835) (lf 8264925063722461151272) (lf 1990835) (lf 1990835)) (node (lf 15101272279) (lf 1130538757407031332) (lf 15101272279) (lf 15101272279)) (node (lf 1711438234930348092) (lf 134155988795496) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 1252047976952643590) (lf 13423370312) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1564843) (lf 109962840309806) (lf 1564843) (lf 1564843)) (node (lf 12987084341976450695248) (lf 138005084799056) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3375389) (lf 8560262135479863541828) (lf 3375389) (lf 3375389))) (node (node (lf 29140078370853) (lf 11543904300) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412128261) (lf 131955757547606) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 135249326424076) (lf 7449927719) (lf 7449927719)) (lf 3359063)))) (node (node (node (node (lf 548871) (lf 3309923) (lf 548871) (lf 548871)) (node (lf 10847144907794593103878) (lf 116557896908876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 1130522262853320712) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 91268994875406) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1188989886728839172) (lf 711654507528044572) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 130304812884133) (lf 8855211861385427648542) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 11006148635) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991999184976) (lf 127554489745446) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745353871) (lf 1008900885470511148) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 116559507521576) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 138001057972280) (lf 1728715) (lf 1728715)) (node (lf 8657969249) (lf 7969876235535350530084) (lf 8657969249) (lf 8657969249))) (node (node (lf 12416360585) (lf 14362001475) (lf 12416360585) (lf 12416360585)) (node (lf 12953559221) (lf 954862082686812212) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 630578719991365640) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 1108004263508508752) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 711654508132024348) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 1130493675819008012) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742797) (lf 90169885884436) (lf 7315742797) (lf 7315742797))) (node (node (lf 7379454313395251101828) (lf 10469269532) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403384971431) (lf 8855301933377975222302) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834406036) (lf 16846094424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852433461) (lf 118760409858116) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004465171) (lf 11677491246) (lf 29139004465171) (lf 29139004465171)) (node (lf 855785096216887446) (lf 98967589650476) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 761885) (lf 1130533261996294212) (lf 761885) (lf 761885)) (node (lf 3227907) (lf 972868784883367974) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 117660629778496) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 9002758780282980319240) (lf 7315726437) (lf 7315726437)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 8855211860285916020764) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663115) (lf 1071941932861472780) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 134150485868566) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270128132100) (lf 963857187447791646) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583834157) (lf 6641602578033813061672) (lf 7583834157) (lf 7583834157)) (node (lf 1108004270019068054) (lf 1130504672546062372) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1684411689229664342) (lf 15570108496) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 12147925125) (lf 1144019866924638272) (lf 12147925125) (lf 12147925125)) (node (lf 106115288703145) (lf 116559775957036) (lf 106115288703145) (lf 106115288703145)) (node (lf 17114587351) (lf 138005084799046) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 107757508804676) (lf 3195149) (lf 3195149))) (node (node (lf 999903581552459926) (lf 864783497096069160) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 14362001484) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676901) (lf 1062924286098538504) (lf 15906676901) (lf 15906676901)) (lf 3293515))) (node (node (node (lf 4764852231) (lf 95668451541038) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 116558702215196) (lf 11611234443) (lf 11611234443)) (node (lf 15973564558) (lf 1130504671472320532) (lf 15973564558) (lf 15973564558)) (node (lf 17114718383) (lf 8707908120375079010326) (lf 17114718383) (lf 17114718383))) (node (node (lf 25840603750407) (lf 963862685005930536) (lf 25840603750407) (lf 25840603750407)) (node (lf 64325255864371) (lf 8855247895680004816936) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564368585) (lf 1130511269750145062) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893308969054) (lf 135255768875116) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 14429642899) (lf 117653516156995) (lf 14429642899) (lf 14429642899)) (node (lf 1466523) (lf 8265105211006091182126) (lf 1466523) (lf 1466523)) (node (lf 141302345474265) (lf 1044953871208480856) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490077) (lf 9445705851019532632132) (lf 3490077) (lf 3490077))) (node (node (lf 99517413531813) (lf 954858788178526254) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 139654083887216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 828739302619283468) (lf 16040927463) (lf 16040927463)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 14228258900) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453641) (lf 1130533257969762312) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080992019110461640) (lf 118756785979406) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11342520455) (lf 783712101566103580) (lf 11342520455) (lf 11342520455)) (node (lf 1062944631225090188) (lf 783713201681711134) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 16845684774) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 135251071254566) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79724123619464) (lf 11544059948) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002839869819446395028) (lf 123156577386536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1663131) (lf 1130533261190987832) (lf 1663131) (lf 1663131)) (node (lf 141304358904033) (lf 1062939679261245476) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 101165137297544) (lf 1080987066810892384) (lf 101165137297544) (lf 101165137297544)) (node (lf 12685058205) (lf 117659824472116) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 101164197019656) (lf 1876131) (lf 1876131)) (node (lf 3244337) (lf 1153051255569743952) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3162487) (lf 872488965) (lf 872488965)) (node (lf 7046766629) (lf 9371657643955939688476) (lf 7046766629) (lf 7046766629)) (node (lf 128107668906181) (lf 1130504670935449612) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693645) (lf 118757188632596) (lf 7315693645) (lf 7315693645))) (node (node (lf 9597722763) (lf 1144003926019784732) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 1080950779504328734) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 16846258284) (lf 1761367) (lf 1761367)) (node (lf 134706416615636) (lf 134153572876356) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 46732801187861) (lf 12080930868) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974287171734) (lf 8855301941074556616748) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1826911) (lf 1153029267149291588) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 7969876246530466807864) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 900805697045331996) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819226783) (lf 1080973869248512072) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 882780299124572168) (lf 7852630117) (lf 7852630117)) (lf 3260741))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 95667980976156) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162629) (lf 1107970729880502284) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584177088541573222) (lf 738672806958759958) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 86321394720901) (lf 10940039198) (lf 86321394720901) (lf 86321394720901)) (node (lf 1369155863667114024) (lf 7822194198753371848744) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 53332287348821) (lf 137999715713060) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323415) (lf 16509747280) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117108525670533) (lf 109964249628744) (lf 117108525670533) (lf 117108525670533)) (node (lf 417835) (lf 123156845821996) (lf 417835) (lf 417835)) (node (lf 17114587295) (lf 118757658394704) (lf 17114587295) (lf 17114587295)) (node (lf 3326223) (lf 1153029265336877124) (lf 3326223) (lf 3326223))) (node (node (lf 319523) (lf 11275468840) (lf 319523) (lf 319523)) (node (lf 614467) (lf 16107044940) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 8560262102494514708488) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490125))) (node (node (node (lf 10134560903) (lf 13087408204) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 139648446742556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 137998642053140) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211053) (lf 107763145932836) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731956875) (lf 13087604776) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 900812289551695912) (lf 31339638464533) (lf 31339638464533)) (node (lf 761931) (lf 137999850012710) (lf 761931) (lf 761931)) (node (lf 141304358953151) (lf 140753863966836) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1237127) (lf 1335372) (lf 1237127) (lf 1237127)) (node (lf 9224227824150015983770) (lf 123156980039726) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668572) (lf 1153059507812696152) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490079) (lf 130849266335814) (lf 3490079) (lf 3490079))) (node (node (lf 125905424130181) (lf 900818891184865332) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276696404162) (lf 10402988040) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911015) (lf 76971183226892) (lf 16040911015) (lf 16040911015)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 16107307120) (lf 1384489) (lf 1384489)) (node (lf 48933703852101) (lf 1130538755527983112) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080992019110232232) (lf 134149948997646) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 110510650499205) (lf 900805692213452828) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 95668115193886) (lf 1433647) (lf 1433647)) (node (lf 102762974726246480931749908) (lf 13154607172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753663525096) (lf 12348686392) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731932296) (lf 810743601377476654) (lf 9731932296) (lf 9731932296)) (node (lf 12416606359) (lf 7084333445201925619756) (lf 12416606359) (lf 12416606359)) (node (lf 6510321741) (lf 138001863196740) (lf 6510321741) (lf 6510321741)) (node (lf 141304291786976) (lf 8707908128071660404772) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 118759605059720) (lf 15033983072) (lf 118759605059720) (lf 118759605059720)) (node (lf 4362592287) (lf 7896107289032050409536) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 118756383326216) (lf 1892515) (lf 1892515)) (node (lf 3277113) (lf 9003083094431732973676) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409392645) (lf 3342711) (lf 1409392645) (lf 1409392645)) (node (lf 3825541129) (lf 8264898035527627112476) (lf 3825541129) (lf 3825541129)) (node (lf 127557845983428) (lf 137998105100300) (lf 127557845983428) (lf 127557845983428)) (node (lf 132507057873069) (lf 7969732111551181389844) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624270987) (lf 774706001822973982) (lf 13624270987) (lf 13624270987)) (node (lf 3154485289) (lf 8855401012569777553438) (lf 3154485289) (lf 3154485289)) (node (lf 65426781003799) (lf 16846323828) (lf 65426781003799) (lf 65426781003799)) (node (lf 1103514964915290292) (lf 14496235590) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12147925139) (lf 963875879145463872) (lf 12147925139) (lf 12147925139)) (node (lf 171527639564328) (lf 109962706092076) (lf 171527639564328) (lf 171527639564328)) (node (lf 8523604055) (lf 138003205521478) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 1107986671322316856) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651873420) (lf 1144000076923781148) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8657575993) (lf 116561655005256) (lf 8657575993) (lf 8657575993)) (node (lf 7852564517) (lf 9002893888271801679880) (lf 7852564517) (lf 7852564517)) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 1335363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8560118005452542083208) (lf 7822284264148849655836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939109294114947140) (lf 828747553117241358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194343) (lf 8560117995003019984918) (lf 16175194343) (lf 16175194343))) (node (node (lf 6346382602072256233604) (lf 1144021518340046878) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482931) (lf 94569274638376) (lf 1482931) (lf 1482931)) (node (lf 1549287205854937160) (lf 1062939682415673380) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2089211) (lf 134154915053656) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 1080973869248479299) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 98967723868206) (lf 1548459) (lf 1548459)) (node (lf 70925010280529) (lf 129752774836304) (lf 70925010280529) (lf 70925010280529)) (node (lf 3162391) (lf 1071964470836330564) (lf 3162391) (lf 3162391))) (node (node (lf 1368227) (lf 864785696119324716) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 123159530176596) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 107761535320076) (lf 7047274567) (lf 7047274567)) (lf 3375445))) (node (node (node (lf 11208417415) (lf 131951059927107) (lf 11208417415) (lf 11208417415)) (node (lf 3020201997) (lf 7379454321087469649950) (lf 3020201997) (lf 3020201997)) (node (lf 1513271052884082760) (lf 1130537656821645332) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7584211025) (lf 127554355527716) (lf 7584211025) (lf 7584211025))) (node (node (lf 10671497359) (lf 864785697394393132) (lf 10671497359) (lf 10671497359)) (node (lf 93089501971846011145191444) (lf 8855337967672552390696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810643) (lf 1130533259983028262) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 7969741127546529169444) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14429642899) (lf 139651063988300) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 864790089602433076) (lf 4362575901) (lf 4362575901)) (node (lf 942181) (lf 1130534363923857512) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 1044953867785797702) (lf 3227941) (lf 3227941))) (node (node (lf 6641602578041397330052) (lf 1080969473349779520) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276495052932) (lf 747682759421771784) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960349040712) (lf 972854491232206860) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408225))))) (node (node (node (node (node (lf 548869) (lf 3162467) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1080973871396290632) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 137997836664840) (lf 1646665) (lf 1646665)) (node (lf 13282160193960214593576) (lf 8707836057283482812428) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9740205152082650513412) (lf 1597584) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 95119232770189) (lf 7084324430306089467934) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 85222218055702) (lf 14430150867) (lf 14430150867)) (node (lf 7584194641) (lf 107763280150566) (lf 7584194641) (lf 7584194641))) (node (node (lf 96217938911367) (lf 94563100811308) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 1080956277062467624) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827019) (lf 1130511270958104632) (lf 1827019) (lf 1827019)) (node (lf 70927023743073) (lf 7969822192339821985828) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 12416376969) (lf 1144030862041055299) (lf 12416376969) (lf 12416376969)) (node (lf 4094009373) (lf 8855337974269622157364) (lf 4094009373) (lf 4094009373)) (node (lf 942187) (lf 1130537662727225452) (lf 942187) (lf 942187)) (node (lf 3211559) (lf 1062968266563715152) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3244399) (lf 1204363) (lf 1204363)) (node (lf 2751782921) (lf 6641539521041959993372) (lf 2751782921) (lf 2751782921)) (node (lf 57729259970569) (lf 1130485979237498892) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 7969732108252646506510) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490069641) (lf 963856087936163868) (lf 13490069641) (lf 13490069641)) (node (lf 7449468967) (lf 864777994974527518) (lf 7449468967) (lf 7449468967)) (node (lf 134704470204565) (lf 1269840) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 140749837434936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 1080959579020197934) (lf 14161207443) (lf 14161207443)) (node (lf 16577355943) (lf 810742496027377708) (lf 16577355943) (lf 16577355943)) (node (lf 6241820701) (lf 1044942876092203076) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 882796791798988838) (lf 3187075) (lf 3187075))) (node (node (lf 1302683) (lf 1144046259834699888) (lf 1302683) (lf 1302683)) (node (lf 1581247) (lf 12885524544) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 140746616209416) (lf 1990819) (lf 1990819)) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 7379472334386467536924) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996939) (lf 1130531059214909452) (lf 5167996939) (lf 5167996939)) (node (lf 131957302050988) (lf 10066903062) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 24740957888517) (lf 86866519416862) (lf 24740957888517) (lf 24740957888517)) (node (lf 7583834159) (lf 131951999451166) (lf 7583834159) (lf 7583834159)) (node (lf 1108007568621101266) (lf 747687708499165220) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 13798732086116386390102) (lf 16509747270) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10537312389) (lf 12886237248) (lf 10537312389) (lf 10537312389)) (node (lf 12953526441) (lf 11543347244) (lf 12953526441) (lf 12953526441)) (node (lf 17114603743) (lf 130852286480454) (lf 17114603743) (lf 17114603743)) (node (lf 3293449) (lf 1153022668267192376) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572064459407374) (lf 1144001176435408926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231151800) (lf 139651399532616) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 1098953083654291464) (lf 15638241445) (lf 15638241445)) (lf 3375433))) (node (node (node (lf 4764803079) (lf 92369916657704) (lf 4764803079) (lf 4764803079)) (node (lf 3020251147) (lf 1080949679992700956) (lf 3020251147) (lf 3020251147)) (node (lf 100344827939109294114897932) (lf 738675560972320788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718443) (lf 972859988790345750) (lf 17114718443) (lf 17114718443))) (node (node (lf 774704907479523460) (lf 900827139132686376) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16308920467) (lf 95668786282536) (lf 16308920467) (lf 16308920467)) (node (lf 14564384969) (lf 828753601303609382) (lf 14564384969) (lf 14564384969)) (node (lf 1711438234393477180) (lf 135255500439656) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 1252047977422446598) (lf 1144024264971190339) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1564827) (lf 1008901980485681198) (lf 1564827) (lf 1564827)) (node (lf 12987084341976450662480) (lf 135250333057104) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3391773) (lf 8707836088069808390212) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414894044227608610) (lf 1144008873016803372) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115943860034904130) (lf 139652339056726) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 140746884644876) (lf 7986798663) (lf 7986798663)) (lf 3408215)))) (node (node (node (node (lf 155659) (lf 3342691) (lf 155659) (lf 155659)) (node (lf 11745435815) (lf 131951059927116) (lf 11745435815) (lf 11745435815)) (node (lf 40136939708425) (lf 1044920334828765192) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388457) (lf 101164599672846) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731907719) (lf 878288799225069596) (lf 9731907719) (lf 9731907719)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 11007123492) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107241) (lf 129753513033766) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6420178585566483398790) (lf 1080958479508570156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936804533563976614036) (lf 117659019165736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056403) (lf 1130522266074546232) (lf 2056403) (lf 2056403)) (node (lf 8657969217) (lf 9002893903664964468772) (lf 8657969217) (lf 8657969217))) (node (node (lf 14563844233) (lf 14362894422) (lf 14563844233) (lf 14563844233)) (node (lf 12953559213) (lf 1080962874132234292) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 7969624018563054534664) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 1153040260453302352) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 7822131141761518780444) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745161) (lf 747682759690207244) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584194637) (lf 107762072190996) (lf 7584194637) (lf 7584194637))) (node (node (lf 1138699) (lf 10940022812) (lf 1138699) (lf 1138699)) (node (lf 131404458746023) (lf 105563719991326) (lf 131404458746023) (lf 131404458746023)) (node (lf 9002984002601856041108) (lf 15570526312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724904574675183108148) (lf 127556503011396) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46731190509587) (lf 13087653934) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974287270054) (lf 864785691555921964) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101305045) (lf 1098986071620747332) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 9445777892120896274470) (lf 3260675) (lf 3260675))) (node (node (lf 10478164998020038606868) (lf 756690508969213980) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564847) (lf 123158187999296) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 9445480638052814864392) (lf 7852597349) (lf 7852597349)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 94568469331996) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162635) (lf 1130534357749841932) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826572574767) (lf 135249997512726) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86321394720907) (lf 1008895937332641822) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583834153) (lf 7084324435803647606824) (lf 7583834153) (lf 7583834153)) (node (lf 1108007568621101206) (lf 882795697320525860) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1684415537855905878) (lf 15838576720) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 14295408773) (lf 1144021520621748288) (lf 14295408773) (lf 14295408773)) (node (lf 12953526453) (lf 8855401020266358947884) (lf 12953526453) (lf 12953526453)) (node (lf 14967038111) (lf 135250333057094) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 972885277557702724) (lf 3244301) (lf 3244301))) (node (node (lf 999903581552459918) (lf 900812294115098664) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441906360) (lf 1080987063388209228) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547845) (lf 1071931485487497224) (lf 16443547845) (lf 16443547845)) (lf 3375437))) (node (node (node (lf 4764917767) (lf 109960827043907) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 117658213859356) (lf 15772000427) (lf 15772000427)) (node (lf 130856783528078) (lf 882790749048438804) (lf 130856783528078) (lf 130856783528078)) (node (lf 9372026984762366017710) (lf 9076843001849941131286) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1215997189164187654) (lf 1008898686447255592) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 29140480991253) (lf 98967321215016) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272265) (lf 91269867552806) (lf 15101272265) (lf 15101272265)) (node (lf 14093889002893308837950) (lf 140753327095916) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 10671546503) (lf 123156241842252) (lf 10671546503) (lf 10671546503)) (node (lf 2056371) (lf 8855401021365870575662) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 1130533263338471512) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 118753162035270) (lf 3522845) (lf 3522845))) (node (node (lf 95119098552453) (lf 1080959577745129518) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115943859833552900) (lf 698134917183275016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 882782497476739084) (lf 16577798375) (lf 16577798375)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3260777) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 1144030863249358932) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745223) (lf 1071941932593037320) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461608) (lf 127552879132686) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13490004103) (lf 878297595318222876) (lf 13490004103) (lf 13490004103)) (node (lf 1062952877763674252) (lf 7822203200455068467230) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632900) (lf 12349300792) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124990184) (lf 140748629475366) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 79724123619464) (lf 11543273516) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 9371954888128416448552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956932425629850) (lf 1130537659237564472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358904001) (lf 8560262117887677497380) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 118757323341960) (lf 1080987068958376032) (lf 118757323341960) (lf 118757323341960)) (node (lf 12684992669) (lf 123157382692916) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 107761266884616) (lf 1925351) (lf 1925351)) (node (lf 3195187) (lf 1099009158747635792) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409359877) (lf 3211639) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 6346436651858344083484) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502109321) (lf 882790748511567884) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693613) (lf 127553281785876) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476770955) (lf 1144000075715338268) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 10603823134) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426915254343) (lf 15973179502) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416615604) (lf 135253084520516) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10182836931262867980292) (lf 12080144436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107989973884518550) (lf 105564659515436) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510338135) (lf 10402529350) (lf 6510338135) (lf 6510338135)) (node (lf 3416479) (lf 9002893914660080746552) (lf 3416479) (lf 3416479))) (node (node (lf 846763051944411276) (lf 85771571265564) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325167) (lf 13422395464) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 7969876220142187741192) (lf 7315693637) (lf 7315693637)) (lf 3293509))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 810733699934355484) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535388872717) (lf 1130538755796418572) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143666995246) (lf 8560027923010472411158) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 95117487743109) (lf 10603749406) (lf 95117487743109) (lf 95117487743109)) (node (lf 3557187603) (lf 7895981175048344272936) (lf 3557187603) (lf 3557187603)) (node (lf 48934106603593) (lf 1130522264732368932) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783975) (lf 17180917840) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136348821) (lf 954873077803057219) (lf 117110136348821) (lf 117110136348821)) (node (lf 11584834534455200006170) (lf 9371954890327439704108) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843297) (lf 138003205521488) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 972885277557784644) (lf 3178773) (lf 3178773))) (node (node (lf 352291) (lf 1144006673993547816) (lf 352291) (lf 352291)) (node (lf 680003) (lf 1144046255204073548) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 9445777875628221857800) (lf 1892455) (lf 1892455)) (lf 3178833))) (node (node (node (lf 11208302727) (lf 116557896908867) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 6346436652957855711262) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 1044920335634071572) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 11006427172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96216999387271) (lf 1144006675268616232) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864357) (lf 7822320299542938452008) (lf 64325255864357) (lf 64325255864357)) (node (lf 778315) (lf 1044926383417786406) (lf 778315) (lf 778315)) (node (lf 9445881521099734106334) (lf 140753998184566) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14429642887) (lf 622659) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 9371954891426951331886) (lf 1548349) (lf 1548349)) (node (lf 140752589668568) (lf 1062977065811017832) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522847) (lf 134148203872326) (lf 3522847) (lf 3522847))) (node (node (lf 99517413499013) (lf 12080775220) (lf 99517413499013) (lf 99517413499013)) (node (lf 954873085387358340) (lf 16845438984) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 972854491232124940) (lf 16577781927) (lf 16577781927)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 1144046256412147824) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874309) (lf 1130481581190922252) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992018976014504) (lf 135249460641806) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11342520453) (lf 900827138327379996) (lf 11342520453) (lf 11342520453)) (node (lf 3154468903) (lf 9371729702649489375262) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 16845930564) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 118759604551736) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 864786796906020910) (lf 1543675923) (lf 1543675923)) (node (lf 12819308711) (lf 783720898263105580) (lf 12819308711) (lf 12819308711)) (node (lf 794717) (lf 107762542051396) (lf 794717) (lf 794717)) (node (lf 141304291786944) (lf 9445777891021384646692) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 118759605043336) (lf 1144037463741677664) (lf 118759605043336) (lf 118759605043336)) (node (lf 8523358271) (lf 8265042170506912530496) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 127552476479496) (lf 1990891) (lf 1990891)) (lf 3359035))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 7046897705) (lf 8855193845887406506012) (lf 7046897705) (lf 7046897705)) (node (lf 118760746287240) (lf 85221547048972) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507057823917) (lf 828743700665794580) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7453250302387237781643) (lf 878297595452440606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362461229) (lf 117658348077086) (lf 4362461229) (lf 4362461229)) (node (lf 65426780905495) (lf 16510050422) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705476960436) (lf 15570108486) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 14295408787) (lf 1008911880586788928) (lf 14295408787) (lf 14295408787)) (node (lf 1405158271937314856) (lf 954857684640301100) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 6376054815) (lf 127553751547974) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 972878680488017976) (lf 3178761) (lf 3178761))) (node (node (lf 8117414155484147122316) (lf 756691608480841758) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806492703664705601592) (lf 8855401035659521736776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6778560549) (lf 74772159971336) (lf 6778560549) (lf 6778560549)) (lf 3227975))) (node (node (node (lf 1105927) (lf 85771571191836) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468488) (lf 8265006121918684200988) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344237589254090412032012) (lf 85221681184782) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192058031) (lf 9076626829067826954262) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 702640716170477700) (lf 774711505823563816) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12148170899) (lf 9371720700947792756776) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509781) (lf 1130533259848810532) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056435) (lf 135254426697816) (lf 2056435) (lf 2056435))) (node (node (lf 47830836371475) (lf 1080973874818842696) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548443) (lf 105564793733166) (lf 1548443) (lf 1548443)) (node (lf 106390194929471084095537232) (lf 138004547862608) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3211543) (lf 1098986069003206724) (lf 3211543) (lf 3211543))) (node (node (lf 1400995) (lf 900814493138354220) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 131955623329876) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 9395896332) (lf 7047274535) (lf 7047274535)) (lf 3391829))) (node (node (node (lf 747680011046158471) (lf 131954482741360) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 7315234853) (lf 8264898036627138740254) (lf 7315234853) (lf 7315234853)) (node (lf 1513271053890756680) (lf 1130538756333289492) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129722695761) (lf 129753378816036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745239183) (lf 900814494413422636) (lf 11745239183) (lf 11745239183)) (node (lf 101716973740197) (lf 109962437656616) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810635) (lf 1071947981182058534) (lf 1810635) (lf 1810635)) (node (lf 2105473) (lf 8560036937906308562980) (lf 2105473) (lf 2105473))) (node (node (lf 10671546503) (lf 1080980466318344259) (lf 10671546503) (lf 10671546503)) (node (lf 532541) (lf 105565196386356) (lf 532541) (lf 532541)) (node (lf 827459) (lf 1099005862830047336) (lf 827459) (lf 827459)) (node (lf 3260709) (lf 1098997064119550022) (lf 3260709) (lf 3260709))) (node (node (lf 8412526040113757855906) (lf 12886081600) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504451858498) (lf 1130494775062216712) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13282160193960349040680) (lf 1044912086343876620) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p29222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec63d8884300e243a23c2d05d0f0944262f58071099d441e1d3832d06b60f12882c0a713a9440e2f8824d220310e487650ff808a124408f83ed02ca1ebc3aec8410eb943f61ec805507f143ee86a90d10bd1436686c80888d931a7c36450f98c4218ea18ec31d06e943de1e990bd21ba434686887c2a1eb178c32b43298bc6100a193c32706520dd2879c57b20b543c63d1883ca1df210c404858a906b210441a50ed8b8a186a875c4a7060e1aea874c7bd20ed023601380e48117022c000808ca1cf0f4401d83eca1cb030408e50db87b2436a871c5eb20b5438607f811aa1bf1d9c3b95063a0c61ec2367c1b502b51b2e36785830d95195633a86548bd307542f4820aa1b7016486d50dd83aa17ac10550db886a0fea836c1d520da022a86cc74921af1e8c3e29076a1ab0f4c2f384b70809434e1dc85550399133e267878ea1a31fe43c650cf8c0643368218810a1970a9c10450c98c86167c35a50c787a216ec24783ec899f1e8c3e28402899b133428284cea18b138c24384caa1871a8c2e785a8a17f0f44037840d097e42f485f8164a183173c250904c9f830f647e050bf86321f0285ec5e7097e10123a3c81901120cd63fc874686670ccc1b18334a1770124088908ea173170c30d40e783a6039a85bc1d5045a082c82f86048f131e243a9c8390ea50c664148760862b0c641ad8314a16b068c29c83a50dde3ec40e150b38a96131a858c52f0a8615c2857c14b0a6612b2856c5450ae942ae2a886610ded3ffe1db8ffea153076c02981fc8d7f1ab453646b98a5e13a42b8464b8d7e164435c46478c96163c32350a7909a1e464188790a14b11c423480bd021d428e2ee8602840b174c102449f893e145a850c0b501b9427e35185cf0d6d42760818030a1370ebc19650998b1a163c337481b8f46206a84bc5df00e2180c84ac727102107a60e9803f050607a2849c6250c91424605a810ea11f02d4070508d8dba1c82845c4fb09fe11a22bcc3d90a5e0ff22bbc57909f615da844c3d90b9e0ff429984a71f45073e1da81cea10f1b6c19584c8837b06940de5085875219ba841c5490ae1420605a80dea0ff06ac0d280dea0fb077c1368030a0b7019c82d507b87520f1283cc73f0e4f1c9c3dd8402a0ef17ac201c3d3080541d61e98071080920ce4148832a0e70b741ba507186be0dc4148506f83ba17d42d4506d841641ae3d5873ea0d315142355067849217d403b821a817701cc05d5065810e1dee3bd906390861d0240ac8150f2b20e43ca50618c02082482fc7ab102141764208792a0b70f4c201808720b31eec420873ea0af10b42098c06a0ab09ac15950539a2e0bd463e505190961f8641f87e0a09f19b4087846aa09b0f6421b804f07f5412e2ab8722a09310d430a50478bda185a423c0150ef221043924737908e1cdc3fe8562a08b0df41df43eb87a20faa1ffc3d307fd410e42087ba9d1b410c746821f1cf9410e11a82291ce141060e981e8a07f01cc235503d87a216c420f83eaa0771d3c3be50398a8a15c2073c2f50b66010c0f540bb84d602ec08740e38aaa0ee437d401981c600640734fc387623f0a81bc6dd0a9a1b6437c44f5871218e437344679002200c3d441cd834e0732230c46109ea119a81ac51b09b6157a819c1a10ac6124c0d743cf83b601342e88305049e080a1e6c3cf06b20f32395c05907ed1ca600a872b0e5140c62b2902f8de240b642987faa0570edc37e50298b8a0fd2813c5c7048e1862812c6790bb21812811c5b303d1404e05d82ab021d00360068001202540861728374a03f0b7419746fd8dba1bf23cec8290f3940761ec81db00b600c280dc5cb07e9406680b86028eb3210c3ac48259082209280bc783102540562e9805b07f11ede3fc87b68f07210c3bd47358e6a1e0a05fc1ab017d404e2d886031fda0fb2808c8170fd720a43f5500983de00c23b8d0090ee1403e32682b8a01b043415c500b872e06ea804c8550ff5050e0aa81430061401e09f814f00614016086900384d60ae20ddc533037540067f98564839f154c0d3810d039d3ffe36e85510cda1bea7fec39107953fee3d9874f90721d3a7f8c1a51fe11ed63da875b90521d6a410c83910413fe635186b49fef210c3d847e590aa1f927fac7670ff93fce7db87fc9fe30e440de4fef8f6e1fe43c04fed8f62210c4094feb84d60ad27f4c5ef0c29187e2e186b70b32185230ec61d0b1a187a7f3c73b109d20be060862b1fbd1ce639c882e9fa70e1c7e94fe590a621127f1c38f07893ea61a78fa89fc3077c0f083749fbf09ac14b4fdd9f960efa7edc7a70ecf21243b34fd983da0e4c1484fd787b60f7428b44c5890a13127eac12b0d5212b27e9c52d0c621b9a7e8c2dd1f9f09ac1c983749f9b068429681ae9f973edc3d34fc9872a05247d14fc78a5a1b927e2c151033d3f0e0d3817103993f062e783fa9f7f1de43d5c8410f091cf639e87aa900f1c9c403858a9f7b048c0184fbb834e073a7dcc48709593ede42488469f6b1e947d9c8550ee13ec642c877590061dd2429c85510a53ebe06082969f5b0d6c1974fab869a3ea61c683c49f4f0e4c149476d90a621543d2473b8e761db27d2c9e5019628420ddc1a5029606ea7d1c1a503753e860d0852106fa06ba2b4c1a30a760e740e145678156067a279c56909e6159a7cfc44b08d1) (ReplayFast.packedGroup 6 0x37a8afc6650c3944d673c913522b145763498614a2b7093403b80aca23317bc88c4f0985c604a277fc46d228e17b485c84ac9df33bfc78482291df127d66ed8e7913ea456473a84570232280a8acce77081239d2396c7530e59455e2838570a2ab12ec5e049f5a26a45540c781932182046418a89f51ce638b417c8e808c0f0fe41fb85cf09591816303857b0c092efe11f868915f92e7625c8af9173a0b3c5df5155a26a04641ff8a05940a454e73b8e7b0972391287ece711ce643f42598e76a2a3129c7e05135a26a453e02790d0a29b334c66a8516a1fb08b473e50d788ae0faa789d0d707d518662e0868f0c313bee78982291df5417e7f68e269e17417c7134e259c4e16c402288131fee0fb242acf131c4a3bec42a85df1e3a1eac40886011c4e16b47858fd11e2943462e283f89e3b01ac15285df0411389e2d8860087ff0ffc0c38e72973f434486e4b8384f20bac1ab483988ae40f21ffc3391cf23c740c481831cf60ffc236913721fa451c41c85ed170618643498e85079a15741de8b9e970738b473d83390b8a170c73a84ab062a3a0424882f917050ffe73d8e791cfa10a473b8e27065608fc1ff4e27885239c41168afe9c47388c71390c31df9452e7058e771ce2452603690c2a0c3418483b51258b960fe278ed125229138a634486871e390ffe2ee86890c0a2044821840307fe01b471384b71c5145260528a08a24b062489251478a0a14342355145875e0cba89ace791cfa104c73b51259cf243f673d84111ced43de0678030a18741dc2f582a520c142f638d83cca16f215c7db8fd29e2315247dd41b98a6206e23c4c0ef0f12082241fc83f1e22104c78b5087a26e0f64018844d07f20fdc23585cf0a0a12b2836d0770bd60a9411290618f8a1e3c1044eff847e089477f5049a072151489f50338bea086a811d0231e2210247865023883a104478548558d123c4a424c52f2159210e2a983b91f7521063ad8014907f10a42088f129077286c41cd0390a8a43f2418c521206520a62fb9086901f177c85b480d845641b2405c5df20c117a62ef85e89007069c89a48018cea44923fcc3d921851fde03890f68feb0f4c85e47ad83a6408a1f7c5c5209106be0d081ae838b068c0e241e783a6079a0f5c1d303d506c60d081b0836706840d943e787a20f9a1f4c3d107d108361e883ee838f068c0e341c38346070a0e0c1a3038107560ea820c880b0f4c202420983aa08223bbc7ad0eed1dbe3d6876e8f43200c3d047d5900620023d1c8030fa91cce3d187328eab1e8c3aa47498f461d22397c7f90e5d1cc63fc87308f871fe43e147d390621f4a3ccc83f0f311e5e424879686af21241ab47cb90aa1f2a3f9c8291075112641c84488fb720e43ed42db90860b6a3a6c8430e991c9642087248b17203c2c547f1901a162a3f7c80b0b1513e63fb84f88fdb1fc427c47cd8fe613e23e5c7ed09f11e863fa84f88f2f1fbc27c44498f961122397c7cd08910d5e3d0835685b71e5c16d40158e5e0052396c72d00291c9639280148e631cc400a47338e660052864c5c92191442e0d2910a865301b419451438a62420a858c4df2161437603890dc840b076c102506783ba419a0f4c5b903d142ae36e90aaa0ef01c483b40e78472039a395c3d90e553f8e1d48fe2a0370f6480d502987b240a2813c5f1204d404e03d9012825306a409446a78dbe1a9a13ac1df04e91bde36e86f68df31b7437c46fb8dba1bea10dc1dd043506de0d281b6837306940dc41bf834a06fa101c1db040507fe0ed81fe8403076c10043f787b20fda1fec3d907f918a6370862883fb076c0fe41cb834e072a0e4c1a703913f1e1c58fc687f30f641fc43f587b20fd241bc551106d40de1d9903681c71b74071501587b24052711c06d00e2388a8a0c0310b36086a14dc16900610a5614a835d053544fe27f846ea27b199434b513b82560662830c22920c144e607f8118a26f13ec87ec4ff08d53f462e590fc855f0ebc7e842ad83ba419c15682af21e11e3e3d1878ea22713f488950f186360dd2830c1d5054e19e483044cf8bba133a85fc11f217d42562ee90948ec71b3487887628bd308b42f4905f0c0544d61d881c8a253433430047df90921f7a252c3d32251127e252849e87db0f441f651338b5e180a105c1d5041541e62ee9078a26317247fc512f8bba100a896c037011144ae0828030a25312e420250cb83aa432a893c5b10bb219e430050eb8d46173c87550319fda428a815c6250c81206e3a4881b0c0120f640d8748906f19b4815481fa0d6020a007c00f01dd202629c90308023178431086cd106e20f442187a310121d8c2c5801102c911c6421881e88db11b428384708ea321043a848279072209a892c2810b6e116c87c47858f0a0b42891c5eb00e2075415386210412448632b878f0f4620b23cfc5c50f3d447e38a90db8a8e15d23cfc4a321b51d8642a879f06ad1d163b088290e8944761d687170795446e2a2856ea2331a8c36d51178b8218943478644a22b0be424a8138a1af15ec20147e98e921e8c3e2840187a610023ddc7bb10821fa426e44b380e2435c86e44af895e13f425950fb80e243ea889c4fb098d435e86b878ea223170c887c693208d0fee1ec83faa21b03bc3a987bea21714cc0dc50e98a1a141c263505d8c2e16a4139865b0571)) (q (ReplayFast.packedGroup 6 0xd941495213875a1c641e5415782ae3e8a908c7a110b1483e1d483caa41b0ea415c520b8a622812178c2f1050947fe2a191fe8f9b1f3422e52098702148c0659207826a06ca902c0fb1e21480e275852f0ae548061a983cca3ff137c2b951fd8f46213a8fdc5d103fd47e606c81bca3ef0a441378640a3eb016489251f380ae07f28f8c15d0d820cc28f7c20f056547b62e381fea3d714c47f851e98a6206f282cc3a706920f22202c065083217ac04490590809479e2df9190a3cb171c8f1c04d0401478611891908ef7463c3bd808aa18f011c8d28fef218d3ef603c8fbca3bf41948c851dd807241948e251db8bbe019410551d98bbe16cc8ebc6890c01388e24a8e22907701ec41d51d58bbe180a8b6c037084a45b28e9c053040146d62e991b4a3a308cc2de82fb0106473e3bd81eaa35b015c8d6433f877a0cfa367c0510d9d47362e9805b22a5472e02b85d1061a080a8e4c7e70981471e02a83f6a38b16cc8c851c38ba6016c1fe51c1a2ee021a8dfc3a71f5145de19a9176a37b1e5416851bb8bba106c01c85b3103509d613a8374a37316cc2ec867922f646428dbc061010d46d602d83fa9037206c04351b389461caa72ac5d91ca946c62df904104ee423a8d7c05b2195454602c91508f9b1f4c3e6515f8b7a4642865c24722bd17962f290caa35b09442e391ab8606080a8d2c2f7234946a62e18614a34f16fc1f551a58b7a07aa86bc5bf21ad468e2f1803520b5468616e83308f171d6c3c5519f8b8a10d430d519d8be2186a8cdc07d22bd465e2f18067006a465c2015199880e186a8cbd0590109459e18091668e971a2420986008e4b1c943a580cca32b115c57a519387d63fb43005191807e09f4820518f808a463617a81eaa3171f843f651898ba2080a8bcc047081a45e40f5518785ba0ebc1984815902a18128c2c4fb0995460e1c98fdea30305b4094517f84a6013403b915ea2fb171c100517b8f06204c30051798f06204c8515177903218128bac5050ae145ce05380a515fd45c602385bf22da0bd48b7c7b90e6a07aa8b6c49107d945ae7288778a2d3394c3005167851607f28b2c4b9082210128aec5ed22b9458e0268294a2bf17c42e391538436080c1578200a297174c101513586ca0a5a894c5d3040143f625284b90f7543d602681fca033039c2d99018a10f013c21c80aca0bf0ce41995033808e16cc30088130f064104818c2772175395e2ef8e569e27177c11782089e1b17ac03882a720c13bf60228f0c9cef286450d8e0b89aa2852646c5b120621e3a42ac5dd0826100c821881110a920ee158903282f700c40bd810e8fe7417c3c744a580de12923e0c349078903c60788e0a8ea7189c84346cd8082115c35046cb8ac61e5c3fe46a188fa1f643eb8ff720863c4a2c3c06d06520aa4886457d85ba0c3a253c5f704350c6e282850d08dd0756094803081e339dc0368e7903aa0c6c07884a70646101c73d8e83087610dc2f38e7d1cea100c2d8904310221a242fe455b8a16145423544a781e239dc036831b080e39cc73d843b086e39f473a823f1c8911fe25383fc81e30c6c0ea8e771cf211fc77e84d321fa0f7c21e80f1014e20ea078cc8d00ee17c410d829d09a6101c0788e830656454c0538a1881e315742ac855b00da179c86a84b70f7a1efc3e08ff70ea6209c3f980f101de1b3436580030166161c2be86a1074a0fac3cb847910ae43d437850fd88fe0c6c73a84391cf93bf61268e7c88ff39dc0368e790636101c2ee84030f7e410c3ed881121fa07541918e790636101c2ee8efd225211fc2ae8e7f1d063a1425b8be50d2211b2894c6891cf143f603685dd0806410c40886890c0a433e11f8e728b2f165c32050c38d12181285fc33b13ed421e05b8274a0db05ac01850679ca6389a0eace0b1ce239dc18d840703a93fee2db80b100820a040668ffb07d540f629790389e3717b42e0868f0c2d3c5e22a903c9e1b12441f44f0b88f22872783c3b306e93bfe2d785fc9dfb16b433f85fc9df714bc2554e579e3a1a247854e55880619dc8944e539022394682190769c8b177420185b1219d38b624a8bb890730514094478f808220e20ead0770f8a1e3c2f5806d03a9388e2dd83ec83ab0a940ea485590aa1802396c72d01dd2e76332846c8f130a943c449f58bde186a18dce0b0636064c89a89f500922e7471680a5011e388c7398e71044a452a716c19322b639dc7398e71177f08942594b9d8326012473b8b9d00ee38b40528e731cf211b42fa8e7d043619945df4e3d8cca086a716c07700da39e4056821d1cfa1774344840320862044713860110aa39d25cec19321f928161c88fa287ff0eac0e4431b9c160c6c89a83ff140a02940478b9d1c4717c410d915f08d92e761ff9135140a029418d8b9d031a39dc7228e7b097211b489b8eff0bda2ee485c8e2d09263a025cece77173a3c1c77e82251c452e7673b8b9d09722be473882251ce52e760368e5320da394242ac5ab07f10c6e42a83ff226a01dc50280a513ea3954191818d03ba0124236914720ce199418d83491c8a04a48438e77173a38f478b8f1b217e3c3272ace731c8a39dc73d84b915f208fc73e48559c1644d44fa83ff1cf2281405288551ce2395472b8f170452388a72bc4b91d1a2be242acefb10a939560358e551cae08a486151618172) (ReplayFast.packedGroup 6 0xc5c63884ad05f6124c5944b45968a0a041af8371052e2d1a5a2c2330b7200cc22c8d2b168a101c8ef80671a6d2d1622c82330b7246443c08335205212846aa808b083234da0ffc28106be0dc414b81a9035607fc5a2901d17fb34ac5a34b4585020d7c1b88297224239e43438b450c262ce420a8cd290470fac2cfd063010d07fe2cf828101020d7c1b8829703fe2ff473c845915a507fe1408c1303d20d7c1b882970352140c28881ab203a015c2e3882318ba07fc2588ccb044e33ac6358d0308b6125459f4ccb9a562b4a62ec28119ce34141138cf290470a041af8367067208f4569910f08b60f1c69a83bd159d167e1af8371052e167c411823d05022b72411c59f03d2091c11e8d770e861f6c73c8cd30d0e116420a847c8b3f167c123824b1995167e60985ed050207a400e801f06be0dc414b83671076086c62e85c71046167c82e4ffb88b63fea62ec83b01020d7c1b88297022e39e422c89e0904720ec2f6801f035206ac80e85c720de208c62e8d0508b646647fd482386da144419192d28f6f208c3db83eaa5a707fc353512188b239e286ac53b257535de01985150a16140c288808300ce45326a1c2a905a133ce22d8ad299bb17c410d4c49885a347a104d121041107a60f48c138a2a142c234490f921e4354624490f84fa0a0466e41e983d2156a393c1a9035635da0fac21d0e4d07a6609835f06e20a5c96981e9043a07d4393cc2f043e08a4615917d188907d60d481ab0502350c6958459203a33cc10f8e7883d306a40d581f50502350c695845907b240746798d37006239e42f580710b2a07a41fc8779080e1c9a0fac1a90356069c61f868725b630ac13f8d431a560f6401885a70b2a16742d188df121e0fe433281f50152043a96dcc3b187e06a40d581a703b640740188c371a561024474897312aa1994309810f0152110296ac0a90c2611026bbc20103b6164c0184d5d873a0efa6a1c1a90356241448480309a5734ac22c8455186d34ae61f845b1a3d2ff6695821f04662ff2695ccc7044e2fe267dccfb046a08a46634cfb99b2087c67b4c1386be0dc414b92d3035206ac67d8d5d0062076c66e821f1aee34ac6a185eb1892076c66e827d11be00fc2ca83f9080e21ac82d80a9182535de1af8371052e076c66e8c4904fa4b544824d5d86be0dc414b92d318920f646958d5d25b633726aeccfb1a8617ac1ec8d2b0082164c100821d1aba35dc1298c13081e416a6aec21d19f6350c03885eb07b234ac20685b11aba1f0c2014d5d8bd620643a58d5ca5a706a40d581dd00620f642c992d3189234ac6a1804125ba3374100821d048a091c6098d7725c3109c96fc5dd20b54b761ec8d2b25b709f448492d588ae3572969d2d525a54b6611a917b0f594b561ec827f12124b5461b8455187d4b561ec92d4a5af08d43d68783102617fa969c59307b24b4c140890925ab116c22c8d1ea5a730dc61d8c2b0b6e080410e8245048e2fbc622803b084e019c34092d18bba206a86ac27f18551eee25b87bb21a907fe18281fea59f032c0d852cd82a20d440cd41f58c26096c0ed803103ea16a2965c4db14114b261ee84c8a58f172c2e484a8a58b1c4428f8fdd0dcd4b0e29c81a10a421e5a960c2710571153e1d892be82e30ec40b881c88397153c0b981caa57f153c0b981cc82ff0ec40bf81c8a57b143428384caa577071495cc7710ac54a8627192a0a56f214c7d983a52516071432680e908e54ad610782b6a567192434b52b1818203a408c524d8e1e4932957c14906294ab627d84ff24e54aae1ae92a2a553029408e52a78696084c12b42bb8cda0ade15d8365056d4a960a5910aa5130e5494452a381fe199415c44f58a3a489427a529d8e2a198c94e524da49a1b9a946c6d925194a860a584aaa53f1cf427c529d876e1bea94dc5311f9141260749048a5330eb438c9290a52f1c6c2bb529582764a4e2458128a5230e341a783c8a4e349c4425528f8c9e4a2a946c17906614a2e1d285410de115ce2a38572a51305240db5233825648ca943c3a91f5148261c392090d5a1dbc4289276a50b14a437352838a6240e293fc53124fd4a061c683c8a4ff1c6486d500f81d2403a93ec5cd03fd49ee1c6905885df0bbc0d951ff8a6242b22afc52f23fd118e23184f70abd49e62698576a4ef18e429486e8a4eb14a427a52738cca03fc23752718fc2126a92ac44d24a949be10b909aa4db1b4c36b926b8c7e18f42d45269873e1bba3e0c3a70f81499e07f82b2a4cb0e1435686e4a4c70d1c1e2523d872e03640db813b028e023c052907d2479495e06b9256a4c309ac07f866d076e0ae292fc6ff0aed49760f6830ea4b717c430a52598c9e1bc292bc0d10061495607a80bea4a70b7418952518aee15c42a3871ea49f172c1fd524d8f42213a8fed1fd08b9492e38a8576a493173c1fc52478a623e8a922c663076e0ad403d82b8a47f0e5c91f52438cca0ad2920c48902511f8e3b787e2a47f14c48fc523d81b206dc14b8291028e48ee2e68202a4730e2c296862b0dcd48de0f68310a46b0e3c90752338d520c4a918c12b062948be2729038a45b0544189522b8a5e48a62759038a44f01ec0185225909e1f542af52238e3642b2910c5491f8548161da9204a43f0e94377921d9f62071290dc0c10c560a5a90cc317242f0dac1495215878a))) (q (q (ReplayFast.packedGroup 6 0x14546aa4727851e1c9a6aacf1b08e534ee00b80490105349e088855a9a471454285903f0105347e831912c9a1701440724cfb8b7e011c644d065208131de074846a98e7088c0434c598a820712621c5fd1fda1e3a61fc52d07161b9a61bcfb5077d2b567d289ba93bf32bc1148c9293b7089c1208cf690d310548d14785854e1e142f24841908204e2202c4b908091e2602385bf18b2479a0fac78903ea10342118d3a8f13346c69384171a4507d60fa8d3e8e6b165401843ef80d61e220fac40b1ad9020e1f7808303ea304c39a88691ab2093478d486987de07d40ee83670e6a347c04181a90a16140c28881ab13b6277c2e6804d040600c469b840d10d208fc685832306420f3c1818d67191213446b18c73096212fc24a8bda90d321a405388e693bf1cd461f81f51826276c2fa821b053a0fbc0ee83671a3e020c312850306e20d7c0d285110522277c73c823518d635ac569877d0096310c3ca8ad11aaa0f843228ad50b9212c24edc3ef03ea07741b387351a3e16c461f8083182618941b881a906be06ac10e8249048a342c14889df1cf247843c1881313b600c42c98d370c8a10342ee86711c4d276e73c8d0b06be0db4025809b18e60c3c17a89da8e6b0fbc0fa81dd06ce30a461b821d049a091439a8d2719b234fc22b804104fa16fc820840918b33fbc1f547358a2a142c28185110d12316463b878f0fe61ee42ee873518d6453263bcd1b199e177463585b322f53166209841f1a3530de0fa8c131076156a615d1bd0ef91c9e026872693bf30fc13e8e788013115c00449b58d2a185a47fcc8f0462325a1b3c1a903560f64027803083eb328c0fa835f06e235dc1488ca707de020c1b38c13185630dc47f84130812349a47fccfb034a23fc62189b50136465464e49b5940626d406589de9887028c04e89af13a2032c4e448ff99f606a40d588ff006130de67d81a90356013c0188c3711ff23fc647827d1ad602a443548ff91fe09f46474c3786be0db420384130822493c66c8d6d0942128c13e8d7f18ee0c5c17d88fa9857020c1af83711aee0a4488b4367985e30ac10f83668abb394c8ec43678352142c28181ab06ce30dc2e5804f07f200c420384370b463c346218645189a1a442ae8c5886cf17ac2048f0d189a445c622868920cd07d61af83711aee0a44653808307b2007c2c985a10c8a19c41b38c37185e07d420485eb1e1a313488b906718890d9e2ad85a106be0dc46bb82910106164c3228ca707de0d9c92183d90a2a142c0d581a7021e11a488b8cfb193a115c2048955015223a26bbcca707de328c61481ab0352076c0268031203a3274281851108ae102443a8955015223a46498229044a32bc64b843b235a12ac6558c65092225aa6b5c1a90356237c47080309aab19c434882d105a635ac13b827d077a39e4685804d049e1c9a394c22721c50fbe04183ef0e52354e2e08c130e9b1894066c68f0c810026204804108fa1b343ec80090e9a03326a1c35104ad303e10e8a638a2a142c78d846892a317c430b4729835206940d58c45181e356469f8035082a0f4c0338d531a8609f466c81db203a11046938a6312a22554061803100ae31dc394874101091ca67fb8729025e0fa26a1cc45181e356469f8d5300ce105401a81a9034a06ac6a18cd903b640742208d2714c62ce44aa803100ae07dc63b8b81026a021483183e89a87019c20a80351a85354e0338415006a06a40d584571a4e407466c8d43846643cc8ef4d358522191a695c0ff139d3446043906b0bc933ae174864a903f019440f85e4989308f46884c17806a00ec61b4c0989221eea601c35f06ce0f124f7c9ef1806277416089fc98070afc16389e293df27644f782cd13d12fe62f1905a97e740ec06647479f7e17921f7c0830e8e18941f7837103520d7c0d58bef0b96407414886488e8f0fbc0d481ab0e8e40745f7cbef084e31225f7cc09083e300a3a3c3ef0356069c3a38bef182e2fe433c827d046a47143be87951a860b445f9829d023a043a3a3c42d083634da1f7cbf504820fbc61f868919d50fbe5fa83ef0e8e1a2465343ef97ea0fbc12085f90a2a142c2818511229a47748dc806500c2018c6a38cef18be321c682c83b06420982681cd1b19ce333a3a3c035048206a40d5901d0e8e4b7c68d4747806a340c69b85dd00ce1d1a681c78f0f7233ce3a4808a99d706a40d58c3b19d61774033901d186e00ec3a3c7471c4d0fbe01a83ee99d730ac61d8ce780ce46ea665c08700ce328a405c0711015161e058858698d708d48e24c5d8c4a41ba301c5db0c052ff60fb8290968b019c2b7c237011115762b7855d13312ca63828b9a87df090496f4083810632ca0f4c0b10199020e1af8371052e07a40418bf507de013c64e828118b9243e2fa8e3c87df2fbc027804d121e2ff2041c083185107fe03386810b5a090420d92d08107020c594828101020d7c1b8829707dd020e0418281010207a41af8371052e07fc1f7c11d13c107fe03384591a56356402d8681048246ec73c4083982607a401981ff0b7208cc8c88781066a0fbc033808287df2d142f6803318d60fbc6a586930dc6354a635c2330b7246443be874f0502477c00480cd1653116469b43ef86be0a041b8829716520fbc68d8c5d88b62d1a594cd4b03c60d7c281836d0a2234ec2128d1b00b2) (ReplayFast.packedGroup 6 0x4a2c8078c58a34f3f9c60750058cda40128d1cfb70ece0e4c2968c81181e1b9c1b5921aa33714647e4429b82de0a6a8ccc0730159465e0b49240a13b042484e51958aa21bea8c8c19f033201d405650af89c6121c857518f8a5a1b9a8bdc3a1038944ae085912a9f9f06a416f8fcea2df14b41c5916f035d45e6273819c820f134c0ce4101820e04028b7cfe71f8d459e0fb9080a2cb01f410d514d8d6a0c4a0a0c14102a600c272bc6131cad40fe309903ea253183482e5121862a3364257510f8182303a880c36b06ba0c42080c1010061265e09e8030932b26544cb85a8968718c45a15005876e4012879c44b0c5143be16f8030a0bb1b5c82e50eb8a1a11a2871cfa3037a0144070508f837a3e8c028908ea1af19842a883b324da1bf2864c6610aa20ecc37d42e185c20dd214cc299062d4256410877ca0ff0dd47f0826f0b51419e1ed8468a0cb01541fe4cc399860aba17fc2ff06e941863878be88aab15541dc86fca0bb1b4c2d4503f841e02ac12f503b8e7a0efa816c53f038940061ce81c49fdf07b4610830e9f7f05740cc4fb58c5e4a1214cc36b05313e9635590ee9e3b18e46f146598cb219742d44f13872a3e8a72bc0ab181139562a5846e83f30e4c0fc865f84d60a4a32dc65b0cbe16a2722cc65247938f602191d09c47102484a46cd88121b32531c41314c5207e113881e9aff0dfc9624b4588322d126bdc23523b935de11a91d89adb16fc8bc4c8d882632323a5c5dd0e9535ae123919a8fe7107c3f94d67883e395a6b1c40d1c892036032880c9ab30e8c92c44c58a6e13126aac5af0c05354e1d9928c812b02549534d4f890e4a826a5c541243d351e1c992369a7f10548cb4d3b80de4592673c23b19cd34de01f90d685b7076416d444987aa1122397c3d50e5d32ae1c38caa990f15046434c0f8716303a697c047234d349e29292649a4701147114d1b871249da688c39723f1055e29981569a13014c8b34d0384523c723fac06f0fe933fe1d58f1099ef19d42f182a90c42195a677c391037511fe2e7847e99b3016c8944cd384a64792667c439229d081602d8204999715547e14cb3874a3ecc4298541190e070c360815d099532be28e84790ac932ae29592ce992f14ac1df8fdb259d05560aa81be992715044228fb310a60714647c2a92515321e1d286ee99030e2c29687671f6e06bc9198fc698e3083c84d4c6f8a8e0ecc37c4c678e1614e42b14c6581b24a22108c2110cbe3faa62fc7231ffd315629b85210ac531461b28359052531361ca81ba989302c401e8840988b03a40e24c3b8a921c6c2ba4c338aa630be07e8fba9853158c81686ee898b13542624c25875e47ba071c66101c530861b5835b03da0a4a60bc2b5057202d49134c138726485c1884c0f8a5a06c2604c1ed04c11b3e2e48c5c836b00ec970408d80a206d404686ce97eb0194789428d8b9a0a34100447f80b211fa5f7c0470b7e0fb2281c1a90356140a531c0711ca9277e1a98256901701cc6b147f7993a32ac2058ca28ef716fc023877a83eb07d469d8d231a4e41fa2adc0710ab51dee71182fb22dd07d60fa8bf48d77011c2df90408d4f091c3934473a0ca11ca0faccb31aa607d22adc5eb20c1144634a90c88a1716fc3bd44738b7e463a0fac081196611cc0fa84071fa22fbc657450383b6014c01841f5995e11cc0408cb3182607d4019803b007200dc0d281ab01ca0a3c6678c670b963f441fe84a3088507d635381f50a061d04665450383ea32cc28a81a50a16140c28881ab0f06039413b828f0f5a156c8a646a7996618943538053002e07d413b80d70d761e0c3d68c8e8d771aec3de912f19451aee0d581a700ce01940308cef18be0ac408746a780a6014402a81f50d4e1d04043806700ca018c68d8c7119a633bc64385b10ef60c8468446a783ea32cc3c186a718de340c66786710b6607ac32282fb0b9234ba353c7831fee07d465985b107da12342ad8c7119a6388c0f58d4b05d2172404586bb0c8a0cd435186711032353c2ed8e268ab707d496f447383ea020c2ad807b0d4e11cc3fb8c2f19de468c67f47f783ea020c2ad807b0d4e11cc4ef807900be177c5318c17006a00dc61d87f7189a3084405880d0b5e30cc8758c5094c7020c02f81f5010e1cfc3d58f13054e07d42ef905b1a8d277e041805f188a33dc6bd80351a211a9e041855b00f611cc3538d3f188a33dc4edc0350e511a9e0fa86a708e632cc31289db0bba416c60b85cb0c81276e0fa808300be34dc34489de8fef31146128c2f18aa106c3fb46a78d4e00d461446a783ea020c02f855b00f619c44ef89db0d4e1ca467b49df9a7e30ec69b8035085a47024edc5dd083607d482d447388e6106c353c4151ab111ce69f842d1a6d0db638690010dcd07d6659821d181e07d44ef87270106276c03d81f50a2a142c2398625181e08741b6851113b6298c120823319b217343938083004a005c8378203060a0c8c3534a6384823122393c0530e4d26d62e089b4801f003c0b241f583ea2fd24efcc8f047632ba47fc17903311c9e2e6828f040107d64ef8c9300ee07d410e80830e4e23fa4efc1f5044a325a1b3c5ef220107d610e818d0326061c6aa89df03ba0c8c1b38a6303ea32046518cab18ca327465f806f1811277e60789de9ac704440414d55843a01cc03b89df0a16)) (q (ReplayFast.packedGroup 6 0x1c436652b987660d1495c4a7b94ee29ea95cc6d3266929e686a8a7883ab06340c381d4a33319849be846ca0db14ec95c81c2860301348cc42ff86020bfa783c6dd05ba3c1a0fdc1db05ba0d1482e832d03f641b29c1c14d027a427214cc39300aa016414c52bba5762eb29bfc2df26fd4e062d486b503b60c529bfc13d025107e613581f925de43ca9becccb0cc215441d986fd20ce4df49778f9f20ba4e0489885cd26fd4e0697786970b8e170c9bfc345062a04f40a692e8a6fb42941a2912980f201ec96742738cc20ecc97785510dfa419c34b8273225127ae34b843d0b9619224eec9eb057e27824e5c9cb13b94da67f090efa1de0dd2748c2a9054a3a42965c7d50ac939de9658a14959f155c73b49e9873a4dda4eec9e913ba4da4567537b8b32163435a4a9183b60784548537980f201cc0cd52a1957e135455d4d4383da350a548c5a70b2a4a8253cca7914f729ec54882bd150d4dde1bf83bea6eb3edc93a53738a7607129b8c53b073a1dc62b2877103894dbe5d484db17414db629d839d186e07129b5c53b03814da615e89cca6cf14ec29b8abea57713545d44157872a055c95d53638cc211b295dc3b30cc2154437e82dd072a05241a289d894f3453453bd2bb14f20afc53b52bb85860b24541514d8a760e7495d49d986261a8c972914c93974d8c4ec82c913954d96508927513c94d8e15f82c3139148ce0f6923293bb0af44ee536190a63ecc807c26b075e403a9afc0a502354d761d88c32958b0e7c1ce8ac4908703f4421523b852e015c91d535b8722416299cc3490799463e1c587671f6e303c8c780c126714d666ac8fe51f6930be2a983ab185d4d5e1079266a6ab3f9437351f3a15247cc0db5353829606fa10ac21504bd0d361d6834ca6a3174435b4d4f8a66353a239c03b08e54d3e7f0909ca69b036c0a381b6a633096412b80ab0c294c2e1a881f3013e095a903c3830a4e481a940c16b26310d361a69280a57b0e3c1d4930a9cab4af472a534b86762eba0aac533072e036c0aa4bdd8d5a2f72986c3af26194d262a58cb2a38b0dfc373417fa13a05fc0184bcf87c2125a374c3850dd12d4e1d7820f074a150463891c5065d2d0e5a9862f16852d4e5e78b52a68f4c043b9534583e20a529a1c18903994d06307928ca67f0a44312933d8b9a190299dc0290046043a99cc62b05291a9635286b6a66f15442d4905d0cd21bf2862c6d921894cd6172832ea27f13ec89f5333841e0ebc7f552f1873e4bc2998c85b0de10b9e36f82e706e9498e013801b01bd48d67d98853201d059e38e923482c70e9c931400b82ce002c0b1532f870a3ed2996d2ff1fce349a42dc38b10b54cae0f7809f04c1216e42b885b26534c0481d532783b6077412c53258092037a7e6c58d0cdd0bce422876507063f341798fc6a6470eac990c38f07954c7e36c8836878f0e9c1a383c6a63b0d6c198531b984a0dac63852b58cca4ad2980c38b26014c661718c70a62f0d741e2531581d23092399c12d02621cca989c21705654c46029930f8b8e080a986cfb310a646ec1b5900ea61709ac41788570ee6403a984c1c309761bba983c5c705294c1633986e6a60705e42a590c4a6031d9c7db8fcd05f23f1a97fc3830a4e04d40d7482f871614b43b38fb7105d403e1d2900e905f303c41786e6a297016c8a547698ed21e6417e52fd8b861ada962c52d07164b14607518980a6462297dc029003a037a97cc05300a20c3a970d2e10f494bde2a083a5038531661d28c58a5db4bb4026830e979f18e45e752318d5248c297ac5c70b860c5291bc54b246d4bce32680e9056d4bc68ee86f0a5df077c0ee82b4a5d344ac974521da5160e942a0921ca5db0c3c9728200a14f429c14252eb8c9a4a2a974c2b72582085c01842e18dbe0b82973c05100a60c52830d061175d47be5f58705175d25c61ca815323dd25be4b789710061474e97291d3061d46ee2a083a51f66214c8dd52e5861e174418952e38d821342970c853190d47960a691e4a5bb0eb496e4fcb9f963f1a697c4551a5d3f0e2a98fc2a58b1dbc962427587420e8c56240bd8a2602f42258274a5bf143c28084aaa5bb1c5c8ca52858bda4a1296dcfdb077d42468488017210149be0ba926e8df7154437d86f90cce41728e2c6c102ba4712283c50701a602fa969c38b1f994b4612c8695079943ce93590f30b5146f638e83cc9f630e942a091bd2515311629f8c449baf0e947d84daf9b5e08a46eb52cf85ba0cb2962c8510dd14a9e600823f18214a8635a8310a51b182c2d452858bde1bf2875c54b08d1364e2a590ea8443088411b822b1ce108866c982211b2149de095819aa3e3154c0e691f11f75468e1c591a29f6309ac1598feb01d219347d88c58a4db01dc2534fb19f624a2a932c53d1ab14966135900c83f318fc0fc500d876a403290fc54b07661b6490f523d8a5211643735237a28e1322919c2df02460c3a913c37f0dc9487e33086fca4374234662500d8cca403290bc151062947e60f6829491ff0d1447f51f182d24272139c27321e543ae87584c88c53112c3338628a3df07cc18751e583e60c528cac6612329478602a84aaa3bf01cc03c81968317062c0e651dda076216a8ecc7210d3547460bb84cca38b321c8decfb1038546ee64391f10385465e0a882df232d46e60f090eea01f) (ReplayFast.packedGroup 6 0x419c0859281225505662a89067034e15540818351232e051484e930b23ca01742fb86b31f3e09ca0a2c1db20c901761a8805d09424792051c5510cc2419c04e80bd02ae028c0f6814523f241c418441458aa2198483380b501be056402a84af0d62051484883b7042207e20a2c55120ce1b741dc830b08d1028e33080bd013a028c2a8835102a23f149bc809f19960514122824d062a1a5c3598f9f0c9105162a8866120ce042c1db92ef22560ad416f848906ba11a418784ff03ed042e3308551214904265048475142101760ac81f300b902ee43682bf10d5028e0ab80bd013a198430986970212042c0bd80a3017605120bdc1ed088a096c1f99013028b42047ec410b8cc2027430985511f3e27aa084c55120ce0ee42aa810d020604240e6832b021607b4192825882170cac1dc83170216028c0bd410b8c5607d436e92191bc2097c31382fe813b198404e846c820b2a9c5438cab145102760828661013a1a5c31581f501fe1cd407a80f9017a1544330906705ba0ecc1848345065e0c5c2348f9f20ba1acc0fd409d813a04140ab86950cc203fc39a80f501f21544330906705ba0ecc1a2832f0ea627d204ec10b020a03d407c85510cc2419c05e8515013a202c21b843b08d23e7c34b850d09fe0c240a2459985be20e20a2c3170c9200c435981450961145608280fd0e2e042c269866101fe1cd407486ff023a145434b862b0e4e07d4746851f0aa21984833830914f229ec8a683a115c114560ab8105023a198407a855120ce182430684691f3e1454139c6dd05ba0ecc37e86d320ba41fc2cc410b8cc2154423480bd0a1a13fc28a8f9f04e6419c08543178b2a168c324430d8b9a478a143c2df230109ce1398661020a03d407c855120ce02f40ab869508d2143427f89cb03ee186c2ce928506b20d941498287023a03940ac91e0850f333c4cb84aa84e719842a8906708d23e7c28a82730d2e0c244f54273820a029c30480bd0cc204142a8846913961a5427f850d1f3e03d407c906702ae10fc1f9811d01ca0e4c139829306ca077c83e86fd028a1fe4256427389fe14340ed901d050e43cc0a28d9483ef40541864105820a4d8a085c697258e0c2432441058aa219848338717199602f436e8317076e20dc085810525de09cc34b862b03ea26fc1918f9f20ba07dc3599216937f18ac0fa81050216419c7f582b50c4e07dc3248e8d0d6644044df90ef139909ce33085510d2a11a428684ff076e1544942866125de419c139861b217217142588159028a4ba218bc3170cc21a5c31581f50aa2419c38b91988e6b01ec39a430d89560c342545219888a0fc432449cb89fe143435985c509510c5e3308551062e1a5466581570e2e42444e5933b0cc248624e5c295139548662a890670b8e3e7c82e430b89fe14340d384ab095205640a2830b269d466618489caa0ff0e4c83f4d958d6212b2110c2211b2a08cc739513186b21bf2745c7fd1a871d9c5d38b371956298237ac475161102f605e936286130e4c745421ba616350c07240bd8cc2154418b86f52332086c07a80f90aa2198483386dd017a18ac34a81f51f3e07dc0528de0817b0294330869701fe183c7fc860b0aa2198483382dd06861b4c6a384691f3e4e0428a80bd20ba0c24832c1dd04ad3c1e3b38caa9bc30d0c1304c139ede3e1420d8dc88e6b1544253831683ef076c2e681f70c9107ee783834503f60e4c96783150c9205ac0a6873494ef0e4c90c47538b86171c2ca92f51826265c08e4599803a039210dc5510cc2419c2ab821b0d2e16642348f9f0a1a1d4c53b84f1032606240c784d122621b4436a83150b9a4e0253bd1990ea6044433085510e2e086c2cc8f9f0d2e406c31580f501f203fc07e90670ce241941ac83930dfa192425391310b2a17346f0899726de0c5453b90ef86720e746bf5065a33219842a8821b08d21a5c31581f501fe419c783c2dd07663a2c05e4753a332198410d8697023a15440ab80f50ea60d641c986fd01ca44c41a292e68ea74664330821b0d2e047431581f501fe41943a98f06a0cb198410d86970aa218ac0fa90671d1507de1c9828903ee43ba745c6dd07663f8486b4599a332029c8cc821b0cc21a5c08e84410733172c832431787661bf210dd19901ea03e407f80fd01d21544330906702ae1c5c37f86710d2a4e1481484690a1a0e647458111052a086c2cc859d0b1a4a1435a899706c60d6418b421b8436186c2ca899725ea0ce495c81931bc14ae69b78a7706fe4db24cbc04b132d3a2e2a8866120ce03f407c80f5205211a428683991f3e0474745858d250a17c41ac836505264ae2745c661023a154483380fd01f203d481484690a1a0e6430d85c3068a304a1ccc0e90b8e186c2eb92850bde17c41ac836507323a2c088829719a53a2e0ed8557023a014c0188e8b09e205b42684e8b898e3a2c9b79367027a067c19c93770f4a3ecc0e292a09d173b2c7458ebd1d5a3674210937c98274b9c60980e4a70b1a548cc80f501f203fc2a8866120ce055c304860d043611a47cf8515270a4e1c21d811d25720e4c14983650dfa3fe41a28c12a573039400e83b325724cda9c3c0a7023a419421f4edb9db63a2c73d8ebd043e3c329c2d1c3266a10ec08e805322fa0e4c1438f06a6fb00ec113905aa66b029c21f4de19d963ab47458ebd1bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x46ae64a822d193145de033912ca04b1744812505780ae46aa812c20b0dbe472c96f86b4804f101c0139015194a34765fb840f193d343682b8c0b083634e2013c0270f0b01cc14cc5090a2611aa013c04d0416009c1ec85930b36080c203836106de347497791772172350469484091ab5009e105836106de009c9b691d72295009e1058407009a02b49be802706c20dbc0ed8d1d031e064c14c925723a607f214cc20b009a101c2898373015a4df468e8193031e062497786e10dbe0d841b4836f03b602fc079935105324bb49728277052e16a432086710f0a327c2048ca48f0b356c6868cf5204a17b411287851ac14df6026836f0a1e076c01891db26db101c80a8d1d9a3a4db469e84091aad4db620e840b1a71347668e8d21082234929a8c20b06e60d840fe82030b9a0a5a8edc189031e04a28ebd0c122ef063c0c9831299e71ccc2c545ff9fda348a267d1770115082e652820b17ee17fc2678247196117fe20d85dd00ce08742018cf30f8917de36f86dd0bee1b6a2f7c8130c09133e64a821d0416133c2f788110f56437460345ef899e082c2f7936d0bbe087487d85ff0b5e4de460d4c0d981610a460650fb8d12302a267d36d23b643ec20d8065099d43ee8ed87ab10224db42ef85ef043a1b7c9a891d721f610b486151d79a7210b48eb53798dbe4d4241ec601107a49c28edd36d043a476a9a8c30526a14db62f78251196133c67868d7c973f1b7c36e86db096a2e7a2f7d36d19620da41b785ef19e24de41b78369065d4de636f86dd02f21b6a5cfcb9f20e917be2f7832ea6ef1b04197536d841617e412f53678dbe1ad29b1c035006e308a9a7c035010d4d0e37086dd0cde0a742ad52e988b60faa678c36f06d20cb2656ccad085232a2105c20b19e24ba4977d2ef0826107c68e52ef9a72103469052e9880e01342e983f8a1f716bc6b24d178ba21ad2678c2531961082e129820b1a82082c1298d17048a394467c420b848a33c410e8d170f5643ec1058245192943ee1228ca500e23252812ccf500e234e268bc811049e0914129821d1a2e32c268cc6e10dbe076c1ec85d30b51345e8128d171a3133c62ee85df19e1346668c91d50b6212cc68e4d1999e24ae46764d178dc21b7c0ed83d90ba616a42eb85f31a2e18143448cf49a2f345c30286891ad243ec69c4d17a5d201c49778d0f1a3243046aa8d16a5df44cc9778d570d12203a977d0c1101e1a246b252e99a7a44cc8608d4ca04b40948618d609a6316c42d78d30a5cf01dc12480aca5b709fc8204deb84fe37aa965c70b24d14b1e23c862f06d94ae62d8840d21454ade1c881b693fb102422a85b7080600041f549d393c6274c16489fca54f193c404528d871218c41b652858f4e1ea48c4c7671f6e1f547c7c8311f8d3e062a483ab03993db613f823319111abe18291888b07160c3574f6384fe2b327aacf631ef63d5420e8f809ec73d8c7b684091f1d3d8e2088f62a5031eac86e524d806a4932639c03918e549c6032924d844e021a83ac5eb20e948ce12987268f6f116c02087b710013d8e7b1840b1ef548b617b8f5ea43339e47a28e3f85f638fa8f2c52f0951478e09584ae940f281c23a8a0ea36311ec50151999fea15827dcc52f09be3ee28cbd2d321be070a8c0c2dd068a48b28b3c38f0f81450669386ad24e143fe1c181aea1e701ec66e41c7874a071a81fc34b207d2d1601c8b449acf08a46b350ef86964a021b8c35123c90d7e1b881f50c560d7c14b5091807239e283fc0472361305e9778c16a0fb0dfc92650718a824ada350c4090d41417e0ae905ea0cb0f4487f436d8a3e0db282ec5930c35325e1be8c9685cf06a417350458a722b2a817c0fd023522fe1d188be99270e6c64950138a7240bc2b14fc58b2616843244faf862245441874e01870e06c26f0c359066136ae010801701c936560ee9140992f4b6c0d84287827a0a1a1fdc5c507f52b0629c853b0a6e2b02640c5390a76271a614cc81181e0dac7d74ae1873a4112553c2a918b129ee284851308dd29e62a584c882f705ec1fb4a298b5209bc87945999b6e16646ea4a0d870e06ba4fdd2cb10b127ce1b18359062127ae032880e939b116c6ef49cb843e08cc6d5462783b6189a4dfc3930526459c14b49b7873e20224b5d015095d21c6284851308d121ae290851d136d20e61c38c968ff321d423a88708ea74a9c11e82411a250fee02a83fa8e6b14e42b246b386fa06c2313c1df052516662068dc08aab106c2138f4e8a2b284c23a8a0a861718ac0fa428789160a1a184ccab0ede214493a4299894e4682139c51d0a36283210dc179259d084613f827d1c0107ee4ee89fa83f317141fd41f793ce27cc15f8a0082f7016c14c41598a3a146c4b5415797ce13545f041538a7230a2085c39502a601540db40bd80ba155c39040a380ba155c8df872080bb198402e846c813b0574836405d80ba02740528157017a027402e85510cc2419c07a80f906a205142348f9f0a1a028c0188599023a03941c9923281470d440a281f323ca098435986b125190176051809d017a19842a8906700ba01cc0858189013e11a4852850d076e4bbc2cc912a82170ee49a1405d8146027405e81570cc205641a88151032a017405a909104360cac41b405d817a0274051805d02ae19840ac815106a2065403c81450aa2) (ReplayFast.packedGroup 6 0x452c0138bff183a08a4038880f18020c1460d8e531aa912ce0068d190bae009c289850909661ebc3358c110cfe16b460384690bea2ffc11491688cd7082c0068cd90c560dcc1b0829710e2003468c820b2296016c1ec85130a120dbc28781db08d619ac0398111016a043c80e9383053604a23d7c00d0c1234623c7c5f310e11a866238c3113d630d232ec2271a0112ce2598081001a34643048443090118ee82b84ac896712cc33f800d1a32175c12080270b5a18042c0c819066a022a259c00d1a3221c42fa8481086a009c6a08cf9044e12ca240d015001908be11785df0d1220f2238c23f1a1d00360068ca4860308a464a40cd8c5e18c45a3400d99521fd4006820b0dc21b7c0ed88710602171c2f685a9003e45f410180cd06e60d8414b847108aa25e2238c01f0a020a6441d8cfd044e30540888fc92101033637080cc86031fd4105830108aa115c2388d790e4e311a238c8710fea0c0422b8814860321c4006802704160c0441084711af20a6441d868719f22ed4112843d0882064c68944718602208443887f5004e082c14c883b0f621e3c3d787b320861f6c83b847d0cfe33f2180c871041612041808727188e19743d88c1e8603120433888710fea0034013820b11ce35e4623847118c220ec67c8227044a304468981110f720c02238c5b700da11f435087d90fae000c2388ff720861d444fe80ef0b020af431d48e790e2120440ac5130a1211ac3d8c00d041620ec3d8805311ce090411f8bff102a33a2473c22900192056039811110291ec61148c308cbb144c2848c76890319c443887f5004e082c2898509090219744738d7919f216dc3d891d691cf1fd401388ea89031fd433888e7008221c4013820b0b9a1a444758d830902318441d8cf889031fd400680270416140436e850f044e08946088d13079e415c8738d81096231e41f584950f662f2c3ed8703090123ae2ee85b11885239e03686cc90431b8499e47f58dc21fd469485c710424e14696482190e20a6431587f51a52171c10586e106e61b7c1b081db0bda16a400f8201052e082c3fa8d290b8e076c36f86e10bda16a400f8203040220ec676800d06e614041138c0502223f244df47f58bba34840068027047e090411486891a0e301467683cf064634c469985fd1022410c3fa83211909205605687b9832610f235ac06d225d00360068c9e85ab1c1440a82d48cbb20ec23546098bda21c22ffc69310e1167e47a8b18801b082c2cf92e90bfe171c2cf85b7001a011409580270416076c3049367091a4b7c1f687af0f72410c3a4865d181610ec0c489f519161fd46b4465d80ce0222304c12b0dc21b7c280850f0962359457f8495161223ac31785a90c122c2a2ffc59f001a011409580270416140428785ff0ba212c432e85dd0ce6359424a8b030c5e3892339cf171fda388a32ecd5b1b02115424a8b028bff167c2db800d008a009c10586e10dbe17fc32e8d5b08aa23a41f58b070f5e19cc3d58d7d20de437467c465d8bfe167c105865d08aa19fc583465d8bba167c00680270dbe1a0435a45ff8b3e16dc0068045004e1b7c33885ff0bba18047128813091a12547fb8f170cb917fe338859f0b6e0034022802704161b7c0ed8d5b08aa2bd447483eb08821ecc0268821040209dc87c86591af9167e006802704161b8436f81db0b3e357c2e686410ce217fc6ad85dd0d6b389424684950cbb1ad46b245ff8dc21b7c47a8afe8b3f167c812800d0256167c96f8027041617fc2fc843d15ee124424a8d728bff0034095859f25be009c1058c2326da125457b88eb087e10f4613937c8b3f0034013820b0cba239c2ff8c2326da16ec24a8af711d6309c6bc937d0b3d309e10586e10dbe076c39385cd188e16a430486409847082c22b8b03092a361c4388f1b1b0117fe006865d11ce009c64692b90bfe4db2473c6df1a2d1976006812b004e140428784b118461424289846903b6142436f85130dc2082c01385d10cba4de4235883b06d20dbc9bb8c268cbb138426f88e715ea2bec2d4847915fa19742344c57a0de21c2613c5d1004e082c3708c270e4e1904324867104ee33c40048c5699e31b7c36e91190bee1b6c67c85f319e1309e36e8d7922323bb2611c48d008a16c41f68ff710264ae2006c20b1952003422b8b08801b32a41058c232396143c2808c2709524ba40064e238bba19fc713400d8416388c246802723a61c9c62385dd001a4d428e9d1d31af14db61058d870e4e314a873c5b10b763602711c48d0416472c9b690e71c46167c39385bb1b0d439e8d685c704160da41b7843b031227d4198459f804e082c7118727182a019c01d859f21cd4db610592e988aa2c2247ac60911e9309e6138ca8a3af01049744c278416308c8e586e123ae115422b8c270b8e4db49be93858c821a3c438537d8b8e009c10586e10dbe076c6c3937d0b5217c42f68cfd27033c346c2537d91ce23ac21d848f1add4db610585c7004e1b8436f81db1c461c9c60a803b17f236142f688f591ea16a2711c5c7004e1b845f88c4b007619043478bf9189d309e22b8455184e4df46238bf100ce388c95c4c278416060c9b68c2700de4d429bec20b26db1c9c65a53519ac6311a63ac81310223fdc82189fc984731d461191d784162c22611c20b08aa115c63d87271845474e2ee800d1ac5)) (q (ReplayFast.packedGroup 6 0x8260c08bcb16160f645dd86710d261a541048421107a10247608d991d8616dc12a82531d364564023827f15f600d2104c21d17960f647548eb31d6210542f186211b2e09347438071054e08225e5c3d917963aa42098eae9797102420f8ebe97772c0c0c04b0b87b23ae42048ec89607101c57bc59b0b2618523d7c7af07b22bda57dd09521f12bde57b8db3082236d257bc41d081636fa3d7c4250f5d208641092d294fb0b741c9925c930b14fc1ce81c284370d1410d48e783ae07641ab44918a5a47f461f41818302267447384910feb329c65489db1dad12463fa8a7d11ce3b2c24889848feb259457b84e90fe92bde4ce818192f229f40c087fd15eb1d9c7db8c0f08b630fa0c0c8e712ca14b42cd859307b213cc2b284d30a6a14ec29b853903022bd4475c887087e23ac21e4af587b620520c0c181132529f647389ea94730f6496a49fd82564b4a4f5c3d91d55239e473896493b715b42b58fd6937f0f6c2a989da91cf239c4df84ef133926fe47384d30a5a25e442087fd0ac614e44df49db81fa11aa4dfc8471359243e1cf83be91eb11647584181a592060446e48eb8152185a473c3d9087e029c443484787b625e423c8551102a2692420c38b0ece3edc91e8c0e907b115c22a87b890433f9c61f48158cc211a23fac3d907ba14bc3fa84ab101f1aa4095916e8feb0f641ee91e48fb71b742a38fd68fb318ac3ddc0c10f73469c61f4491891e12448b747af87b210ac20c8f4c841b1254106478f8b723db218fc31f21e115be031856e8f13019c01c8c888d4316cc300456f807215ba33bc391241d19ae1c486310a3e1b9a31dc4570f1112ce31d8ed91d96104c75e44898222061c0c980a7091206341918049099a12cc33580f10cba2be45dc82351c6e124c2488ee51f823aba32ec65d1c8e12ec763466b8646133403b818d004e46d439385031a120f3c15686970ba22eec5dc878f0cba3afc33b8ec28cbb12e425b8e4e8ba31744717848f1c71174624984911d6912ce26684b31d7a39ec71a8edf1c9646d41e784bf1d5a38b476e4489814e044435084890cd617442598e7b202a0f3c25745d18cba12243358323030e029c08884cd0d4201242e88e4722aa3b1a2e8c48d0ba21eec037806d1c11174603b8e4f197e3b9c25c8af9046a17423c7ce491d763b2c76a806f0f7519ae244865d0d4212340888199065619ac7658ed51c261ebc75d466b814e1224350819906561974246807702220124335878f0a5e15c428284ab249212b2335c66b0f723afc70b87af1dcd1ee611f8e9b1c1e3a943d7c06d0f7519ae76c823f1d3d122632e86a1014e01dc088804909a613ac0c4819309c6122440181ab019e0344335878f0b5a17462e880f08f1f2bd457d847915fa243c236466b9d9a3a7411f8a3915a22bd457d8a7d1956148429d91988cbb1a8408880490f1e19ac32e8189032612240578ebb1d9a0f4c0e98e331c923a7402180e7023e01bc42346f58b7200d2335c78f022219ac0c4865c8cd71e3c0e986a1091a029c02486f50cd6064c24480af01a23afc1e984090f5e01bc7508e3705ea010c08f88408f5f078c7158e5d1cc208c417a90c11fa20c547b18e6c8cd719ac3c746f58f1e044437a448980ee0774018848905c6476a37ac65d09d608d437a8b148f1f1a84088878f0092044403b86a10a061746013846d226e451c2fa9153239a1744258478f81e2138c981817906460662350c48d00ee07740888049031e0634803815101a207f435080f11cf212d441f8e7b1ce639f411f868909ba404430246a1831a029c2d68aff031e19ae088865d896618ee31d8ecd082e3aea31dc42908223afa312c52f0ae116b611a82311d41167e11a8cb089673af470a8ecb1db212cc20990cd0d6912ce76c84b31d79131e3ea8562896716cc11a874a890317ac20a880c87db18947e6864085ab2c545f485fb1785082e02383ec806b09fc1189040804f32a40068035004e10dc80a4027801a34643c7820b0a12143c01382d5098e2c3a16ac2d510e111c61c58fdd187d0b562cf8481001a34642fa91aa804f009c00684b30ba60f6436f81db0cd616b432e86591041009e105800d0902167c2598cd904ee009c36e8d6f08e21a243358b19163635c416a86911ae9167e2cf8035001a174c10585010a1e0f3c31d466b8c9a21c232ecd45096e3bb22d6cd491b1212dc6b8459fa3860032240c035001a120421c8cb0806b3294370800d07b21b7c2e98c57001a346401a859f21f619f460885ed1831167e01a84b3004e082c344867d0b3e3614680865d0e4e276c3d7459f801a3464013820b0bda35e467c872713b6311a01ac027001a346401a85ad0966175c105859f0bda35e467c8727044e19ac82d459f8966082c2cf8cfd1a021c9c69f8c308c1310d480a459f801a174c10580270dc21b7c0ed82271e1a35f42cf90148b5b18246084035804e16b401a8bff183208a478640358966082c013806704821a843d88087006a1ebc39393808f634a0439f47af9e1a313a350c4b3041633f4680872710d230c22d6c5f90966082c01385ad00ce09043508cfd0e4e19ac8e046a180ce12cc3d78067004e1a8493847af8bf200342e98027041600dc335872718f6203c82b8d148d43009c83c466b801a174c013820b006a4d8c82b86a08b5b003468c85f30416) (ReplayFast.packedGroup 6 0x4872162c0fb058922ae38188a3801a20544d6489fa6aa4a2a423c0c102311f6e40a83c98e0626b20c0c45708aa378a006c00d0302267442383c883030f2400688eb0fb6060445588a308ee13bc44f4181879223ac459868b030122ce2cd859309de257c30a8bca87930f242d085930c86202e4848ece8feb0d4c645459f91c213d447443c9801a0f242c9859f075a168432087f5199633c23fac39701b206dc08e82951916093c82b47558e1a26922cfc00d07921f6c4ce89430e4616842c986410b3e3bba1e4c3c9137e1fd43aa880a911f03a4430c0c1022d202e4ce89430e463b5a3aac861001a0edc1e486dd0b36164c1ec888f0eaa110430b83471fc51d561c7826b0b26007c05487550222202c1488fe305fe080a3aac38f194e1d52447c59b0b2618544474861801a1fd4475899d09a6218445988d90a4214ec2b048618aa20f6c23580e90ff63ecc49788d907424dca3fac9a5001a23ac45c87f48793269400688eb10c21fd41c787190aa20eb437c83c9064a3e0467847f596161fd2430c9a5116621844ce48b9871e484a086ceab139a3b3a006c10d134a2444006488f95ea2592376c027052504364ce851f132a166c2d0866f021a23ac269864d07b625cc43a80ff08d614d42a5871d0dda0ea47fe888f11720e948094713814e046a376c99d0a3e26542b187130ff61b0442986ed134e253c45c892511b925ce4ca85a10b26190438e859f1f29230e23d847512e51c4e38985630ff63ecc42988c3134e25f44c984791ef5230e809928b1185264e38989a7129e25f446e89930ad211e425f8f988eab1d541568fe2911f060444748c3873e230a680c387050206c245cc181117121fe013837306c20a4a086c3db0aa60434235487590ea21fa645c391078923ae038859b0b260f64475896490eb11e443a4af597960f647558af51d75250e386871112852496386851f0a761cdc38685a10b26190428f837f0dce3ed41638909124a0e5c6454cf18aa200941ed802b209e11a2503ca0708f246c23ffc7d30ffd33b6388922685730edc15c446788ce0efa674c05d2329328e78387fc993b0604459481587b6154440a4c8d804e454a645c0d91fbd1f8e129861a89374bfc3f1849a9913174471a42b98cc60ae262bc38d18ad0ee61dc92be990b103c6cf4c799e06089c6d44c77814e067a610cc211a8d31867ed81ae98af0b741a08312989f255423c895e98870e8c8094c359b4e088c74b4c318d821332613c7fd1f6e349a611c15d0ad1307e29c92ca93d70f6499a499f8e0a26b2104c209133e27ac2bb4209933e166c2c982090c292ffe1298202841340e429885770dfe0822585c70f12951f6e0d285310fb5246e4be927512352bee2988181113d244638089ac8b3f167c4d24909921225cc31c8910921318bc3188908933f01c41ec843d12c920b632e8e4a8f5f0e3c90a475587524152077c82d0eaa03ba3c3c2550c351d1e1de8e988b4b16e496d407180e21694205841d1d7516961ec80711d56104475440718e8e0f64585821d1d7a267c1268255183e01c47948afb0f0e3d541de85a48f0f19c44cf86930d2a1ebc8918f668b4b252c585874707b23af44cf8255079901c61ec8ebd133e101c2cd85930c2a3af42048c231f0e1d1c58583d9133e0934796807104a62ffc02385bf04aa307c10e85a50d1e1ebc2f287870f0646940f58f8b05d24bf2611cebd0e8e2c2c1ec899f049a1024796825317fe087460e92810ef1307e79a84091e7d307613f86ba960713ec7d14afb95f62c0c76c4afb9d7a0f6457d4c0193e63eaa585cebd080e166c2c9861b16152ffe1ec90231cf12eee1c7911c96170f644cf4afb881a3ab24edc27d1c0d267e4cf8f57081a3e124cfc41308123d92448c59b20b91ebe7c484091ed11c4e38989430e16269a389c71311211d1e3d78746932b16842cd85930b4a225c4ca8701133d225e381870d134d2246383894e90c31c340c0474787b21d1c6db8dc1081237223a3c3d90e8e10542108f4e8e8f0f647ab840f1edd167e31789788413060445583d9041210fa162c3b51f75082689b8861015203fc44882c5112d00360c085a10b260f64104859f0e8e00344ed856d0a621904451843f115618bc7588ecf08ae378c4308111226d276e0c082090b3e1d1c006851789de40e2006c035113e14c40068ca513b640e2006c0350fb616842cd83db07b20f742a28517001a3244438846b0cde0ac464a821f26851d1e662820907b60f7445985310e8d167e0c0859f0a6222ca2cfd0ad0fee0604104859f13b60f6421e89eb8d2619ca3fbc03512c919ce2a290668b3f00d41ed83d90a12003464f8cc5194a32446548469008e1a4c3488cb10b3e19cc65a47478a8a145a104c1a5116500d61ec803483030f640c08209006b1d1c01a89eb0fee328c20487f4806b32942068409006a32c24f5c9eb0e8e0f6c1ee8afb0ad615b428b4afb95f600d425949eb8e8e3b24585840b0fea3b823a3c9eb07b2327c75c8ea9193a10444ed8eac84130f641048eab0302082401a874715eb103476647478302082401a8ebf0846267427987fd15ea25e201acebb1dae27ac20784070b36164c30d861522ba087434a8ed11b363b3c12a8253049a16dc74e8e791d12011c0388747006908260c084070b36164c5e582090c352bee20e84091d79))) (q (q (ReplayFast.packedGroup 6 0x1b8436e87ad0ef21e0c1f686410f56204c14e85c917ea35946aa87b683ab0a6437081d50b2a190214cc02706e60d8469a422f860e3314013837306c21a2464f841f045e144c348895b1a6a07563c28299001a01241b7850f016a0752289ccb90b02176420f86890dc208d431d86a110261e0c35d82770c921724289903314f5144e2d885cd18a508be0068cc503a60c1c64f841f0b621a2401386df045e144c5fd82350baa30643678c1b0b9a17ba2eac02717f608d42d886e1224e204c3c186bb04ee19242e485cd1835144e1838513193d16060138c908a27331420f8689178a090420f869119721604893422f804e096c64a841f0b621a24013837306d208a457e8691056a2b8c1538ce11832011c1174489801a01241b7850f03ba063403b92e7030e04a492b4307993e074c01385130b6e0c1c2ea84890bae1a044038e790ce6011c96b48078bae115420f8bb68baf009c1b983610526336c6ad827f08aa2ce42048d4089130034013837306c20a4c37086df0bae16a42448cdb1ab609fc22a8904891307742ef92ef19ea11544a9430783a6144c013837306c20a4c24483070bb6177c97787b708aa2ce413f8ce5064633223dbcd69064633d2244c02706e60d8414981d319b61edc6ad4307804e0dcc1b0829325de003434085b7004e156c73c845516720a046168307043a09041148bfb140612246644307804e18048c98813008a3fdc63483e7060e2006246864a8ab71a042db804704fe4b62289c0271abe337c6bc8689008e16fc11a841f0a26156c71388131fee1e0c10581eb091a33aa2adc5db0bbe3bb41918cfc8a2700346bc80270dc21b7c2ea8d870a26175c2ef85a903ba33f2289c02719be16fc71385cd1025074e0068cc5004e1b841b986df06c2156c0ee85f1049616a430e89b5217217143498293102a43cc0e98c9f196a009c648827f15a22ce4119845508b6302c85d8c4083a7009c0e98d2119a234b413f85132176224422c8c388a27009c66885130a12301411992731391074e00686df0dc207742d485ab0646225c6af8d651ad21a7c6b080271cf2074c1e886210bc2201c40e87791002307462082332176302a44bc421083a225c6b781931829225e22a8bf71123009c85d8b4704fe221e1408c2c902b33142ad824b0c3a1a4c53d47db84662fe23dbc27f08aa2d1a2adccc50f6e17fc12a821d194a1b8428985090dba11a48ae85ed0b8a19bc68e829d0ab632523dbc5ff0c3917360238ff70f06082c35681ea89bf163436d44a9890e137c25445a1801a0a5c14980b52011140e00683af04d60b741578fcf03560d7c97c803122524c4a268c36b06ba0c3a1eec6dd0e3d020e00680d521ed00d600685cd18b9007e0068503010500363db800d102a269400f82c7125d007e01a800d102a007c62f400d801a1f6c3db89ad006a267438585a0801b1b0400683dd02f213421e4c345230d00361e4800d11b116862d08d4a801b263c0068035133a1edc4d6870b12ca13642d0851f2299056619c930c801b221c006846d01d21edc4d68035133a1c2c4f588e109da05648a687da90eb12fc75e480b85b61d820b8c0fb02e11fe63f087d0898b1b0426247db879223623dbc01f12951e1e8a687558552404a383c37d121d11ce11b84728ddb1c1c3764341874e0d02376c3a3254d19161d48fea8b4303a4006846c87b70364148401f803e221a1e4c00d07b6154c234401f803e00341e480d921163fc21e4c035079226722cfc70324e90d061a091a089a3152c2684593986a3a1221ecef9046208d410f8f2487b30d3c95743c9993a1f6c3aa420181fe0ada038c3a7263a1f02015c7370dcd00961c887c0803f00d44ce802504020f2421e87f907b60034234854b003e00ac448896500e213c49548cef01c90f264618c4e840308047e28ece8403080421e8908840318ac0128035133a00341e486990dfe1bb403884d304010f260128af6840300341ed8979123213d429a8468804b16842c980250c8a0f244054025804a00d44ce87db193900be2db87b6804b00ac0128391001a422c87140258792007c2c98a39040239e401a899d102a1e1c006802f004a0f6c0158469211611b407f85351fe223846ca859f2176272a1e4c00d07b611a42a988d9001a11b407483db08d2154429a83d909a600d44ce851f07911fde053811c8f0f1bfc00685a10b26192434c889687930f2486a8563074a1ff47db891a887b00342d0859325650f661ec843f087a334c01a899d001a16842c98649211611b43c388750d321bfc64e8391211d1e1e006846d07b210fc203802f004a007c01580ff015236544708eda8ddb255431c89028ce7009c13f8e7884130dcc37640358ce6003600688a3133a082429892230069082600688a3133a00d438d82090b370e9c9904209806a16842c9801f005603943248887001a228c4ce871b0412166c2c9811d079a1a7421d8786806b252c45588a3133a082427780350dfe1fda01ac8a3133a42b410484ef133e00d457d48ab8cc20032451c00d0cca00343ed8fc30a3e22ac45185390c9a27ec94588bf0de123a61a48fe291931c2c4db48ab910e26fc45588a30c9a23ac4888955119201c41d284d311d12446475847512c923ae46c88871156228c32683a511c223a628f901291c3134c4f548dd9e3e08a478248b381d2) (ReplayFast.packedGroup 6 0x325c3d280c11f66071407481169287198c15a492f83ba077c1da8908924b1c3c4d0491d8e22266248dc1dd03be490a06ec3a701b92466429876105461bc2180c7011ab1037618b80dd122a25d431c8cb483a707740ed830103a6336a488c5631fea380206ec91501ba18e44ba490f84fe3a022e6c5cd126924164828c78921303ec15940dd83ea03747f048dd83ba076c46e48fb887a23ca06ec38d01ba24d42ce821d0b2a076c0ee8e8d0c2e077c48a81e51cfe1a3c15e82b512551736356898081bb24244798391071a0d4c2d181dd003a077c2d381db00524c9c1e688fb25fa173406e81111d4639fc7478eeb0566386417b82a51239242647981dd03b6277a47dc5a3079a17342d381db1bc63a8c73f88a325fa23ec17b8eea8617077c0f0838f0c4e0c2c1ba49058466087c6d649038b4616541cb88eb8c82189a470c1dd03c2451246cc0a50289230e1ce839f11b522fe0ae92f6915716740ee85a703c20cb419983b30db502ee05d82a5123d038600e802901c1228e140827d1cfd19263248eea912f1c444a346f78daa1bda04fc09f03de095a448c6630df9221e107901e90e3008400b80de90d330dc0e1485585ba0d14189480381fa200a414c3b501f6072240ec64d08d9205691b846d100f05743268fb09003170c7fc47b787523eaa3bec3910a6247a43be8fa28cb714dc32d47898daa1b441b4476d8eda1c1a3c2c52118cd1df67c0866719fd00d6135900305663f7c01a82908ebf151c38c83ad0df103be07786568ea70df463087068df73ecc2b446f78a9a1bda370c7671f6e4b4c7ea86e48ae714c42b9449b8a4e04d424d40978142025c01846cf844e1792339c5dd0b6210342fe4667816a014400646199f760d640de42db8bda1862090c12105b61d7c0b2465b8a36158a32cd2d31892303a225c5510896199c237400d801a3ef2301c00d145117be00691b88bd300349c145db801a4da22e4c00d132d0506006814082ff00340bf429b801a0a6a2d4c00d266d160e00686588b0300348f8455b801a1bea289c00d2255143e006909c820300340804501801a435a267c00d182d12ae006926a894f003432d43dd801a401a0a1c00d02850dce006925686df00347224369801a16a2018c00d00610be62108d2e84bb16bc2c19132845f015c86542098d12133a0f5c04d17fd01ae68f916c8003129c1b483dd000207ac8d58027195232546488c9918b616cc03585e9198232945318209173d07ae00083dd06d246ac2fc802703d6097457f402b8a3e14e401541eb80020f741b491ab03d617e401383730dbe0d841b78259031e0c3c57582f90d6e17241498ad1217608ba253c4a707b90da61ee83691a1a0da41ee85f90002009c130875315fd0da6662800103d60d841b4836f078a423427281890bee0cc2253cca5082632a217dc4850a4a45020ffc04f07ed07ae0f58001004e1b7c1b0836f0a2600040ff420b894e0cc20ffc4ab004e0dbc1b0831117120bec64840898072018c04441eb89560f7400081eb1a4a009c66b80471a1e08e42d986df1a7a35b485182e90bde204c7fb820b091a1af42e48d6f1e2e355a0f5c4ab03fe0f740008581193e32642d986df0a121b742878239218e14042ed81b51a9a156c02385b30dbe3fdc3c1820b03d6123417486bd0b92351478b8d388bb716cc6038c1b1ada428c17488131fee200410545018a0232922adc8130c0620a46a84501847245c486385b30dbe140428785dd1ada428c174881310223fdc821820b094a12342ed8c7d0bfe1af42e4855a8bb7060c641455b98f631fc2ed855a895732b41ee41ff87ba12ac0ff83dd0bf2000401384ab04ba46ac57f46079fca321a255c3dd195a0da4000802707ba17e412c91ab06de12ac0c1832c89570004013836106de0c3c57582f90dbe140428786b70c96173c25545ff8c96427c25545ef9a1e0bdc6b942fb85f632622ebc5d7164e18bc59545d78c7218c45c745d5801a05149a043dd99623314000836906c20f142ff83dc85f70bdc65e42f9804e0bec6668ce305f231a217dd05305ee0bec63645cd8b821a543214513a2a2173c18786b687db34dc831934e8533019463942098be632e20ffcc0d085a10bc6ab41d5a6ea1e9a019cc6b202e35da000c1d50002013c0c681930065074e11a821f19f100ce280850f0c0d00060ea81d3198a009c14c8209000239e47148cdb19be2fec66a824100ce07fc019885480030fb468682350a26204c408878320861eb40008039225e301a289c2350a26357c69c86810bba1a82289c23521850fb66ad8d79182235042dc8233060f10543c4420984121b842e586430d2221c214cc209004e1b8414c85cb1fa2190c3388691060e39e466d8bfb19aa30b4670824110d10c1e13e8c4717e2339c61e4299804e0a6418383ed19be35e46a284898d12339a1f6c307045e0154013827f0d0e336c66a824100ce2152183c02717f609fc60a42998ce6357a117c027045e221c66f422f84fe09f46254209804e0dcc1b082911fa208220eac1d319620c1c66280270dc208bc73c8d210b7e08d40ea8d6105324bbc89388130c9217242e68d64853319e40138e79046a3484023837306c209dc14887ad0efa1e0c3ca8813224e109c605848919ea0a9c16841d59a421a440ea8c0b053209dc3234299884e1a440138e79008e)) (q (ReplayFast.packedGroup 6 0x17141838edf086a440c2dc84a107e916e671d8da51de638f40338ec6860f38ec10f8e95060e16e43a68da5049a013c056474d89a60204119842b139e092c0cf45b989a638ec021840708723694763823317f23bc441d824b0acd0c1e02185c5060e101c21c8da51d8e08cc0338bf90f1e3bc43a68eec860f0c1c76f85b91b4a093407f90f28b73010c0408233085604740458fd10e823bb43c185a4860f10d48818da5023a08cc7e88eed1d8e16e413f8306843f087c763486d84fe3bb2433cde51fa23bb21ccc4211da9087e1cc821f1b4a105476a421f8732087c75b855d88123b5210fcccf043d0e662ae8da507323b522aec0390e51087e773821f1dce104c76a421f8b66087c84b4399843e0e642ae8ee690c7394c3a54399843e452470f8073073237940248e5102221de483f8eb708723f448438eed04aa16e42d2827f1d4a010c0f38e3b05ee45447794399843e3c34778863b1d6e10e48b5803f0bda16948af8eed1de61a3c8d44143846600e470f80b503ba01ec0a183991d6e1084411cbf91d8d206e83585828cf319e42ec842d1036018c1908e4e8ce731d43394473830638ea1f6c3ed08e637943338e3a8d9f10d421d8eb71b4a11542db803b00ce208a35acd27145d06a60d4837306bd1a461cf8539266100d61d7835b05c60b941b980348c8b1534322422f804e08ba106c045041919ae032924c8c8b05e48624603804e46ba2d4c0271ad5160e03286ce8ab70edc448450b88261ad20e3c541038d119e013917e83d7171c0f5430f8e1a19aa103c20720bd05ee80d817a85ff160c30142a7876616a2151c70519250a7e11b850a844b009c17f40a98766156a016c4670ac500a61ac8c32803b2454014801d071e189c0ef81db052202a406c85a30b2a190449581dd005a0eac99d82250d22265a112ce97054a3882054c1df03b60e3c14880c10c4e18ac112401d805224540ef81db0152189c14a8fa706ee0e5c4a38935018222bc0e8892b073600740d080c103ba076c60787650ede21447e382ed05ee1d8414f8e70815300a448a894701520d640ef81db05220304315888303be076c1ed82258f7222ba054c0a9054624ac0ef81db07b60892151c0a910da00b41cb8224815302a443682c710f502a605482c70586219a054c927059e238c1a580a8844b0e6c457837d034218ac0ee81db187e11c4422884f06721cec18792d3126a0bac17a8761053e0a8c78286911e01078619c903a805b18ac0fa8fe103ba325466282a70d2222aa014c029128e24540ee8645131e21fc1c788eb0d223312014c91503ba076c1128863125e00a40f088fb118600b419c88d91176237c47b897d10b6254a016c37d03b624e41df402983b6077c1ed88ae80470edc1ba401d803a008c0168029192e2654290896e83c30df40ed81df10c60f6c11281dd231e23ac0e887730f4e0d6415980e910ce24bc0ee81e11116236484d88bb11de05749b5488b867235744b2486791e20d2c4594863844a218c44588b50696219a45ac59d0b2a07740ed931910cd22ce2ce859503ba076c98c88f09117076c0ef92fb05220d6448d488986a2257a431c3970c4e168c2ca8641075e246a112c1df059e089443d88fb111222cc8068862844b077c0ed83db044a0df4457422583b6077c1ed892f059e089444588d111f6074446188db231e233c42b87a70a724b2c1df86c106722382112c1db03be0f6c93088b303b6089445a8d5d1273463c3d343db872e0f6a112c1dd03b60894118833b1992331c157893891670ebc459497392e63572459c1dd03be0ad4159864d116526961d793569343323c62c499f875a4212492c925128d23ae2d1859511d5267601f8bf32081265e7488e1b054e38324cac52b192d264e277857691bb077446e8145843e08d479740a98b3a1654993814501521852185c30b01b923ee0ee81df11f5263e1d4830a93170644841498183a2251a4a1c37d0a5606ba47dc3b71285074e31389b503a512a626c8c54862f1c144d441d1915e074418b83452162260437f8705206e26a218bc3170b3a16540ee81db2632185c47d43178b2a169c18b86b703a222bc4c584a922de04ac7dc898193024cb449a44a983a20c5c2ca85a70d6e150c00e85cd0a5e12a435c83f893171c144d4897912560b0c47988d911050c5e4af8393062e22ba455c1df03c232dc65c837483a3074445788ab130b1c54864497da31e1dca18bc915003a00a44ba831701ca032c78e48d5907a3ae2455c8ab11a925962ce859503ba076c16788bb11cb0d2c98c48d5924a2684472839d24422352472c4710c5e25d2455c9250672262c4d082cd122a0c3c49a93010ee6488445588d502ba261246fc8e511be0c3e1c9830e910f0afc495485d890a126a188c343110d0c3e0f081db0622203c18741d1915e16742d386db13520e7c382898b0a7a25f429e852d10ba1c141cf837d03a2488446a8d5d10d211c44aa8753192e1e940ae81610b6a3ecc4298965038a321c945893501621b14361862119e525f60ee81e106720ccc197815d06b20ec44af88d5126a4d1c0e1495f83c2076c4af49798a8e4a724b9c7a51f66214c4a9496583ba07840ed8345259e0d644afc30f02a22a42451c8a31bc60a0413f8dda92b7147c67649559f960efa4a9cc5925e64a2a4a7c15d0985252e29d8521077e) (q (ReplayFast.packedGroup 6 0x3b1c7278069002e3adc65f84671d0616fc01a8e3b081201f476f8193006d01f632e9064806f32fc2338e83006a38ec2f88ea5033200dc21d90b91de5012e00b8eb7197e119c74180351c760c847528ec70812062476f823122e100de00b8eb7081208c43bd4035806a00dc6d2818f1dbe060c32e40379daa005c75b803b084200dc727806300963a0c8e58ef30b7602143a08ff707d6115422b8eed0d4e3792025c2331daa00dc7278063002e3adc210803b0096387c033c83b10463bc2025c0171d6e108401d808719f61d0439f82771fee410c17c8eed222e3bc41948ec6807f005c75b803b0b7e410413b82f91dda445c77880511c3e02d40a180e4806f3b1c65f807d045e3a0c1908ea5047a005c75b8ed5084202040ee806707da387c01f8185087d00d601a83f5006a46b474180171d6e3b542108081046600dc763403f9daa03a400b8eb7084202041034035802e3adc75280351b4a00fc0258ed5084208f4103c11b139d012e01f80351b4a3a94879823d1daa005c75b84211a5500fe7638ea5006a369411e8407006f369403380171d6e00ec3f48086806b060c03b8cdd053a0ebc65f84671d06012c75281dd002e3adc727918706620b8c01880af006a101c76a8ec700de00dc70f80b51bca08c431d4037a21a100201ac04b03ba01dc171803119ba32fc2338e83031e3b7c00b8eb722b603cc01a8ec70816133457c8b8503ca2cea00bc03f1b4a00dc773801722063a5200bc017006e3b9c01f8da50306393c10f8e83235a081c752420384a6093a044c1831c9d00de00b803708fe3bca01bc037080e3b1c2ee803f1b4a10dc76f80891c9e12943e188191daa1a2477f4089807e36940c18016807f3b1c00b803f1dce022474191ad1d4a32fc02c82031c9e16a474a822b0f3e3b7c20c87b10115080e00b803f1dce1e7c0448e83235a02040ae819c811308ec00b803f1dce1e7c76f80591d8e11fc77982031d4a17141fc84070642393c32e823300ce1fa404442038b7a00e45a282f7046e473a01fc0370bf2020400b8ed5088600fc25191c31d0500fe2448ec6806f005c02c91511de608e410480371b4a40547418039234a1e0c409803f249e3bb420186050cfe3b5201fd0151d06082400b91511de608e401b8da5007246943c188130efe20cc17b848d094609742178ede806f090c00b8059006e3a0c2e991b5048a080a01bc3071dbe082411c801722a23bcc2d782f7066a123401f877f0f0620cc409803704b900fe00b91511de60bdc8d281e7007e37947e8886c866b1cac00b4307a366005a121ce95002e090c25191b5049f087c74142439dbe00dc00b91511d2a3bcc11c85af212e3b1a104c239002e454477985af1d4a082474181db236a0c1c24684a3049e090c76f8da51d2a10bc8ea8811102e20643d587eb066a340c3358e1f1bca199c32e84dc84133a9410f8e95080a09246d2803904120c8472780631af61e3c4334439889a127a104c405047609241044405880a3694201823915fd10160c680168477087c74a4239802e087411c8ea5060e3a0c11d83f5831a3692183c5d320ad08e610e801700b208e474185d3236a080e0a882028413100c6d240e78a16387a01bc4291da9005e76380171dce3b543448413002e3b9c07382090086430477985af1d8e177401b8600808708fc250403780863a0c2e980e7041241342468437006e387c039805b1c76204c4088759060e080c056818905d204447278de5023e00f409c430781ce010c74183071d8d082600b8ee701ce082476a86891d8e3b7c20b85dd00863a0c1fa83cf1de616bc2fe8811208634ec727832120ee3a521facee70d123b7c20b8ea5047e18144089105060f09147288e948413010c80a8e8281cf369400b8ee704823b542168208808700dc70f80171dce38ec021821f0b6608d474a83071b4a101477685cb07ea204c3c187ad01ce09dc75290931daa19e477843f587ea3b9a202cda5043e3a5477382350086078c34085a50f021e0c19a881308061a8404485d91c9e34147784403885a3b52183cee7060e1e0c40983f5846a16cc76a874b1d8d0c1e11a8c6b0f5a40c46f24037802e3b9c01b8e830b6608d47638ed50a1643343a5406d8d123b5202fc5a504fe30aa01bc5d300b6005c7738cbf00be369401b824500ee323476385f500da3bc480a8407225e161c3df8de5104e1c9c67b8eec806f005c7738e951a061e343e1803680bf005c7738241202a101c1048ed4806f3b1c2858ed4802f3b1c76a80171c3e01b42e28e3b07ea17b4201803700be3a5410f87e31d05017e2e28306806f38ec00b8e1f00da100c1fa85ed1b4a00dc20a87291d2a10e42408ea5047a45dc02f87410af606543c184048903092c8cf4405997e101221cc0170236369465f8edf0e9a3a0c0cb805b0b51100e65f8407087210d46d28edf006e1ca474a80850e821cfc3c19043080610042bd865d080b01f419086031d4a3a0c118918c87eb005c2364307849a467202fc41520b5005e71d830700f201cc03d8e4f1b4a3b1c74a821f1d0600dc08f805f002e089c2028edf086a46d424683f51d4a09448cf930f0bda0ba477881390f1617921fac4811da90c1e1838e8307ea182476f44a183263a921facec7060e3a0c6678da5197e180c74a82271c7600dc032841921b10c1e76a821f1d2a) (ReplayFast.packedGroup 6 0x3741c781d300720f04185401d80020b2400e40398072166c06e4039807200fc492803b128e0744021c531223d00fe000821d0b3a165400e88dd05920af430b88fb123d00e60008043003a0b244a3400191e6019401c80011106155c03381df03b60f6c497803f110e251a000c999110600e401488f300ca019c01c806b0a62447c02181df03b60f6c0d281bd076207740ed8fe11e22000485d861304b501ae479806500721524298859d0b2a07740ed931913163e8c1ac818b228500fe47e890d0e22007201cc8f300ca00e4952900b01c20d2c46c40398b2a23cc032806b00da01bc2d3803f0d6e23ec37f806703ba173401c933b1d26387400e8277017500e6479806500d601b4037803f0b9a16542d386b70dfe07740ed80a504b61a4c34a81dd03b6007403e8f311e4237647ce8039103d01f60ed890e80df16742ca81dd03b62392036d0c900de402c2ca80670b46190c036406f807e17342ca85a70d6e019c8ff803b1de901b649281db1dde3a1413f801c80d723cc032803f11e6019403380430b3a16542d386b700d601b42e68005215e1b6a036c06511e6019c0218947118600741c486c1057e01b41df833911c224aa036c7a71f6e49d44ba406b8b4616540ed8e81003a09fc13b864880cf0374481834701ba0e3c31381dd03b64b42032c8f300ca037413b801d01ba0e3c37f83c680cb22bc0338947130201ac032801d057e1c8447d892a80cb076c032406b80ce26040ed872300c9019e4a3898112390196742801d04fa09fc3dc406383023772030c0fd0c31015e086818111e9012e0a28e8480870c5c4a3404182ba4b8a01fc395111100ee44b891d127d00d60f8865e802f336402b84ae801301a4058872c800b002477380171d6e001420f8ed4800b001400b803500121102017cb030399001676a803b1dda001474a821f1d06002477385df005e005c75b86890fe6359c6f28e1f051e42ea01dc0091dce001474a85df005e005c75b85b10d0218044088e511d8d00160048ee7000a1774763400580123b9c0368005005e005c75b80091dce16c430091931022410c76a84550fe63bb46f28ec70a16387c81990bb051e3a0a002c0171d6e01040238de51d0609143938eed000a115476a4005805e005c75b80091dce16c40208de5008e3a0c12287271dda1a0430088112086204c7fb80451c76472c779800507a20f9c7d286211de23b1c76a883b01cd00be0218da500123b9c01f802f1dda00ec74a821d00123b9c65f8cc1009a0c341468289047e0c7c752403b801208a4773402f843a002477380171d6e09041148235047e1a046d28e951d063a9401d8de51ff600bc70f883b1de100ee65f8cc11a120ab47788ec71daa002477385d9002e19cc75b4035806a369401d804380120904773403b9d8e005c75b80351b4a00240da8ee6806b00d401d8afe806b00ec0048ee71d8e177401a8e95048a09247418ea50086406423940439c9e01bc0048ee7002e358c75b403b80123b9c01d803f846a3a0a01dc0091dce005c11f80431d4a3b7c1e78187031a197425785d1099a2ee201bc2e3252500d60048ee704523b1c76a80091dce005c75b85b110c500260048e95049e00d46d280371dbe064c01a8da5006e3b7c0c48009066500de01b803b1c7500de76a80351b4a3b1c01b80091d2a005c75b90770f7a3fdc77e845508ae3bb49198de48077002474a80351b4a00ec76385eb006e005c75b91cb1de6123c87e8088807700d46d2800904063a5201bc0171d6e15747634035802e3adc1cc80091d2a089c01a8ea5002e3adc0048e950076012c71d80611d06094401b806500d616dc01f406180ca16fc111806a809700d475280091d2a46b4127403f9e363bb201bc0091d2a089c77880351d4a002474a8065006e3a0c8d68e3b103644b201dc0351d4a3b7c0048e951d8e00ec01b8e830b8e094411385831de217b478d861b1dda1b3c76a403b9d8e00248848e94806b002474a8035007e1e343e1803a807f3b1c0048e950456437201dd0771d8d00de004823a806b005c1cc8eb68013005c75b8009049a36941cc80171d6e00241268da50076092c75282471d06087401b87410e863fdc3c1879517de1bd435d91a5091a3bb413b8ef30a22445c77b8ef10cf60ef400482471d06087400b8eb723ce379401a8e3b049a369476a803f05520b4a01bc0351c76005c75b8009049a369401d824b1d4a091c741821d03ba46dc2b78e1f1c9e199c76a863b1bc900d600b8eb7001209346d2824b1d4a091c7418ed508420a7a004c0091b4a005c75b80351c76011476a8421006e3a9411e80671daa002401b8ea51b4a00d471d80171d6e108414f8e830b8e32fc70f8061032a16a4763895100a619c43668de4806f00246d283211c9e018c00b8eb7084200d471d8045010a1d047fb8d231de600dc6f286af1d060be47768f1b1de21f6c7634037802e3adc22b8d3707d23a0c24683050c95002600b8eb7006a38ec0228cbf08ce3a0c01b80091c3e379476a80171d6e115c05885bf04fa07a44ce874f04621ecc7528d370326107476f4009806e379465f84671d0620ec7788ed504fa005c75b867d00123b1a01bc0171d6e32fc2338e830b7e01dc66e83af006a38ec024803710760aac08884cf22b63b1c203843b02d63b7c727806f00f900de70f8ed50096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2c439853f04510cd618f80610a620ab42bb84d308ee26ac183875f075a4b74360887d1866234c29f830a863f0c1c104899112da11dc96e89888557018429882ad060e082418f853d0a820aac466431f863e0574458823707ae0f441ea87ed0fc2126409a832906161b041838341126d0ca6104898c863f0824121898c861b0f5c1ea853d0f9508de0308949046e260c4d587190a5e436a185c3d707a60c3217cc719135508de183823719de260a11bc237116108e6104853d0a82229c0a188cc846f488418386eb130608dc29784eb223606841eb83d50dfe1c6c296838b04710aae6178878848714f4144420989ca0822114cc2f118d087e291845f0ff21262104c3072506090c92f897700c2081c1e8822905560c7c185820905f2087a18fcee11d72157c81483f71dd2013c2178da68557090c92f8977040e2274104831e8487497c4bb8207055615dc858871b0e320c2c23b8c2f113a06844ab8967118a0e2c2a08242863f4a5c4ae42ab92ee081c155929710f908de11b88d6862f1c642bb430b8aee1c6c4d1430780c2252217cc061055a081c1e883d707aa2274450885f113611dc617888d0a8218bc3e642ad8342068c42f889b185e2232144c3d707a60a22030c06112ed05ee12380e38976321a030c061134605ec071924a82f705ec29780e3207105ee91089ab02f6260c17c82ac860b135c4c642f98a62081c4b184d7245e2632156c0e30aee1bfc46b88b10342148c1cf80e307ae0f542a087cb048e0be43b2815d067244ec4a1417b9356038c0bd88cb055a4a0c45242ad8a82068c103895707a20f5c1e983d50a560df43e5879710ee1d943e388450ee61acc62c80c101d2045c3828081247a10ca0bdc52313560f441eb83d511ae068c2a087cb0eca1f74422849709321aa4095817b0a621c146938f13126d05ee071820707a222c497f8cab126e3ab40bd891681c70ab44d5830711620c1418580e30a560c2c27284d311ae06841eb83d3131a14fc0e887e709821b04637430d83a24722185c0610e2a268a183c043060b01844d142ad855a0bfe91088d685a7462c24c42ad8e0a15040d184d3040e0f441eb83d307aa13ac17f82d30f961f741568499025606e48e38ea885ff13ac17f852b0a46229217fc4eb0a82068c26983d707aa1f2c3b287a50fba0f441eb88b11306250c655870725fe125c0958917067224dc354839324a50be60d183d707aa14a494f89e885a7148c4c142ad89d6260a030c061051d0a7e1e883d707aa148c26b845d0ff2125a147c3d107aa0a3a030c061040e11dc155923f059a2402030c20700c222c4295862f053d0aae23b886e854f04ec054406191ae1524153820707a20f54317870f0a520dfc7da884d0fa61174232847701822274437853100c10a9e10382a708ee258a153c2a704121c244d542a7854e0f4c75d42a7840e11dc462884310dd08261e883d504110a7e16681a30e1e0f5c1ea907d0a820b1c14f82a710e625ec4919261120d0a9e1e883d508ee124214fc92110de259c930890085371c7c2bb4207840e235c9ae8884851f0dfc294862f0e1e47f47da428d85ba0d146a9428983a21f9c261425da4ea18e4128c84d0fa61192127c7df0931092638d9320848f068c1eb83d509f21ddc0e14245902a03a40e28d4b0eea1b0442c92eb047b43a487542378a8226aa117d2f703860e744a6420789de081c11785770e362522117c2070a8a08bc11b823d09de068c1eb83d50ae21ae428c85310f961e5c122884510ae091c12483850716226445488b7250e356444a424984863ed44bf42479282088c44d423d89de15dc0d186eb0a8e1c642b886b9127614c4121838b043d08de27785770a6a14fc2b884fd09fe08dc27785350ae213f429f8541047a264211bc719046e24f2122c96911420e2c121420789de081c2bb424387ae0f5429282398f96211411c4235814e065a103c207046a13bc11fd03909fa15144c6823d82f2132211dc0c10fed08de87586f3216508d627790390a6214642a286b90dfe0dfc0d183d707aa14fc3e58765108a489c11a82370e2a08e64d18fb512ed08de4c388b709264b4a11ac3d5034613bc81c851907ae14fc3cb877310ae0e749844233814e0452117c4ef24bd08ae053819a845314b429488a0844718bc61f421f91361c6445b42098c5e1242103c4ef07a63af20f8c1f10c1e09820f4d1ef0e2207a48f742038d6200c20f4c7031765077e135835b05c60a4c7ef8053003907761d7820f056a25cc1b5833916a5076e35a8a2683a73ecc42989a083a30f541eb8796839b0e2c1b640639782136c5ed405780ae018a0dec13b010506d65ee8b96835312ec25b8e58831703a49b841819cb2397c25b8e5a800300040d4417f8002199a04bc001012d05160008788828700043be41418002140a080c0010b41020e0008082801b000400640e780020bfa070c0010bd1037600085c8817700040a040a9800205fa044c0010535021e00082a6810b00042c0407d800202a2037c0010a2501b6000850e80d70004080406780021402032c001095500fe00084a6807700041ee403980020dca018c00106d10076018800180721bfc00e81dd0002076c01d843d0072168c2ca803f128e037431386950c8100fe1ac83610616251a01dc03b00721bfc00e8946807700e4000821d0b3a) (ReplayFast.packedGroup 6 0x1b7c810433583da3e9a194c12900390c7e3828be680131c3c5f24007800e002218ec0070cb10c360038732802b001c00a4011800e0042185c0070fdd0c1e00387f0860b001c2c54301800e1cc2086c3a9071e09ac18e8fe280af015c08642ff8a4a1ab437442f9a38e1cac0dc42e1870a4b1a15bc2b7041e2b5a169c3091799077e03281de855f0e9c3fa41cd839a0ab633a88c8855701a4075825d8ece3edc12e428f8e323ffa12ec007071614b496981b11f6a047c01e8724802f07f48fd8016849f0b741a18b52848f09ac1d782af1bae0b8443f821900c9090e2968765108a340461f423f8e3619da0bdcca3195d001e0bd825d000d08263b287fb108a303c91e856483a30ecc36c8012800f001c46b4081814a045a003c0070716001c04085210a760f541eb81a104121e844278c3f000e0204290853b07aa0f5c0d084f90ede06c410481d10ffa159422c8976845f02940cd417b82f626aa115c4ed0455087e2698e5482f7020429c8209000e14841eb83d525861ff42b281a10f42213c0bd876f0716303c91e897684130824040870d1345082610480810e064b744d5420981021c444a4417b800e020429081a107ae0f5429c84f8826f121c9a4410b87661b4c37e4061873a325a014c6d90ab5001e03080071335004e2a8824e800f22c400389771306402c67792a50182252428f8711047e18e448b4007841200a44bb851f07ae0f54246821f045e001c00989ab129224dc1dc83850d5a235c65d853b0f424b1c42789a31a362eec48b4013891a05242e891c307b22522003c209091a08bc26d89770a3e134c1e883d707aa1aa432582e9072a4a2412380c1000e004c64d817b0f95004e02a9088800f082426a84db091a00a428f83d10026001c1eb83d50f9e1f7422f849d08f2042c09b421f8a3e1c4410f812b029224dc1e883d70d5a349c114d0510939087e104802912ee090c388837f09aa136c246851f07a2004c00383d7043e211442587e104521274085813705d2192c147410b8b120f442c2857f0eae1d6441a88130d8e17f4002828f0d46042c4008eae8217173c1fe810b0d790a3e1e98ec48453147c1eb83d50926318c3e585591c65087e1e986e5092638c20bdc53b11ad00a628f82090a721c0c10f898d09aa05ec014851f0dd608bc8058cef254a03041148916845f263426a8982805325a44638873005206ea0bdc3d707aa068c90883a502f5087e38185390a3e0f5c1ea822f19de06ec80592a5215e0d641bb80c10d524afc37288450f96068c10f422f8412260c2a7822e851302d40cb91df00920072123c1cb02e605249448287032e02d404b8962845f14e428f84d3051e0a240a4822f069e06640ae8865074a091a117cfc909f613f446b87030a721bac28f83d707aa068c1d2879710ae1dcc37786c109960574117428f89a60a7c144c28f0e0614e428f83d707aa1f2c144429f82920a1c944808302ee023c0cb428f8346235a144c8451a4e24da11ec6ef0de21b04326823c84130824040851f0e0614e41eb83d307aa3284365420993560204144853b0a3e068c10483d707aa1b2c38689a325ba2522144c8d704bb210c4424251875a1c5c7fe424f8df21bf43308722848711e414742098a76147c104423f87a20f5412891c4847305ac0ba8082846f125c8288d1a84530f441ea863908ca1f4c42692750b3e1c444a6421f87a20f5446088bd118e1c4412e42098e2208220e4c3b500d60722104c3d707aa068c36542078a3e1c442b141438e160efa040c99b00c30c1c1048081028601844c8927f114d01861148143010201841838237040e22dc29891eb140a0304095897b07a20f5c1ea821e840f0c1c93f830700c2050c11b8207113a4b7445088a90c5e0a7c3569299113108a60a18081047208dc10384d3047e135c4b385731139050e11b8209040e050c4ac8305028602041048991048608dc29383d107ae093c1144243860e08dc1048135253224ca114c14304120c1c0408991040e256411b8527047201841e883d707a60f543e4843125ba25b44c4862f0bf6117447687d1069a1f8449981350931050e18382ff028614fc12183a702ba08dc29381a104720d2482c835b04520cc2121c2370a4e06841444143846e081c26b896281030ca411b81430a4e0684186876504720c1c103808125fe49ec498408182860ca411b852703420c343ee87c700c20c1c1e883d707a6135c2198243093202040ae812b026a06541a78936828708e40a182ab1141050e15683290a7a0c1c11b820707a20f5c16981a305f21f3c3e887e50fc20c042988143140a231409584d709310c061838237040e0f5c1e9889d111a135c4a78f8085f308e4030830707a20f5422e845f0c7203048f5889326462232169c2ad065208e4030830707a20f5418687cf08ba117c3158639018247ac449838f226a4c82156c525046d08e6104898d047222c4156853d060e1c6c37f82370342149c18681d1108a215c4d183011fa624b44748916855b0be41834239860e1c640d685310286281409589ab06520c1c11c82370a4a081c1e883d707aa258c46b84d703460b4a030c2370a4a0184183871b040e258c4d1847712ed0186103896300c242b2155d35b060d01862bb84d305560182114c6c10615018618f80610a620ab42bb84d3060e0cd44bd875f0d82)) (q (ReplayFast.packedGroup 6 0x16161668bd48b073edc18740938126046a2c0c131025a001a2bfc3af20e515ee07980f7003915ce1648aec803f009c00f4571a4ea2cb22b7c2cd151d158652282cd14b1148e08c811b089a148a2afc0ff25690f6e13583da8abb2a040f28a8e844b0364112420987161474104455b81fe2e722acc5e10189153623c84f48a6b046408d852380920392231c51d0faa1e8c231451b8716140a289c4751cf10bc61c486391956032c3b2876b258a1d843c882f08a2305748cb43db872203641ed923b256d143e18489ba8a1742648ae404190a63ecc2a5907125ee321c28680408a0f26e465589e28a071c049ac4143873e050a153c147054d0116022911481931c3c064410f8c7e043a280c4d50cb513ee06d906089f314c428b44e1802228621afc26b18490c461d78310841b16ec10642259fc609ac1d4835f071e089226ec37d12a9135e1ce8868899b0e2c942402b8e0600aa0a0c3930281132e5db847b17a9130e1cd839d152913061cd839d153912ae1cd839f073a2a7a253c49113e1129628f837f0059128e290837d0059087e29d88570ee61ff4643928b25ee31642b186c10c9a0574074821e860303a440e40c98c5e4712062cfc70d3e303c61f80c9018a18b431a830087cb074c5d943e387ca0f8c18044a1823e001a24fc2bf151d12761638ac6802b1d6c00a4491857e2792247c33906e512264218aae817f3eec1b280bf0c31007e135801e8023459c00844818ffa0dce7db837288ff0e2c9634373a4720dca05ec51d01790dd63278c4285cb11ec37642278482089c797429187d205ca0efc2f71c7d007e10b81df003e0dd20efc2e50432077a112c22505210d064ec834088e7170498343fd888610fc2e29046812b07b404a417d887e110c02a861107f900de0be803688cf16342cb44658ee63ecc3b38fb70ff63e3a202cc891dba125475643b9a3ee0a520e5c1ed22023f620b9c4e714f1004600886ff0aae40dc0f44103885e108c6da40db8e22036a070c6690ded036e3868bb0802300444ff4079871601e205ec4790dd901e642b918910b1004606d801100f2331466140798aae1c8406d855700ba1c8a008c011017a139c0848ed68023036c008815111fd004623386c1017a3b84232801101b639dc03c840502060ce40b981cb01c2066203cc3b900f1119e05e8ee108ca42ac2668173020502f605e846593e211861638a1c817b02f406d443187263fba202c9bb14421db460f43038aae317a0a2d3010ff9036e0a280db09c2121c0bc8a78828b27fc00881450a9e21ac4e2853b0ac61ff4402873d13760ed44fb4145828a134c008854f01b6147c6408461138a04242024145a43e0c0a087c60f0d2d040e2a584d3138a288408188070861036e32580db0606155c90f872080f31984875844d0a1a152c7cf846d2166364c36886d5028a01e4032860d227a043a230cc810a3e271c50989bd13f2282c23a845f8aca0c963fe88050e7a0ed2181c30320960c92203c04f22490c96243845f09c23b2420390b314f20c941958ea7177e3a5a181d04b0605117e5038ed6884f117c213840d1909109e75f84271b31117e7548eaf0836365a22cd1b5052910ce1a88e568533110c21f85c507f9008e36e826b0045040e2698102837f0e5c00e83d9028e06fa144c53b0ee105561fa8aba8177184c0558442802300442ab81d080ff2dfc3568ba880f703a440a401180fe0a6400840738512353a008c07f00e6147c25a8e770396320403d85630ff61ff47d98fb7138a288497b806910a64a2c00889fe80ff01cc1cb80bb0a6605542708d4f029642bc2e781bf01a60fa403f909f0d4a474494983d880ff05541cb8533029606fc06983e909c20a1c219809723a201fc191819a817701cc27381cb138a288422f80bb144230c422c40bb9442057405d92f688bf01cc0e584e708b21b048e89113086511664e290b502ba10c2219c39702920a1c219445789fa46121f6c9f71a4e2852181c64b01b73bd4054ca150d5a27da039c0730152036c14ccd4f02aa0a2692490ae81b7155c3908e771dc102a6074851f09a602a403dcc810ac61fec7d989c5229a3164500407381d20e5c273807300f6353c299814b02aa42bc0df909f01a60fa4266407b8a9e32044e2807b0d8213340ae81c1017728543b98fb707d901ee6a58a2080e7139c20385570e4212d494480d301b601cc14383e9051101ce05d8ec900e601ec6d38e970bd641d440687c51d4e1d2418182991d0910f626d84f2817f13fc05f43e982ee0fa2219c1bf07b3034c1ec4431899a1b046a580e9246d10162b281370ff500464298c871f6615a44ad91c50d3e16d400844039746349c5be44018a36147455943f78d5a2aca1fac6ad15450fb669389f687d711d481a40298a9a00a21f4c16d00390f9e7858a10820742940bb8d9281530f4495f8363039605cc08180a9054e4a4a1eec51d09b60f842b087ff08c10f6606d801c8633059418c801487af422c85643b586fe4c046ae41c98cca4cca035d3010e0d00be1da826b072e0f4401781c900d602242838fba805f05a409d802e87ab0e0c0d843d389d618921e8c39726990f3e7f28d26878f034c27e80a9011204a21e0cb950d5a2f6a183c72f060d0c06180830687630edc67443999fe649d21b9c76718510da631786311681077633281dc869b) (ReplayFast.packedGroup 6 0x147c508829f2512134c041802d011e05dc19c819487bb036c2ab83dd243e07a21eec3dd09c60dcc29d80db189a2e9c90f8a61041204dc5d943e5871614ec86a906d0ac63fd409743dd8d6e0dcc29d80db07ba2e9c530830904122cdc02e83e487bb14ec5d38609175227fc59b829f251218e427380c107ba2e82304cc6509c10dce7e186091f861adc06d83690a3e0e6c36e86d109c61bb424f84e11466078436c921f15622b2c23a873483c30e4c1bf87fd100a07841b946ed9f862ada368c6dd0736127c3688abb09b62ac4374c43305862a02368ca33040e0174822420789460ce4103405d80ba038633090ab01c21a6436880648dbb0a1c36e86e19f924a2404180f9226d1b76008849e88cb0e2c23246cd97c2136c5e346c78a3e0e843c382bf16b51ae61bf853b0ee63ecc3b38fb70ff60afc4ad8a4f10622d3234fc0b5003918263888aae8beb3efc2b4412182421d82240c845109e3ecc39d81c30c124b4a0e5c631071217d206dc0db039511fe9bd91a88397072c5f286b703960b1c5d642418a420e8429d906d21aa158c03480eb0ffa3edc36641cb8d6e1b1c29d8fc30d72090423f82c70dba134c539852103961b845ea82bf08ea2d6434f856507260d4424046e18a761b645da820905863ecc57e85690dbf02940ae92cc8397134c29d8bdf09b613345e282bf15c2029c5ac83390d3e05f40e546dd8a7629cc290914d0ac603a43fe8767108e1aca23fcbb10a7611fc53046d9890e152c053843f07e60a4436ac44d0d9f03d4235447f88fe2e9a366cfd304b91b1e7e186c70d6d0da67e18aae84833194363855704821c8c5d686471dde0da415f8b4e848314ec120828702924a2414f851f01aa033c04184d307d2023c2b18195100a0ce439e89e88483155c391828702924a2414f80d5019e020c27383e9011e06546d3835115e618741208ee88d8f127455746bd8d7a0b1c15f8a8c8d7b2ab41608a868d73286400889ee8d6f08ac5ae46b580d2030a2a6c70d0a99144663b80a7025614440ce467d8cfa1a1c44f43e387c6125a103c3930902081a333c2dd072a052494482390ccd0cf61ce837f0a76068c28f84d50a02129483687fb0ffa0b240af8fb7067a256c2d7879b0d5609ec40541338a420e7429d87fb0ffa3ecc3b38569038a3e8409986b287bb11d41ee46a78a3e0c3c23d9224845746fc3538fc3153a2d7c35c8b230d6a2dac35b8a5506fe24a429d851f04562d945b4820908ea3ecc9b88565100a1dbc0978568845705444f8837f073a14ec0538b691296082419c8fb3184608aa35ac6b714aa0e4c35a839d0a76135426d84cd16e22d944f4833906e61dcc0e2817901d2180a35cc6b714aa0c245b446b78d6e31345b546b78d6a134c26a8b71053e27c235ac39d0a76147c2b184a50ffa1d9c7db895b0b5e1aa435a8a55063a340459146b586720e540a49252863b0e4c1ce853b0a3e158c251848f0ff904be034831d035d030e1c38e01018606bc01e812e8d6319d401546af94860b3452946a78e222d7a352c47b25191a8e5d684d917411a8626a8a6c8d3b1d9c7db869c8d3f0b1c1618b188b370afc2cd46698cd21aca291c64d0a4611ba34ecd010b5d15c62b88b908cff2d3426d8b3c8cf7012485042ef8a5a0e04065867b24ea211442787610e760bba0b7d2a5029605ba33dc6390196429c93a4679872247ca194c099031a0ca233bc6ff0766465427d46178e3a4ce208ac617022916662cc81038cee040c2de4677883a10a42158db88ce7372c60984171b7d082e105832c8cd706640ca85d5814e13c210ac089158500c601885d5042919a606092a88ccf065405292ec8ccb215c3b989a08cbf1994100465b9b56039401d91e08cb303cc960464985c604fc9204643a5c21c1a320c17116e918ee16482bf15c918b685490f502250c6605384ed033d09e613c87608267047c0998006825f04bc18c462990c206c207ec3bb01ef03dc5cb40898112026407e4627814e45e230cc11304da185e07c801c82df08e40ca416981fe1c4a044cc3310060d940b4816f011200e492a40fd900603f40b4816f0072044a137c26f0c51159e1a88566813f083c877835f0696027a0a6c08f003903de9a58b14813f03dc079809f003904f609e814d003918260ae92768c0b0d2c98d426d84da4952301c4e7246d075e0eb81d90ec1180607e91368bfb00e48b1811c8beb193c44f45e98e364c8a2f2c3472179134613282f0895b14bc25642478726091a19ac4d10fb20cd22efc26b075e4a8a24dc6ad0935177680a845b1d55176e1c586e089a347e40e5862b067211c20e5c1ed1fb2072c40784d08bb3074c3b245d382b221122e7d01b20521a722e6ccab0eca0e7c0ac88388b93477493445bf8a561aca2decf591f0a10946e545bb8cfa3b5a18ec11f063916e619c89e8804706941cb80228b6f0e7c42d928b076a1dcc55345b38a5203222d8c51f005916be28f91c48b531f5410345a78a721d943b3876f10a61ff4428928b260a15922d1c2bf168d168613885348b3f127454e459d95360b34541459b858e29322cbc2bf149d165610782ba8b171b741db8fcf04d60e4c15c924501e6000401c8bfd0bb516261d98ce88b0f40144e2457f84e215fa284c36b06ba0c4a162c2bf16a1069e354895a812703e4049410d90520b1428481a70219))) (q (q (ReplayFast.packedGroup 6 0x9045ac4271835a0ba4013805d096a16bc31e87fd0ece08ac1d0852120da0574097855713fa08f61a7866a825f3f0c4e2852105d2009c02e84b504560e8416e834513ca2b3c62a906d0ffa05743b38a0d057e04ac4ff838d068101e67e18a8e804f009c03c81cf189a28cc0978027039e0f72097c5a7004f01e40138c4d062204bc11e81590592290211ec079189a293c097c12f06220df4290839d004e0ba403c81a3091a0ec4121827103ae08f426983e487630df4290839d03461234174824303ae3ecc1f2856909a61b7a1cac76706a32184359412f862201e4013834502b204ba196cfb304850766422884f1f661cec0ec424f859a0b2451f412f8a3e0dfc1ce853b05d20544246812f0ac6134c89086a90dca08f41278844825f147c1bf839d0a761fec3fe8fb30ece15a40e28913025d0c4603c8c4d250e0a7e59b828d94c20c245d342718a3e0e7429d8243049f06ac37d423d82a21d9c3b787a710a227a44ad8339090507660e181ab9f66068c0e281d7025d05661a882dd041e43bc937930b003a03cc1388c24804f01e40a88433004e10cc0ac8fb313ca090c4dd41598a760d4416e83af041e43bc937832d261600740ae8271262a0702090c3e70ac9009e1ca83510242009c2be40ab89b2299203cc079048a073c05589c482430d441ca82dd21de06ac9378971003902760cf819509a60272055c079015605649568fc88157147c0908acf015601e4127839d02b205240ec40ab849e0e7403c84330f6e0d4409081490aae08f4390906d1dc2057427880ab0329093e21987b702b2048450c853b2576158c3fd87e507620d44127831117550486090843282b31b2c03c8159047a09161a28666847b08f41278432847b134c03c81490d9a055c14f85670865056603c823d250e0a34122919b073a0dec29d8563005a05643fd428d8a76147c2b187fd1f6e0c3c5d84245859a2fb211ed287166e147c5ad839d20262d641bf86b0843732ac166876715921ff43c24121875e086a03cc1cf02422a3c0908a4f02422d34174829d0a3e0484122860902660e7429d807909a614ec5ad823d0b5d091612283bb089104ce1ce838b0a76068c2b1914d20da1ff43b388e7026604ba122c6090243073c1468a33051a048428f81cf048a133418485850ffa113a2c2c38704f51336943828d039e2aba122c3b1039e048414692870aae1c8c7ff90450a3e09142b1428d8242147c266928714c214ec2b187fb1f6645342b482c901d205741468a40899b048428f8387090314ec232c56308631ff413dc7671f6e340437341d9868a0b7483690d502ba03a48c382b906ba2762090c1cf024228cc0e783dd0243048429d86a1250e076453082c9086107661c48a73258e29a2090c27b0b0a14ec2ab830902424a1c3908a1517460e741218fb310a6071407481d90d9a0d1498641d9814e045c06087b90c561a649758be082430c2413d83870a76068c26982e909aa136c23284cd250e07645d3839d048615a41df81c500d20b2419c812122e612020ecca21117e076213dc3b10b0907662698e7708660d44055819c818714ec232838703460e741218569038a01a409080e9109e0ae439d82630ec207640614121870e3f1c61f86ab04f604822c2c6cb0dba4a1c2c286d125751616184928701fe1614269881517651b76219824f14411b461668bdf09aa2f92365d28708911ae651983dd86122ada10dc20f04350c4616e831107ba31c233fd2f7000e31622d7c5af16a118f662a85011495182e1848a108c134a1c59b45af89aa2d32219c433250e27fa2d3c1cf151d15fe16489d4886710cc4ea450f85ba4bb2262c9c906122742247c50f1421120e3549120889f319c55c44498aae0ec462f41ab835615fa106c4d909aa2ef2022c11f041a1ed4022443385922792185c0051c9212fc75d41538346158c3fd8fb30ffa0e94809815318b24bdc47386210bc21b0c25e830b0d9602cc22444318862093c520443194ea00a453743dd82ba13120f6c51f071607b21b9c4151ef9089e1138dae866b399c25f8f6e858b0e1c29081ae851b0d0c98d42458ffa3edc563830f151d01768df805c8407176c3b941ed8b4e06ba0a6c099029905fe0bf819c80bb017450c80db0d6e3f0c0f68203157e1c4429d8245058a0a34537820903a62f9a146c39b19d20d94537833505862c3a122cc650589080e02e8bac83db01745e6417383a6082203dc2bf144501761ee871106e60f7435b83a10a76036c2ab807b0a3a07b4101805d0e4205cc10481e10586074c2b28b1b08ea10cc5e341738a3a0e8429d81a314ea0a8c2d7821f0c561a643268fb11012057423a844f14ca1e5c2418172840714ec248828d0406134c12282bf16b6293c09b8208848b0e8429d86b9038a15a4074815d0c060afc33f4203858614ec28e8563057e1ff43b383a121aa03a43c38a5115be16fc052886083db182414386e1092101ee1b983dd0d6e0e8406d86d106fe01ec271848f09c207b490f824483db05443d283bf05860ce458481ed0862029460481f1242e18f43058202891f168c35b4245826e2f6203dc53b0d6e0e84146807b091e134c1228bd8891f0e4c28f837f074214ec2b18787005a1ff42478a6a80f7147c1d0853b0dba134c35c8bd900f6071236ec3a10f0e0afc5a446d182920e8429d828706fe) (ReplayFast.packedGroup 6 0x14841c382c51c02031c08f81319f66068c1d281d70cfd045e0038a6081933a2c65740159f862abc003c01516b2001c00a82bf16f100560988007802a001c064811716b104e61848bb4822f2f5465582c90eca2c647d98c230c0903265398007802a001c06180c9059a04e408b931f16a1045e09c82cd09a6054c05386d9022e2d020a9c4d316b6054c23d84791671054e290839d0a76159440482cf0ff6193409b82b682730b3426c8b3d014e2d1c08bc5210a7632bc1ca87fc819314ec16680c91491044e24f8a94802b3f0c0898ac6800f001c08b8131002a148428e8a66802b14ec00a85630ffa1d9c09c8b5882630b341638b22822f3f0c0ed40078186147c08b839d0a76158c83687fd100a05743b3873d000e00545708131067604e43028ada827332ac5ea4131804e054c5954015849e100a003c1170a76158c3fe8767073a41b48a6829d091a0b3400a824f1f421acc098812d1226001a08bcfc305f6044c5468ab5043632ac3b387fd18aa191455e41139f8615ba058c2bf1539005603480270ac223e47d086b3007a047c09c80b10029030e061811314ba2cc41848ba28227030c013811702ca1dbc428932d022505961ee83e682673ecc42980e381c64bda08bca61018704cc188811702ca030c1348266801f14841ce853b25fe04d43b287670bb21d4c7d987fd067615a40e2850105a201a4007879284d34cb45a64267804e2cb2061c165018608be996822e81df15a40e280ef0ddd08be1848bc881df12ec07741af86fa14841ce853b0346128c2b187fb0ffa1d9c0d781b105d609e2061c165004e030c1848b8c8187009c13384db09aa030c13482bf0a4214ec2b286710d6e17341be8521170208bc05387650c51030e06182bf0d6d030e01380c3173508be7d9822e84d30df4290839d0a76068c3fd87fd1f66075c3b385690d6a0712061c5210185099e1be8521090105965278a6d057e0d047d987fb0592140452a826702f20592133d23702cb157c51d40ef90a601a40d186f10dde1784077876102ca0b643b140ef84ce09a407743418ad20574164834e845f0e7429d8569068207120b2c1a30ec20b5c0b24117862204cc28f8433045e045c1f88b4b25fe1d943b38fb30ffa15a4280815d246e2d3a1f8c37d0a76113c59f890b195e11e43fd87fd26e20b1c7d9876707e215a2227c53b25fe1d943b38fb30ffa0b1c1678569195e2c7c569815d0c09045e0998311059a2f7c28f8433045e14ec97f87650ece3ecc3fe82bf0ad2158c280815d09b6045c5b1860316dd045e1ce84330a3e08bc15f82c925fe1d9c3d3853b0ffa15943b28fb30ad205742b184db0a0207141a0837d1aba0ce42e68bed0cda0edc32c8b19014a045c685819a845f0df429d8027089e2c9c595822f195d113e0138449859a2e62219c53b0862292452680c9995e1fec7d982cf019215a2218c2cd14e5100e013856087e306bc2c081b0868301a423e87d7001f1d443ae800e845f1fec3fe88051f661d9c39e8569035e35740ae812b067208bc1a08b2b059e2b321a0c2cd0ae503260ae80c886233f0c17d83110681076e35e859c82673f0c01384d30a3e04cc0ed8aaf0a76158c3fe876707ba2cc41f3d2ff16490f7665582c5174604d45be41db94c204ce28f84d303b614ec1ce856320da1ff4402815d0e7a04cc1bc802d06760ed41a7c34f0763165c52a434f8c0a2902099c4d30a3e14ec2b187fd1f6e1d9c013834f06fa06c406083b102661adc1618081159904ce14e813287630df4232434f804e295c93a8a4483b73f0c1a081db06234cb454483091565076e7e184d3004e28bc51681db09e6140423a831083b71ff47db81da8683009c5428aa10612289a188ca3109ce28aa17dcfc31465093e1ce853b06f241b4016815d067603260648605049e28da0a1c381073e2e0c0a141cf839e27c2177ca13143e05ec4f3427189b22822132c02714b508f67348f8d09723de20e9c27f1e8106ae26c86a682c709940d082ee82a70b346558b8e825f49d45a64113880649d45924105984e1402079c4d505f503262cd86ae8147067408980f307d102763fe8767057e041203ec02b0c6e054a013c12f189a009c7e186b900f2009e03e851f004d01f6626812e804f0ba4013809d045601f415f828c80fb0ba4013805d03561364269809d04560e840978151091a14dc5278b3702c62cf41c586a903b212bc5a383f1041203245ac81d3014601f45ad41ab8a3e04bc62682e9004e017429b85630ffa1d9c11583a120da1fec04e812f091a08f415f81ab14c108f61d082e9149e06ae1c581aa813b0ba4013822b074204bc0a8838d069e147c11e809d014a143a11ec12f05d233bc013805d0a3e0e3411583a1091a14dc8c086a9091e058e527838b03b23f1a097cfc3025e058c51982451f8627140b1c163237e0ba4013812f00ba09145368a4f067a29820b1c2e9004e08ac8df849113fd04be17480271f8608ac1388a8f057e2abc174802700ba12d47e18271254231543fe87670a422a3c506812b025e155c1c6834f047a0b741d38c5702c627649bd9165065d09c609782e9004e017429b84b504560e84138831109a6136426a8bbd057e4aec1a78510862309c41c382e9004e148402e843118a909c617480270456017425a8271062216242d786c7166d0c4625a85af1226)) (q (ReplayFast.packedGroup 6 0x1ce07f920c801701cc28e8153000e3f0c0138025001501e629d851d01962442039c007004a3f0c013851f001614ec039838108ca29a2039c027172100b62b1932d0ffa160c5ef40298a762e6439b830e80172a8c55d8abf146604d4079400780162cdc00589ff0016001c01680730296442c06a802901861a8a039c02d09a6002c013855726de01e4053864b00fe3bd431c87231dd61a54221402d800e01f40a5910b01aa00b4014c02900e501f6003800b1f86009c28f80790c9601fc76e802d09ce054c03e8aa4805b002c03c851f1f8600b4098407da4ea21343e9884f0faa18e403e847509ea118c29d80c1254a2aa2061c0a70296442c2768239032d01e60058ba680c7081487a91ed020500b629b853b1555002e016800b13c900b6016800b000e2d1c133807900c6009c2ab864b169a1ab477a80b183a21c8203cc51d06fe14ec05887a90faa15942b1847509a616bc03c8b3c8163099c1bf8d5d16a20ce419d810515ba2d34045c0a502dd01e6053814b0632065c19c80c8805b002c03c40298296353c097910b07e6033c1f4400b805a00a428e800b01160b3450e81d506f6357416484a7067227540bc903f01de04240c5408b80f6002e0148007001614ec1ce9275016221147d981c501d2046c08c808f0379002e0038029005a12d47e1802724ea0afc42787d5059205e4097864b150202940058a9701fe1812005c3f5018639346d1808b0e8a002a097c14b09c6121c0dd910b0332065c1ad80cf011e0ca2061c475087901f623a851d07c20fac27b845c80532844016800700c6009c01685570c962e445e486ad1dea1c8c39082bf00522da2031c14b09c6353c8858055019e01cc1f48234805b001c7e1802d029601f40318abf0a7602c2031c07d005a001c0318537029602c61ce927502f6213c26985a880c73f0c4e28fc300c602c203ecbcd005a001c7e1853700fa130c508809d02960dec88582390106023c0b781970672134c2d8407d9422018e003802d01860edc0dd835d25460c0c061402d825e147c0168a19057e01f45b8816900c501f629d837b035e0b240528b0e805b147c097807d005a05940ed84d5057e2daa0edc53b06f606bc16482bf014a2b9a016cacf073a14ec1bd914d20da00b407482c902ba0ce4077416582a6135426c81691779054e29d81318732158a03ec07d179104be7e18abf004e3f0c95084010a6e04c2061cfc3158204bc03d80c3142214741668565057e042450e89f1207e15fa097cfc306f6001c097814b03760d641ae8153073a076c5e681650c7205ec269802a83b73f0c00381bb06b20d740a98ac10a3e0e740a581db24ea05ec42784d3098d076e0a5910b06f62f6400a8bb70472029c276819682a7054c2ab87210c8e3bbc31c8ab682f749d431c88451afe3ecc19c85f482af18c45eb412f804e155c09787210c960f0477a412f804e3f0c0bd8ac106f6155c28f872103b6055c26a81331792211409741db8aae06bc2ea8ee0835f0e742ab914d20da00b4074815d06721c4c278819c82f72b0420092a1026304c42b14165857e2dcc16480ff26be2c420a9c2bf25462a72098c7fd1f6e49d44ad83f71541045e31186570e5e20aa089c51f0cf903be4ea931b094d030e1bd87fb100a1cf415f8d5d0672288498689f080fb041419e400780fa27fc03e800701d203fc061853b051a350c58e877322f5030e03e836881030e941d08b6080fb01f404089e480fb030c03e853b000e03a41ce832d0389030e7e1808113823f0c03e80810612270a040c07d000e030c29d80e9073a07143b98fb30f4a02041da8266818701e47e1800701fe02c204ec16b0c910206290869c80fb26ec00380ff0761001e00389ff000e27940778007013a14ec040852100fa15940618113061207ea089c2c90576083c26240c386fa14841648113018632ac4ee81dd13a1044e164851503ee40fc4eb40ef813a14ec040800701de27844f1807d195d03be04e8081000e03bc4f782cd0b2a274a077c53b0a420bbc16680c30a0e283a061c53b0eca1d9c7d988530ffa087c2b48c1f0ac612ec50c409d9f86001c4e24081800e26ea03ec5210ffa1d9c56a86b280f73f0c4e24007800e0a7a00ac4d900f9001e00380c3022e005403d853b01021484098809d057e19842a8831b227e11bc2268267064a15942b1847509a62cf432d8232813b0c245914081822e0ec203dc1171f8601ec040849f06122a0a040cfc3022e044a03dc07b1449005608b8007002a029c04081310a3a0ec404e82bf16b617641a8409d81de2c8a040cfc3093e2a7200ac117013a04c40a98015057e2d6c15f851d0bb21acc0608081028611d41618ad0802b2c8c5bd851d19561d943b38fb310a61ff410f85690f0a00545b840ef8d6e0df429d8fc3095619c465581af0eca3ecc42980ef16f5054e52a82bf0a3a2944523847502874dc415488c88263168c5b4409d822e3f0c28f8143013a127c35b8a9f15062a4c29c84750261027628f8a2b1446289451a8475013a1cd20a1cfc3022504c62b287fd100a1cf43b386b31f42068465581431571045e5ce80068193057426b4015895212ec60f8bc6800f001c5d880150a76001c0648116818f14ec290856306ea031a064c13101922cba098c53b02f62e9a08fc03d025a04c442240c78ff63ecc97b87fd0ece) (q (ReplayFast.packedGroup 6 0x1ae4218063800e155c035808102ce018c5e3806b00c602040b88ba1178a03cc558408180c62f1c031806b16ca2f1405e8bb680c701ac00385570102059c0318007010201ac5d98bed026f0b3c04f8b1a80c7001c040806b0aae059c29c8007010201ac0688521026e11ec2b287fb26c214e4068817100c62aba09bc0d1000e05c429c8521158e04dc0648564826f4d843fd4081800e459c035808117662dec1638bec810301ac068852126ba02045af82e517610206040813f0282032623a84ca81032b1c55782c7153901ae00385df00d62f1c035808101a214e45588b6502e62eda040c089000d01ae00385df000e459c003808901a2148403580c915962ecc5ec8b9b0a76020409c40c98d6e14e4064813f029d032635b83a30a722abc09b8207154501ae003808901a201ac5658bb316f62f6423a810680d7155c390853900d603245af814f82e62e9a064c5210192193434c862b028211d45b482a32389050629c852108bd01ae29c8521156e11d42b287fd100a1cf4035413f8d6e14840a1807908ea136402e8b9080d701ac557413988ea07842b2413789b2017455140d1800e044c068412f81d211b2081c03b06720c62068ca690206001c053811d01ae0344077811f01121c4c074851d146629bc09b914d013a1a82081ca6514d211d428e80070112040c9af80e914664dc409b4103800e040c2ef812f026f459c530413187462462097ca5505862902096c3450281040e00391670205047e24582908207040c003811381b20e5c0db813b07a20dbc30c410382062982083c51f073a14ec0d1837926e2159415087fd100a0d5c7db873d244e0bb46ae410394e60bec534853b195e1ff47db85b281e70dfc28f853b02260ab41b640ef8fee024c01c40d58e02072a005c5f7001503263828690818f08941ed4081873a0202061cc65048902ae1c8907a802b09dc00a405d85d20172051c2e9045501f6068826c80f30e6c3c3406986fa252a031c5210399002e1b58326800f00544f280070016018c05384ed00f1018e003806325ba00540038fc3001633bc547851f168e2cf429d84750aca1fec3fe8fb310a61d9c7db8267149e244c5ad92d3074a202462c92f7190e04b4034855880c700545ac8015000e3f0c0058cef151e14ec0318027195e1ff47db822305c22912031cb47002b005430580070016018c00ac00b002a13b40618006802b01f400a860a80fb0054003800b00c733bc4dd4017842239e200ac017002a01061848bb6802b035400b8521000e005429d800b061216143b987fd0ac612a41a483cd0e2e010403183a507422dea031c4d30a4214ec0e280e902320304700876517b204dc5e6404187524aac83d4017800e018c0528353001633bc00b84d3015606740bc8a6e802f001c00a800b19de018c900871714ea005c1c0804080c7001c0058cef14ca001c00a92dd002e001c0058cef004e01f42698063148207942898a6880fb001c00b800b19de0e0453a804180fa29a200bc007001633bc1324015800e035429d801706a6029400a8521023a046c06080e91c021d943b38fb30ffa07042b1815d020d0056003800b19de2994003800b19de29cc0038017002a0eb41a983c506ba029406a853b001633bc23d804104c217e4318830f01921a9c42684d305821ce40cf8a6f14aa1a340a7813f014619342674041804e001c06a853b075a0d4c1e2835b040a0104353807389a6040a020c3ad0b8e409c7f4832e802f005c077830917a9005e00b82cb15fd005e00b80d4802b001c2ab804101aa009c0778521070e00540638aeb15fa01cc58040c7802e0c2458340178a761a9200ac0d501de002c24680270aae005407981e50e3a3a1493e80171dde134c09c8633018e055a079c3870a4214ec5c38b8b061e0e940ec401581aa03bc1c385210a76002c01385570c3a1c7477485fb17322fb418481e5002a3a145f284e3002d03be003800b19de2904003800b19de0b2c53940d5800e002c6778fc30d71032629b81aa80831c74900400b80162d34003800b0192035401382670c961ab469388451dea041438b8b5100822d6a06ac00b16b2191c06a800b004e192c5a386ad08f218bc7c940d58016099a016c02d20f503267e18a8f0017002c50a8007004a009c00589f7265a26ea014c029050237aa014c9db1e31002e0038025000e002c26980c3000e002c01484d3004e03241a980a525524d7c065c17f033d03265de8b9309a6018c58681e51cf21074215883f1cea333c6c84029800e002c269802709b600a4061c0a700f31c4c08e8349014e05fc63b402980522e22039c631061e07b40e5811f0f7100b61ae807280534cb4532400b80f2001c96e8027000e01e432583ad1f86002c3fa86470cf200a4061853b01922f545ef8b190c7200b2064c6310a9a2c245e4802d83ca00b2061cac70aba2aec318802d8d5a3c82005c00700f2002c0168353075a0f141ad8d528053147c7e18027005100b60138fc30016001c061851f019214ec0168a730d4e0d240bc862714c9032656382cb1501030e28f802980522a8a03ec639005501e600380250a3e001c0058fc3069205e41d387c106b60ddc19886c100fa01e429d80c30ac64cb43fd91bb17c1030e35f8a750c0e1b9203ccfc300f201f60138aa314662aec9048ab680f3009c52d80791721) (ReplayFast.packedGroup 6 0x192c0da8f4a81db001c07b40eb800e2f0a069c3cf190d02fe0088531010248bc50c40818102028e94d8010810302044fb4087890a1494043408181021bfc8ff8010810b0214387870517d902165d887011765020600885312452004450a83ed090a1ab4292884b0fc2284429884f9207228242698bce80f3001c58a406b800e2d52034c007158501963878b9880c7001c5cb402f8e0a2f82015c853190e1b0c94586530ca23ecc242853f034604c415482d7038e058425d83e2804f0f8475a40238a4a1ab4228845304520bfa010c00716e900460038a1a801f001c5f5400b975e001e0408007004e002c9438557243604b2003c08513ee0214008802b001e00bc01080230102001c29b800b01022844104813324b22712017c023005614dc290808101e600bc0318020801f0204007801100560084040802318aa02044ff8063873e028a015c02b137500be0348ba6803f09ac1d7834d007e09ac1d7834d1fd6086400f8065052500ae042800b005600bc94389f6805f008c29b800b0102001c01781a5004227144ff8a1113ee0dfc9638247143900ae0058081000e00bc01189c5072e00841d7802b0a6603b404e80d3037e085c6eb402b8102041450a40238102001c00784e080173f0c0054011810201aa005c085138a27c4008800b004221ac040800709c212344dd888114220e2c1d0853b034602041048fb310a604cc97b8c590de21bbc62a802b07ca058407586530ca21b0c3fe863500c60c12008c9f1004602fc0058cef00160e5c07680d30296020428f802113fe050c04e807902120f642698133012e05d43d285b90335002e005808100221adc4f6932d136100460108081000e147c07784e08017004450c800b020e0094081410781021adc08289ec820700441398081159e01e44ff400b802228640058081142e001c0828501072e27e43fe81491f6e009442a81a7140103be1d080811c161d5486a40638ece0e0c87f88e706190086510800b8042162400540218102003c010402380222862005c00b01de0c0a005c0850016040c23086b68043002c4fb401181020044003400b817e0204077800f002200840318397004606942ab8c5f076e198c7f5800b106d018e0108081001e040c05f826b0022286429b8081142226ec10482e11f66287415c80e92002161a010c0bf020e00840818081001e02fc0088a190a6e147c04089bb13e20b1c1cd8a1d0146158c0318270820f020400780bf00222864082810720162852083c1030102003c05f80111432147c04089c5137627c4192810701e6018c0844103810203bc00789fe81e714dc040812081df02fc07783ad19de147c040800f0022286429b8acf0ac61ff47db8fa901020fb2077c0ef0102003c4dd40ef81de020400780bf00220e2c040800f143214dc9638a1081df020400792dd143902fe0408006810b0204007406d8be20cca010c08502760a9c036802107b102161e8808506c60e5c0db83c71f4501b62a9814702760a9c03680be81db14cc9a940d187060ba40f1914b23c60342043c3e1010d036e1f49295003903463b490fe81930d6c6f0408181021bfc99c40bd89a62172040c557010207a2049c4850935021e35682368103155c33b403b83320674047803a80630e947d98853038a0c04945400f806205a4007406985c22ec200ac6132621003e043800f0742034401880a70e2603a4040400f8062021c29d80d10a421adc0078b7916d232bc3fe876704760f52007c007001e459c5af400f800e19c435b803100fa034404380a7002a0e74034833906762b9c309806304be4cac5bd8213001e007404e8b6a810f001c8b3800701122a745578087093a001c01880890dd22aba043c00701122a745578087093a001c0318030810f001c05e8089153a001c0448aaf07362b2c29c8087000e00c4044807d01a2148407780930fee006c060811f192e040c95040a387061ff49948804810f034401880a70a42158c3fe876721ca0f52040c53b038a1dcc3b3910f0239018e330855100ce042c13786970c1a021a02ec845109e3ecc39d81c5111e0f52018c00700c6498401880d1010214ec02e8bc507164b1c5db405d810214ec068803100c614840038bbb16ca2e841d0837d01462e2402e831d09a6135410681d902a247147e3862b0d5225ac53b40a38062001c03180d117762e841be83a10a76041c2a88661176e21043b987a7058607146ae8aff01d20ce4052810f089603ca040c03100c6210c558403180c6001c930803080d7459c0034031800e459c0688007006201ac04082e901b6028c26c831d17622514120408180d614ec06880310a4200540408b5f176225141d0847b0512159407680eb0ff61ff47d9825d03850206068806b0062020409780c9020d04be29d852116f211ec22f40818d6e0b1c5cc406b80c6122401880631086167a018c0d1000e00c402e84a90ffa0d148d1403180c60344290803116be01ac55783a10cc22e9c23a812f051100c6031800701a2148404081390d6e15443308b9108ea4dc416180e915de112c08580a5069607c4018413980c6020490f813909b22dc40838475179904e629d80d10a420c942b140f3821600c2040c081017b3f0c551408180c6020426c84db19962afc3228aba8103018c0688ccb09824cb455d8645157e14dc25481450949))))) (q (q (q (ReplayFast.packedGroup 6 0x22201ec1a10c5e00f2065c1110195041603581e500c503ce563862f156d038e38d920e8103153c617800781022862000c0110002157c0034001802205c4034833905ba49bc071858b000207a4123800e81c700440ac807901c30b2403540df8e4203ca06ec06b00160afc01040d7859a01aa04ec529023d02560828109059a037a03ec11f00ba0c24035403d8716088c41087b9108a00f47d981d7038612840e24031a2ce02540898031013a035c03e811b023a03e401c813d02d6065204ec07d029a027405380a5011e01f48b3836f012a00c406e839301ae02642f7831325ca13c49bd861b096603aa04ac14100fa035c071803b22ce065404a811b023a03e401c813d024a04e432580e11aa61c82070cef501c207a204ac0d701c601f401d916709f61c8c07980d701c606748b3872309f6065403e813d012a04da071c07d02ee0fa40b680e281af459c08980d7068a00c207bd37b2171035e06b8177030e05b407b413789ce187409b8ee881af050c03e811d0236035c07c801d006e122c0c88a78828701f40a6818d006d050603e814d006e01f40a6809907d2122c0c78a788077138c01d40fd830e0ca2003c00701f904fe003863a8273001c0da4137800e0b52099c007158904c60038b42825f001c13a412d800e2c82090c0071531047e0038bd0822f001c5d2410f800e2a2a085c007166504260038ad8820f001c53f4105800e2bc2081c00714bd04060038b1681ff001c51e40e7800e2c1206fc007162503660038b66817b001c5b6409f800e2fa2042c00717a501be0038b7680cb001c5ab403380ca2dfa00fc01f00de0d7a00fd333003e072404f838f041e07bc14a902b0b8219b438f8085006501be877806e80673ba476b8ec908263a147748de71d2e00cc76b40b589d2470a059c63f2689007e00f80d9017d00fe38f920b0e39007e1af801f0516083c01a834b04ad00d605a81112649007e1af80b5266609ac1d780b3003e0a4c01a8053007e037c173857a803f18ac31f81f5003d02ce999835f041e09ac07f80b510e2498c8409325020207bc81585c104b5027e135933f1fbd024e2a486010aea210c38f40898ce211dc31986471eb5021e24c9231092d019e2a0851a80bb001c53840318012002a015c53d034214b4382824306123ecc42992f718b2321c94586c5097a1f2c0598116804740e407f91368013001c004801314e200c40038be3004600ac0038be300462e5c5e88007073a068465582f1057e1d941318b7505723ecc6224023800e008c018c2cd17d1008e0038beb0a7a07a439080231586001c15f86408047001c1cf8b9710b64a2c326805c8027004c004884300462afc5378b9503460e741668be512f22dc42688bcc8047210c2a380230062019c166810680cf151c338897924960f4c26084d3034202f42688093179100c62248979004f0afc5ae402394b610c42a3871524960f4c4c984d314d229b40438a64802700240098a6f063e0b4a009c0090026008c9158026805f1c149964027845e1bfc2bb84d3012600ba011cb2906122e42009c00908620afc2ad8a548013008c04f801317ce29bc0038be30a8e009c004932d07a62f6a013c00717c6151c38a83d313262f343258bdb0782173c0138bc08027001c011803114e22d545f5801317d20b1c62f8b748027001c009802b99962b0a009c6770766004c33080670da61b5c34b80e70b8e043c8c780ed005500c6011809f006202240818547020a151c38783d324c209a2082c3d30e1e4cb41638b6a82072d6c163813716f502265278a75058e498452a4031813e008c0818031108602245ad4031820a00c44bc926116b1041e1e98bdf0d5a4cb442e86ff24f100c62608031130a2b1a018c54707a600c405ecb7916d6492c35680bc8063151c1e980310dfe15dc2698093130a2f7a018c54707a64cb401882c3161904165658bed073a00c458d82c30ab62dea081ca73130a29d2002c65d10ea0012071c09901ed027e0118b9b013e2e6459682c724c22d7204fc007130a2e5a018d2a926be03040748c0f21be40b2011c6eb004619c438f8031013e29bc0038be30e124cb44248bda813f008c01880e3000e027c910808916a9027e00386eb0ce21c7c384810315862d541638b75013e4d8407687a515c1040e1638103020a2a3c167809f15010416384839f10b616ec94541038e124cb44248b6a81c7293c1678a4106f2038c04f8a5481c714f42818a688063008c59682c716ba027c1678aee8047001c37580230e4207a40318a7117d22d5410a839f10b64a2c326803080bb14b434c862b08e230fc07680a500b900c60038bd117c614f4375852d0d32476476b862b107a30fc75c8ccf00b9008e37580231652296c5968b990062022455140318a5a156c5ae82c30bb219a4577402b8f4e2b82011c023149e1c14996922b1699008e37580e3004629bc18f932d24562f6a011d22b01121c142ad853d06f2008c4568a6d146629a452a85250d5a121469381a3108a212c3e587e1088e00aa011c53d00464cb45b585b700621e92011c52d03422aec55b8135090a349c422884f0f961cec011920681c70e7c375871f010a29cc5f2852d01122b1c996885b17be13ac901852f1dc2141410180e281ef00e408e40f3800e192c0da8ef480e7166403985550b7a10847b240ef800e) (ReplayFast.packedGroup 6 0x24e22180c7006502062208427006501061f0803381022cf40498ab100822f1c0198ba1176e0e7c0798176810301045e38093156200cc5d080d501022d9407e8664810301045e38033174203545048093156203ac91f8a65021609ac4178359072648d4040410b90ae1dcc80740fd976e2824075923f14ca14b40208bc700662e8406a87671f6e21048c785bf0bba4712049d35d141102063d283b5171100ce504803300462d92019c0eb01fa1bfc504808101262ac40208bc712c24a3c019885714ca3edc91f8b3d24ea2eda07eca090102008c5b28a0901262ac40208bc712c203ac8ff803314c902061d380811562068c0208bc701d62f1438d802316ca0e8c7fe93212522299459e8b8909a22eda040cbc501d61c6c1d580810bd230ec9488a65176e2cf42978b8924122ef2020c04102822e82020c10b00822cf407e81168283010459e80eb059a2f144bc82bf16c9042e0208b3d01d61c5438c8bc5059a2e82020c0eb0216299402089851789045e96e8bc4821703ac91f8a08808303ac45c8ba10e1e010207ec2c101f9010608580411679042e07588b9022e042c5e2411781d6151c38a80eb24063b5c2e788d5176d042e5d08bb706122cf41678aff058e007c5b240fd9ffe2d9207dc70513d103ce382833924ea0afc422930d16c903561dd86eb02f5022625c8ec480cf46d47d7404d80620042019c52d01aa1c040b94027806604e4013804d01e601fa013c04d13ee4d7403f803302aa03ec52d89f7027248fc5968027027200cc0218b9b247e2cb41ce8b910ae2174c0bb4033809a2e645c9813900fe00cc07e8155073a02a45c8862f0b66213c39d806714b6002416684710b7e4b4c2728b2d0672030424984951d5a032c08940678a623444596853117222e645c9925109de2e2417c8088809b04e4026810b17364ce438d8b99172203f40aa813908ee2e2405484f9014e438452d806716b9042e18b92dd09de2e645c48477172101364fb804d01fa05548b38b5d0272042c086c71b2671042e5968139172614945cc80d50c622e6c18b871909de48045c48647035218742fd8f9082071c6c4c940fda44204e207dc9f700fe2e4c09c81ad0a4a0dfc009854309ca059c9258b9b1722150465981450eca4b4c0d88493247a3b2a079c9851651039e5cc86ad17bd038e08181170612042a069c08f01f9031e0b4816f02da05c46e0404b80ae228c5a3402d84c2496c12b40238752039c01186ff079a0f2c19180fa804700b4147802d009a031c1c192050a5a012c06980f301c604d455d84eb004503fe2c884de81a706ac069922b005903ee1ae926681a7012c073804d0d820d247f181af0315012e02680e7005a481436080d3005a481407386c101f6211442980ff0bca42f40258b1b190e2a0207fcbed190e2b1a07dc0fb11d205045ac40fb821a00b2063c0c7009a00b490280e70d8228cc53a8c8710ae3edc6938a6d01f629cc2f290bd0096290207dc02d018e013407386c1240a28cc53a8c8710ae3edc1c28fb514d103ce01692050ce203cc61f40e3909e1cec0d980c12271034e1a490bd17da2b1c0698bde818f00b48f580c1241604ac1d48c8b06720abc063823f237e03fc15780c7005a013490280e70d82066c0d28607034d0136016920501ce1b048df80fb009a038c5cc8a5b15460abc063927f0ae206be30381a481c703ec01691bf047e296a026c0fb075246fc37f8ffd14b5012e0738323068e00b48df83a904921c6c071804d216206bc2bb85f300961b6c21d859113e903ee1a4802d240a039c8df8fe3079a42f437f871915462cb45cd8b990d8242dc64340cb89de1fdc05380cb023500b699c811f036a1bfc07d802d037a06dc02e800f257a01a207dc1b501ce0ea407d9317037506f642288530dfe00b407386c107521f041ae81bb001e321c03441bb90520cac48441b5836a039c1d48c8b0646197a0dbd27500d506d630b802da672039c379802d06460802016c0e70de600b20d5c34707520f141ae89a4821b1c6c42440e38752038c38d869906ba15dc34d85c1056a13a410c861a81f703ec0d5810d0b4106be11391ed0b2506ae1d780fb07fe0c8448441a9961a1ab457740e78692039a01ec3a50079069e9978b0905962d1a0d2cb1b05962d6a0cdca8105962a3a07fc19b17322f5458c8b590c7249d407f884b109a1e643c882fd06aa0a120cdc38507122cb20c5d32f1a4e2f22026c1fd2152013408e40e7805a039c1e640ff973207945ac40e7875e41ec1ad832f05620e3c07383af1916151408c8535017211aa073c0e7106e46f2073d07b071e46fc1d7835b065e0ac4107862d0dfe322c34980e70b5a433c73e40e7821203fc18480e682ff006456a8dde82f72e843828bc682ef0dec38281d5077d037e0f480de81df07a439080ee82af0d0c53e403d8e020e2c0ab803c82e7193c9478fb1243a0aac42b403d8a8200f20b8c16f082637520b7c16902da10a42088dc282db10b4215837282d319cc609842f08323dc20b3c4fd22e905960d48f3c82b312dc25c8e6e82af150428140b5816a40520a9c3fd211505468798442829f002403f414989fe455a0a2c845109e3ecc39d900125621aca0a1c4eb2505050693a8bd4827b0e7c2e44095812a0b3c165810a826f0154868409381d630bc33880928227406c22c408987c2)) (q (ReplayFast.packedGroup 6 0x2d1a08cc71f0f5e175a08ac115016e000c74e41158c1e02dc2e385c3022a170c2e380031cf20bdc7694115973227cc7d5871e821f017c75541018202373a023c04703ce48b479940e9843a011c7998f5b1ebe1a1413f83bd05ee0512023c0470d76074c8d2827f1f2502be73c80e9012e46947998f39033636c2019c0af006606ac75440b7843a18442e2800304aa092c2e38e7901d2170408385a50ef21eac05b8f2721ba3d32083c1071eb504060808f5c820f3dcc0cd8dcc816f184412a800300bf366c0cd8eba800717043078611016e2f54001805788aa05dc76040038c221714001825501d5000e30885c5000609340754003816e183c5ea85c70b82171400185c50b82015a001ceb11d0e287412b8111043a3aa473a8e110bd60a941f7800300bd03ae6cb81a71d5102de343861101fa047c05b80eb020e2d1c91f84730f7629a2083c0fd020e0b040118b68820f03f41668ba6816f184407e8a1081371514307858f0b1a026c12a824d02d203941e680b701721c64237866f133e0aca067c687019d03ae34586110c1e170c2e085c501d6287405280ce81d71a0c5ea84550dc63ad2067c0cf02ee069c6dd40cf9ea206d46e240c7a53603ac09d814702960f0432580c7019e053408384ef053103ae0a185311f460d6c0dc80cf25360f04325810f02220534941818901d5043e2988517020f01bc04b40c7829604743fb818f00de031a080c19b036a3dd204bc0971eee37440cd8f5e81f73684758819b1d8103a673c9091008e36d204bc0971ea6069c6de4097836a025a06cc1ad1b3502f675c8ed702ee3b22048cecb1d5a05dc75e406fa38e07fc08e402b81f600ac757806582ee3afa015c1b3034a3aa2009c05d00fa01340828037002601ac02e82bf017a00ac0904037802201f4082813300ba00dc166809f057e0b24032806f0abe0402032c37d059a090c04f81190f4e0efc19c82c901b2157c9868106806f004402e852d00fa0414026837d00ca03a43b287a5108a4b4c60787071f8e1b9c09580c106721aa401b8509062a494c1ac813124aa4a8c084809103e60452074c07d00ca043c2a580111f66214c62c928b01d2148a06cc309057e036208cc52d04f501f60088677006201f2082d35d002103ee75d8eab03163b32069c23d066a12ec25b8e62818b0bd472140bf9bea06a46ff40af9b3205ec6cb408986a60222050cf611ef2066c6e940979b8e05dc6e8408982b20982042d16120d1020e0c080831e7612fc7a4408389720592009c06506120212004c4e5002500161a48005015e064c041903d031a064c00481050111001608280090106064c0c68167000a3bec044c3450c9602fc55d40058326020c04b81670376029c05081050012061c0c6813f1432001407f8579068a17fc2568088817f17442024097801202fc04181870326063414d90d30a8e18941a2864b02aa38e45198abb026a2a8a044c1551dba02247264009812e0024057c0830a8a0f4c0ff4009815e002404b861c815f025c0c98029818a3b64757812d1d9900260048083030e064c0c6903909fa13fc78489ff00520532004c0bf0106061c0c9818d06720e742a2903909fa14642bb8f090dfe1c5400484570d8202bc0a680f506fe0efc08c87a5018232cc64b8a74815f06f44de854106fe04f2004c083032615dc38a80bf030e0ce400480af143100260698008818b03140d481b71d51031675e818b1d5902be510853f06fe1c1407d4097817e020c0c38193031a0ce405381bf143207044c981bb0dfe059c7848097015e03144ff40fb81f64bc43d2864d1f66412480040c594420e7429f81a306fe03ec26b813d25e21e9c4dd888102be058425e86c50d861d9c7db852d08e213743cb80c50b6a188418341c1814e02fc50e81c1135e0b3c4d941c193fe070416789d083830e7419c862f0e1e11c20dfc083030e064c09f41bd93fe190c51041bb8e2a264a09fc54302ce1322063c0c7027e3d7c0bd8f8a827f06840bb8f6a818f3dfc7a9812d1eed00a62a286ce802f005c01481a1018d04e61c9829681a740e40b3937f029a03d489b40bf810602fc0c685311f460d6c0dc8193019e059c0694105a442020e041801081c3069476540b181fe27d2041c079069203840588349206e07a42a7818d006e023c1a2818703260ce40058069001e04fc02e836f010643d4082864b02723c8a09fc1e90c862b8406f86c10f4e121c09f40838106442a070c3450692002c0b6836f01c104fe22b813e8067109401941b7884600ca0dac421006506ce20f8032835f10ac01941ad883600ca0d5c419006506a620b8032834f105401941a5882600ca0d0c4110065066e207803283171034019417b881600ca0bbc409006505ce216803282e310a401940138776004a015c2cd005504a60d084d0821704a4085416f8d26142a08bc435022d028e06180a28227471c089416d877600220b4c1110cf504fe29685da825b10740194109827e04b4161810882b346d404041459732308459a4141877a1a145d8412982b239ac25f8f9a800b0014416411789d640a2085ce651efa12ec7c140918136024400e407380e6111401940fd88ee00ca079c2530c39035602b8bd501aa3b3c3448ee281ab1a0406a40eba28e04a206aceaf1d9a1a1c22a8bd4818f031c6f4827f1bf5031e13e82811e29) (ReplayFast.packedGroup 6 0x62404f91c7023900f601e89ba8087367c0d28d98805b037c075401186260c541c98cd28013002404f808b002201bc04040118012022c04f81ff00550026032802d01ae011404f809d01160154029818f0312029403685c325ea171c02b80090022010c05880c880af01fc7208f0f1e6e08c417a8ae880a7022c04f805500ad00b6032808b01ca187406e8003014a05d40b5802d023a046c029869e81cb027c045806f019d038604f808b00dd033e045802a80cb027c045806f0326015e0758045811606cc0bb8ebf00ae022c0bb80cf0312391c0c9818f00ca170c7188ec5008a3a6a032c08b032602940c4806c80af022c032805681bf06d40bb8d9881ab1a3c07e4065811606d40bb8d99011603540d9806481ab022c02f80a505b603f2067c1b51b3103360518020817310dc0ff40b581c23b62050c10d1bf9025e04c804d01be01ba034c31f175900fe6fe8df302ee37da00dcdf502f637c2006c46d014203d4006801b08d2143401f403b8076434201fc03f029a0624784403f813e01bc034805f023a020406780af0c3a025c23f803f06e2039201fc0a100d200fc8988fa2803700340c780f501f20474028801d02760392006c0f501f2017c00d801d001a02d405c805f2366020405780190be2049406691ad18a20cda067c0cf01aa0402066c0810032163406640d58cea03ea05cc05f01f2006c00680f5003a0284234850d1e1102d60888295016a03cc06a401b803617f2006c0f901ea01a402f800d003a049c0c480b90c3a434407d8157012e033c33a8100812f187c04b84b101cd02e6040809f0225017e05c805f0d2a00aa05cc0b9013e406a02fc0b90232101c08a800b00bd046623380190055017e75d805f1b363aac0d681051d99045e005817e8173013480a85cb1fa2101c08c811701720f0c1dc86468173101c08b901b011b023405c41178d2a045a08cd1f5080e067a08bc0730122406a08ac03b224904366fb81a51c09042634a806a81230234010404d809a0242062c1df0189012e14a804a80bb026402e4001821a0002063c0c7000100260048000820f06ec000410382060002042c0850001041608b80008197032c00040fd87ae000205ac0b5000103be0a4800081db261400040e9862e0002071c5170001010e021800081bf189400040dba416000206bd0bd0001030e92580008173494400040b783720002051c579000102862b58000813f13ac000409d89ca000204cc545000102362978000811713bc000407d8e2a000203cc719000101ae2bb800080d315b400040638a62000202ec001014e017475e83d31d9601bc0bb8eac80bb029c00083d300de01360268ebb02f63aaa026c1a1025a3aa2023c199032e029400240379d7605c475f4033834206a47664021a0720002008d2470001002e01b8a108003002c8b38001013e0044035802305820082005c001013e013406b800a80331874001861480270e9c7d687c0801f00cc6ce8ebd03363ab2000c001237e004c00780010022008c010804d00d60e9c37f8ffd00ba041409780630252047a007c013020a00040088023004204bc026800f00ba018c08f816300d5003e00080110046008402682af00f20af40354001801600040078013808e0042000c10500d200641dd86eb03d2004403e80010116004c0b6408b8672004406180ed0116037a03ec54107761bac1bf81e90e420e7c1df92f10f4e19347db86990c560274373405583f200ee0278054806f03f450e4031803213940bc813e803300dc03e8011014a00c401d855b003100ee01b807d011a02dc00880a5011e07440bc820b06ca00ec04c9254807702dc0bc803b029a0a1c0504099806e0044018808d0132023c08880a30172036c07240a38a9611aa046c0110a960b8c36a814c80fb00dc05b8179074e01f40084037802200dc8b3834901d2138c0bc91bf0f820654046811c806f004401880e903a2138c06f81d103d2028c01b80e281d305e40ce834906960044018800b0032156c08440dd8c3a0d2c00180cc814302dc00880a101dd01f604780a5004601f43e0406d8c3627d403640cd815e01b430a40b786960012057c61d00063fa2050c0a501d900f601e8a1d021a004201ec38b142214ac31787011f6a2114429803d113e02bc3808a1924ca028201ec03d0c9e0282057c54f138902860e789c4807b00f4508405580aa047204ac29513c901f61ad820a808f00c402382510ab60372023d2dd00f9006604a809e8007006405b80030b82170c0238f471e821b8c7a240478c1e170c2e085c7000602dc00c85c5079a39e410e80471f2a3e4c07482f70efe1e7419f404782823b5a00cc0b70006171c2e285c10b8618442d5801901423b3c1268e79043a011c3bc87ab1d76087486e8e888143087408380af012e1de441288351d761bac06681010de602842f386c8819b18842f18654808f09fc02340198b82000c767860f00321c7a04dcf5f0242380a00cc0cd0b82183c2e180030b8e02dc1c8838f003204ac56a80190c1e17042e380b70c22000c2e180cd071a046473c8115227204c200cc60f0b82171c05b861100061c742e180cd071a04641c783911cf2045400c809b21c204c60b78675026103362e085c7016e183c38f9215019a0452098cf9705ee3d0a095c71f1cf2380c6f682f718020462090c45b0506))) (q (q (ReplayFast.packedGroup 5 0x22c0618057157e00445ed8a6f00d2149c0308bac8013000400780cb00220d140044015811601748174009801200043fb808b0e26017408180310c96005c031816d029e156c5798151120a00548e18072802f038c00040118002022c048400f80122754007837f00221c14508852900f6005c7db86e70c561b943548031000e1d9c9b28001011626ec16181b113e203041d7826b23060a5491a80a9217e27dc17980d0802f1c141cf853d06fe215c3b987a70dde1bc462c92f7077e275436082a902ba42fc1e489f0802300040838a20801f000408189fe8013000404580ba80030024000802700d6004400780930d2a405400b4011800a09540194009802200040148093009e006c0048031012e001c01383f901662b52014c0110052016c86840298002009c02f8017812e005c04a401b802200240008027005200bc1299103003500be05080bf034205c46fc4029805200bc6fa81ab1b1900be0d781a11b1500a66fe8df7034e363a00dc0110012095c8a782588023002400080270052003c1298011007e006c0d0812d1bdd00460008027005200c404b800715aa042414a4009802200240188001012e286401a80370126013c1fc80ad00ea01dc032802e806f405466790ed0be2088201ac001012e2752017c083021606940b8822d1e550026004801180020132004c0310002025c50c800900b24344049818301a60d9c0194009812e067c02791908003009c018809f00020024954811d000a063c06b80b7002246d48608e79062a01540b68b7e802300ac01380012552027c004811d000a063c008861b0bda03dc017869501f900be06b811d031e01b418a85090272334a008c0b701ae00c42e384730b86170497a8e79029e026c7c940018062001c4dd809f142a149c50c848509a6009c0008fc313fe271401a86ff00fa288401789f7068a0b7401b802b005a1a540c7801100964dec12990b8806f0b741ef91b500ce021c1ac91bb0fb900d600089ff013e28542e7802d032602f40208746804f00d404f8031006e0124004807f0326063c04780a5022203dc01c81eb01e201540138aef04623d1203fc035013e00dc1fd802c809300c40038037006a041403f8049005901fe8408084806f00ac01a809f238d00ce01b8033016900de01b8ebc806b01fc0248031012e001c01a808480ff003c09b809280cb03b407f405f80be0352021c04300c900b6016810e80830104508406f813a28640c4830a80730c540088cd305be00e2036c0b7013e002404e864b029e3b4a021c043034e05cc75f40659d7603647664057818e286202ac0c5243100f601e8a2080a7026423440458056) (ReplayFast.packedGroup 3 0xf3403c800f014a02240b7800c801f003c001808b000218740229107032a00149368070801f0f34001808b0002063c0c2811b001e441c41d800c801f000c0c7808b013e022401d802c800b000c00280db032202aa002c02311d20004001808b022d000e001805d006200141e6800780f2001c01e4003800602641a487c1237e00940cf819d18060d8402c812302ea007421c815a800701cc000800f0692067c00985f100320084008843f00060164051401182a60082007c031000203a405780ff069210fc0cf8059019900161a980048013032c04b4001801200040188a19002a0004018810314321fdc06080cb0672)) (q (ReplayFast.packedGroup 2 0x140048345000e001402e80090642025c3fb8003262208e40b68af3029e2412003c005012e1fdc02e817c800b022c04f80072052001401640078116010c002c005013e001c05c80ce800f022c00080af001601ba002c0a700ba0004052861d01c200aa001c349079a00c400383490006022c002809f0002) (q (ReplayFast.packedGroup 1 0xb1c4ea89f1059a007c4f24005800a0174049800500060004046800500ba025c00380470fee014414c400782f2001403580ef000e002488880528013) (ReplayFast.packedGroup 0 0x1800513fe00040028a1d059e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29222 : (runProg 6 (evenMask 217) (s29222,get4 s29222 0) p29222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h62 h76 h80 h88 h91 h99 h102 h103 h104 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s29222 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,(R Z4858 u8 8),Z932,Z932⟩,⟨(R Z1787 u39 39),Z5988,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2651,(R Z7011 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z141,(R (R (R Z4037 u8 8) u60 60) u124 124),Z141,Z141⟩,⟨(R u24 Z1111 24),(R (R Z5205 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2056 u8 8),(R (R Z6234 u16 16) u80 80),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u24 Z2853 24),(R (R Z7408 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z340,Z4331,Z340,Z340⟩,⟨Z1344,Z5381,Z1344,Z1344⟩,⟨(R u109 Z2316 109),Z6436,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 Z3266 62),Z7497,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4662 u60 60) u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1505 29),(R Z5608 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),Z6664,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3495,(R Z7781 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z991,(R (R (R Z4902 u8 8) u60 60) u124 124),Z991,Z991⟩,⟨Z1831,Z6034,Z1831,Z1831⟩,⟨(R u49 Z2682 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4155 u102 102),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 Z1151 24),(R Z5238 u102 102),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2176,(R (R (R Z6313 u16 16) u80 80) u99 99),Z2176,Z2176⟩,⟨(R u49 Z2907 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4383,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1394 91),Z5426,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2333 45),(R Z6540 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7558,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4710 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1008 24),(R (R Z5085 u60 60) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6072 u104 104),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R (R Z2781 u102 102) u126 126),Z7254,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z247,Z4211,Z247,Z247⟩,⟨(R u24 Z1205 24),Z5302,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2210,(R (R Z6344 u16 16) u80 80),Z2210,Z2210⟩,⟨Z2999,(R (R (R Z7456 u16 16) u80 80) u99 99),Z2999,Z2999⟩⟩,⟨⟨Z491,Z4539,Z491,Z491⟩,⟨(R u91 Z1440 91),(R Z5475 u102 102),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2398 45),(R Z6580 u99 99),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3352,(R Z7707 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z746 u16 16),(R Z4769 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1639,(R (R Z5776 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u113 Z2549 113),(R Z6849 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3980 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1041 u88 88),(R (R Z5145 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1947,Z6148,Z1947,Z1947⟩,⟨(R u103 Z2821 103),Z7356,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z296 u102 102),Z4256,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1287 93),Z5329,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2270,Z6388,Z2270,Z2270⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7473 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z530,(R (R Z4577 u60 60) u124 124),Z530,Z530⟩,⟨(R u93 Z1488 93),Z5541,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2457 u16 16),(R Z6616 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3427,(R Z7746 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4804 u8 8) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R (R Z5851 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2586 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z959,(R (R (R Z4865 u8 8) u60 60) u124 124),Z959,Z959⟩,⟨Z1819,(R Z5998 u104 104),Z1819,Z1819⟩,⟨Z2660,(R (R Z7053 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R Z165 u12 12),(R Z4046 u8 8),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1128,Z5215,Z1128,Z1128⟩,⟨(R u109 Z2116 109),(R Z6262 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u24 Z2859 24),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4336 u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1350,(R (R (R Z5387 u60 60) u102 102) u124 124),Z1350,Z1350⟩,⟨(R u109 Z2320 109),(R Z6498 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3273,Z7516,Z3273,Z3273⟩⟩,⟨⟨(R u76 Z600 76),Z4679,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5614 u60 60) u124 124),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2502 49),Z6696,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3501,(R Z7799 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z996 24),Z5062,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1835,(R (R Z6042 u16 16) u80 80),Z1835,Z1835⟩,⟨Z2731,Z7093,Z2731,Z2731⟩⟩,⟨⟨Z186,Z4175,Z186,Z186⟩,⟨(R u24 Z1158 24),Z5261,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2183,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2183,Z2183⟩,⟨Z2946,(R (R (R Z7444 u16 16) u80 80) u99 99),Z2946,Z2946⟩⟩,⟨⟨Z455,(R (R Z4409 u60 60) u124 124),Z455,Z455⟩,⟨(R u91 Z1404 91),Z5436,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6548,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3319,Z7590,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4726 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6803,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5093 u102 102),Z1023,Z1023⟩,⟨(R Z1894 u39 39),Z6082,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z265,(R Z4220 u102 102),Z265,Z265⟩,⟨(R u24 Z1212 24),Z5309,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2237 u99 99),Z6352,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R Z3021 u27 27) u60 60),(R (R (R Z7460 u16 16) u80 80) u99 99),(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4543 u60 60) u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u91 (R u76 Z1445 76) 91),(R Z5480 u102 102),(R u91 (R u76 Z1445 76) 91),(R u91 (R u76 Z1445 76) 91)⟩,⟨(R u109 Z2412 109),(R Z6588 u99 99),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3359,Z7716,Z3359,Z3359⟩⟩,⟨⟨(R Z771 u80 80),(R Z4784 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1655 u80 80),(R (R (R Z5799 u60 60) u102 102) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),(R Z6856 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3988 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1051 29),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z6180,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R u103 Z2830 103),(R Z7375 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z300,(R Z4280 u102 102),Z300,Z300⟩,⟨Z1307,Z5341,Z1307,Z1307⟩,⟨Z2279,Z6408,Z2279,Z2279⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7478 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4595 u102 102),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1492 93),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2461 u16 16),(R Z6624 u104 104),(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3454,Z7750,Z3454,Z3454⟩⟩,⟨⟨Z906,(R Z4815 u8 8),Z906,Z906⟩,⟨Z1734,(R (R Z5863 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2590 49),(R Z6950 u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,(R (R (R (R Z4873 u8 8) u60 60) u102 102) u124 124),Z969,Z969⟩,⟨Z1823,Z6008,Z1823,Z1823⟩,⟨Z2670,(R (R Z7072 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z173,Z4128,Z173,Z173⟩,⟨(R Z1142 u88 88),Z5224,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2151,(R (R Z6296 u16 16) u80 80),Z2151,Z2151⟩,⟨Z2868,(R (R Z7419 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z380,Z4356,Z380,Z380⟩,⟨Z1355,Z5407,Z1355,Z1355⟩,⟨(R u109 Z2324 109),Z6510,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u62 Z3280 62),(R Z7532 u99 99),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R u76 Z607 76),Z4691,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1529 93),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3531,(R Z7803 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1000 24),Z5067,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1839,Z6052,Z1839,Z1839⟩,⟨(R u62 Z2749 62),(R (R (R Z7193 u16 16) u80 80) u99 99),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4179 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,(R (R Z5274 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2187,(R (R Z6328 u16 16) u80 80),Z2187,Z2187⟩,⟨Z2982,(R (R Z7448 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z476,Z4431,Z476,Z476⟩,⟨(R u91 Z1409 91),Z5457,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2359 109),Z6560,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3325,Z7624,Z3325,Z3325⟩⟩,⟨⟨(R Z695 u16 16),(R Z4754 u8 8),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5747 u60 60) u124 124),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2525 49),(R Z6831 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,Z5101,Z1030,Z1030⟩,⟨Z1931,Z6090,Z1931,Z1931⟩,⟨Z2802,Z7307,Z2802,Z2802⟩⟩,⟨⟨Z276,Z4238,Z276,Z276⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5317,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z2241 u99 99),Z6364,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3037,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z501 76),(R Z4553 u102 102),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1453 76),(R (R Z5496 u60 60) u124 124),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6596 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3382,(R Z7736 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z830,(R (R Z4790 u8 8) u102 102),Z830,Z830⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6860 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4012 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R Z6198 u99 99),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2840,(R (R Z7398 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4298,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1316,Z5368,Z1316,Z1316⟩,⟨(R Z2289 u124 124),(R Z6416 u99 99),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3235 u61 61),(R (R Z7484 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R u91 (R u76 Z544 76) 91),(R Z4604 u102 102),(R u91 (R u76 Z544 76) 91),(R u91 (R u76 Z544 76) 91)⟩,⟨(R u93 Z1496 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6640,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3460,(R (R Z7770 u99 99) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z922,(R (R (R Z4823 u8 8) u60 60) u124 124),Z922,Z922⟩,⟨Z1752,Z5956,Z1752,Z1752⟩,⟨(R u113 Z2605 113),(R Z6993 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z980 91),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1827,Z6016,Z1827,Z1827⟩,⟨Z2677,(R (R Z7077 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u76 Z178 76),Z4139,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1146,Z5230,Z1146,Z1146⟩,⟨Z2158,(R (R Z6308 u16 16) u80 80),Z2158,Z2158⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7434 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4360 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1359,(R (R Z5412 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2329,Z6528,Z2329,Z2329⟩,⟨Z3300,Z7547,Z3300,Z3300⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4698 u60 60) u124 124),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1553,(R (R Z5647 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R (R (R Z6784 u16 16) u80 80) u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3566,(R Z7817 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,Z5078,Z1004,Z1004⟩,⟨Z1860,Z6064,Z1860,Z1860⟩,⟨(R u62 Z2754 62),(R (R Z7199 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4188,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),(R Z5284 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2198,(R (R Z6336 u16 16) u80 80),Z2198,Z2198⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7452 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z483 u12 12),Z4466,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1413,(R Z5464 u102 102),Z1413,Z1413⟩,⟨(R u45 Z2385 45),(R (R Z6572 u99 99) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3335,(R (R Z7697 u99 99) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z719 u80 80),(R Z4764 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1595 93),Z5768,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),Z6842,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1037 u88 88),Z5123,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1940,Z6098,Z1940,Z1940⟩,⟨(R u103 Z2816 103),(R Z7344 u99 99),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z287,(R (R Z4244 u60 60) u124 124),Z287,Z287⟩,⟨(R u29 Z1261 29),Z5322,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2247,Z6378,Z2247,Z2247⟩,⟨(R u91 Z3044 91),(R (R Z7468 u16 16) u80 80),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z505,Z4567,Z505,Z505⟩,⟨(R u93 Z1484 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2440,(R Z6606 u104 104),Z2440,Z2440⟩,⟨Z3413,(R Z7742 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4799 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z6875,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4027 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1098 24),Z5194,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2044,Z6212,Z2044,Z2044⟩,⟨(R u24 Z2847 24),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u103 Z333 103),Z4317,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1323,Z5376,Z1323,Z1323⟩,⟨(R (R u45 Z2312 45) u61 61),Z6428,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3260,Z7490,Z3260,Z3260⟩⟩,⟨⟨(R u91 (R u76 Z548 76) 91),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u91 (R u76 Z548 76) 91),(R u91 (R u76 Z548 76) 91)⟩,⟨(R u29 Z1501 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6656,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3488,(R (R Z7774 u99 99) u104 104),Z3488,Z3488⟩⟩,⟨⟨Z927,(R Z4837 u8 8),Z927,Z927⟩,⟨(R Z1761 u102 102),Z5974,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2628,(R Z7003 u99 99),Z2628,Z2628⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z933,(R (R Z4859 u8 8) u102 102),Z933,Z933⟩,⟨(R Z1788 u39 39),Z5990,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2652 u60 60),(R Z7013 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),(R (R (R Z4038 u8 8) u60 60) u124 124),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1114,Z5208,Z1114,Z1114⟩,⟨Z2083,(R (R Z6236 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2854,(R (R Z7409 u16 16) u80 80),Z2854,Z2854⟩⟩,⟨⟨(R u103 Z341 103),Z4332,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1347,(R Z5383 u102 102),Z1347,Z1347⟩,⟨(R u109 Z2317 109),Z6438,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 Z3267 62),Z7498,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4663 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1506 29),Z5610,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),Z6672,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3496,(R Z7785 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z5058,Z992,Z992⟩,⟨Z1832,Z6036,Z1832,Z1832⟩,⟨(R u49 Z2693 49),Z7082,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z183,(R Z4156 u102 102),Z183,Z183⟩,⟨(R u24 Z1152 24),(R (R Z5244 u60 60) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2177,(R (R (R Z6314 u16 16) u80 80) u99 99),Z2177,Z2177⟩,⟨(R u113 Z2921 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4387 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1395 91),(R (R Z5428 u60 60) u124 124),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2334 45),Z6542,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7565,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4711 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),(R Z5718 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1017,Z5088,Z1017,Z1017⟩,⟨(R (R Z1869 u99 99) u104 104),Z6074,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R Z2782 u126 126),(R Z7269 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z255,Z4212,Z255,Z255⟩,⟨(R u24 Z1206 24),(R (R Z5304 u60 60) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2211,(R (R Z6346 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3011,(R (R (R Z7457 u16 16) u80 80) u99 99),Z3011,Z3011⟩⟩,⟨⟨Z492,Z4540,Z492,Z492⟩,⟨(R u91 Z1441 91),(R Z5476 u102 102),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2409 109),(R Z6582 u99 99),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3353,(R Z7708 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4775 u8 8) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1645,(R (R Z5780 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u113 Z2550 113),(R Z6850 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3982 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1042,(R Z5148 u102 102),Z1042,Z1042⟩,⟨Z1948,(R (R Z6173 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2822,(R (R Z7362 u99 99) u104 104),Z2822,Z2822⟩⟩,⟨⟨(R Z297 u102 102),Z4258,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5330,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u76 Z2272 76),Z6392,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 Z3169 62),(R (R Z7474 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R (R Z535 u12 12) u27 27),(R (R Z4579 u60 60) u124 124),(R (R Z535 u12 12) u27 27),(R (R Z535 u12 12) u27 27)⟩,⟨(R u93 Z1489 93),Z5547,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2458 u16 16),(R Z6618 u104 104),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3430,(R Z7747 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z883,(R Z4809 u8 8),Z883,Z883⟩,⟨Z1729,(R (R Z5854 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u49 Z2587 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z960 u27 27),(R Z4867 u8 8),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1820,(R Z6000 u104 104),Z1820,Z1820⟩,⟨Z2661,(R (R Z7068 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z4122,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1138,Z5217,Z1138,Z1138⟩,⟨(R u109 Z2122 109),(R Z6264 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2860 24),(R (R Z7416 u16 16) u80 80),(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨(R u103 Z345 103),Z4341,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1352,Z5399,Z1352,Z1352⟩,⟨(R u109 Z2321 109),(R Z6502 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3274,(R Z7522 u99 99),Z3274,Z3274⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4682 u60 60) u124 124),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5616,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2505 49),(R Z6722 u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3503,(R Z7800 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z997,Z5063,Z997,Z997⟩,⟨Z1836,Z6046,Z1836,Z1836⟩,⟨Z2734,Z7182,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z187 76),Z4176,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1186,Z5262,Z1186,Z1186⟩,⟨Z2184,(R (R Z6322 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u62 Z2952 62),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z459,(R (R Z4410 u60 60) u124 124),Z459,Z459⟩,⟨(R u91 Z1406 91),Z5439,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u45 Z2338 45),Z6550,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3320,(R Z7598 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4727 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),Z5737,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,(R Z6810 u104 104),Z2522,Z2522⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,Z5095,Z1024,Z1024⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6084,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7300 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z267,Z4227,Z267,Z267⟩,⟨(R u24 Z1214 24),(R (R Z5311 u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2238,Z6358,Z2238,Z2238⟩,⟨(R (R Z3022 u27 27) u60 60),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4544 u60 60) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u91 (R u76 Z1447 76) 91),Z5490,(R u91 (R u76 Z1447 76) 91),(R u91 (R u76 Z1447 76) 91)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6590 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3372,Z7731,Z3372,Z3372⟩⟩,⟨⟨(R Z772 u80 80),(R Z4785 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5801 u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R Z6857 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3990 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R Z5164 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z6182,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u103 Z2832 103),Z7377,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z314,Z4288,Z314,Z314⟩,⟨Z1310,Z5342,Z1310,Z1310⟩,⟨(R u76 Z2281 76),Z6410,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3211,(R (R Z7480 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u91 (R u76 Z541 76) 91),(R Z4596 u102 102),(R u91 (R u76 Z541 76) 91),(R u91 (R u76 Z541 76) 91)⟩,⟨(R u93 Z1493 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2467,(R Z6626 u104 104),Z2467,Z2467⟩,⟨Z3455,Z7751,Z3455,Z3455⟩⟩,⟨⟨Z907,(R (R Z4817 u8 8) u102 102),Z907,Z907⟩,⟨Z1735,(R (R Z5867 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z6952,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3794,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z970 91),(R (R Z4875 u8 8) u102 102),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1824,Z6010,Z1824,Z1824⟩,⟨Z2673,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2673,Z2673⟩⟩,⟨⟨Z174,Z4131,Z174,Z174⟩,⟨(R Z1143 u88 88),Z5225,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2152,(R (R Z6298 u16 16) u80 80),Z2152,Z2152⟩,⟨Z2871,(R (R Z7420 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4357 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1356,Z5408,Z1356,Z1356⟩,⟨(R u109 Z2325 109),Z6512,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3284,(R Z7533 u99 99),Z3284,Z3284⟩⟩,⟨⟨(R u76 Z611 76),Z4692,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1531 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3545,(R Z7809 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨(R u24 Z1001 24),(R (R Z5070 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1840,Z6058,Z1840,Z1840⟩,⟨Z2750,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4180 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1195 u88 88),(R Z5278 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2188,(R (R Z6330 u16 16) u80 80),Z2188,Z2188⟩,⟨Z2992,(R (R Z7449 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z477,Z4447,Z477,Z477⟩,⟨(R u91 Z1410 91),Z5459,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2362 109),Z6564,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3327,(R Z7689 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z696,(R Z4757 u8 8),Z696,Z696⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R Z5751 u60 60) u124 124),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u49 Z2526 49),(R Z6839 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,Z5111,Z1031,Z1031⟩,⟨Z1934,Z6092,Z1934,Z1934⟩,⟨Z2805,Z7309,Z2805,Z2805⟩⟩,⟨⟨Z281,Z4239,Z281,Z281⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z5318 u102 102),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2242,(R Z6366 u99 99),Z2242,Z2242⟩,⟨(R u91 Z3038 91),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u91 Z3038 91),(R u91 Z3038 91)⟩⟩,⟨⟨Z502,(R Z4554 u102 102),Z502,Z502⟩,⟨(R u76 Z1456 76),Z5499,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6598 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3385,(R Z7738 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4795 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5810 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6861 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4015 u8 8) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6202 u104 104),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2843,(R (R Z7400 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z329,(R (R Z4302 u60 60) u124 124),Z329,Z329⟩,⟨Z1317,(R (R Z5370 u60 60) u124 124),Z1317,Z1317⟩,⟨(R u45 Z2297 45),(R Z6418 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3242,(R (R Z7486 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨(R u76 Z545 76),(R Z4608 u102 102),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1497 93),Z5576,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2484 u80 80),Z6644,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3462,(R (R Z7771 u99 99) u104 104),Z3462,Z3462⟩⟩,⟨⟨Z923,(R Z4825 u8 8),Z923,Z923⟩,⟨Z1753,Z5958,Z1753,Z1753⟩,⟨(R u113 Z2612 113),Z6994,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R (R (R Z4895 u8 8) u60 60) u124 124),Z985,Z985⟩,⟨Z1828,Z6020,Z1828,Z1828⟩,⟨(R Z2678 u124 124),(R (R Z7078 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z179,Z4147,Z179,Z179⟩,⟨(R Z1147 u88 88),Z5231,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2159,(R (R Z6309 u16 16) u80 80),Z2159,Z2159⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7435 u16 16) u80 80) u99 99),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4368,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1388 91),(R (R Z5416 u60 60) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u45 Z2330 45),(R Z6534 u99 99),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3310,Z7550,Z3310,Z3310⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4699 u60 60) u124 124),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1555 29),(R (R Z5651 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3582,Z7821,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3855,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,Z5082,Z1005,Z1005⟩,⟨Z1864,(R Z6066 u99 99),Z1864,Z1864⟩,⟨Z2757,(R (R Z7200 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z4190,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R (R Z5295 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2199,(R (R Z6337 u16 16) u80 80),Z2199,Z2199⟩,⟨(R Z2996 u124 124),(R (R (R (R Z7453 u16 16) u80 80) u99 99) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z486 76),Z4527,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1424,Z5467,Z1424,Z1424⟩,⟨(R u45 Z2386 45),(R Z6574 u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3337,(R Z7698 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4765 u8 8) u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1606,Z5770,Z1606,Z1606⟩,⟨(R u49 Z2530 49),Z6843,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1038 u88 88),(R (R Z5124 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1943,(R (R Z6112 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2817,Z7346,Z2817,Z2817⟩⟩,⟨⟨Z290,Z4250,Z290,Z290⟩,⟨(R Z1278 u27 27),Z5323,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2253,Z6380,Z2253,Z2253⟩,⟨(R Z3046 u124 124),(R (R Z7470 u16 16) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z510,Z4574,Z510,Z510⟩,⟨(R u93 Z1485 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2446,(R Z6608 u104 104),Z2446,Z2446⟩,⟨Z3417,(R Z7743 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4800 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5840 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1099 24),Z5197,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2047,Z6216,Z2047,Z2047⟩,⟨(R u24 Z2849 24),(R (R Z7404 u16 16) u80 80),(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨Z334,Z4318,Z334,Z334⟩,⟨Z1327,Z5377,Z1327,Z1327⟩,⟨(R u109 Z2313 109),Z6430,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3261,(R Z7492 u99 99),Z3261,Z3261⟩⟩,⟨⟨(R u91 Z550 91),(R Z4619 u102 102),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 Z1502 29),(R (R Z5585 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6658,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,(R (R Z7775 u99 99) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z929,(R (R Z4850 u8 8) u102 102),Z929,Z929⟩,⟨Z1762,Z5976,Z1762,Z1762⟩,⟨Z2647,(R Z7004 u99 99),Z2647,Z2647⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,(R Z4862 u8 8),Z934,Z934⟩,⟨Z1789,Z5992,Z1789,Z1789⟩,⟨(R Z2653 u60 60),Z7016,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R (R (R Z4039 u8 8) u60 60) u124 124),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1120,Z5209,Z1120,Z1120⟩,⟨(R u45 Z2084 45),Z6256,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u24 Z2855 24),(R (R Z7410 u16 16) u80 80),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4334 u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1348,(R Z5385 u102 102),Z1348,Z1348⟩,⟨(R u109 Z2318 109),Z6494,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u62 Z3268 62),Z7500,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4664 u60 60) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5611,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2497 49),Z6676,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3498,(R Z7797 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z994 24),Z5059,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1833,Z6038,Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R Z7086 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z184 76),Z4163,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u24 Z1154 24),Z5258,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2180,(R (R (R Z6316 u16 16) u80 80) u99 99),Z2180,Z2180⟩,⟨(R u113 Z2928 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4388 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1396 91),Z5432,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6544,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3317,Z7582,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4712 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1569 29),(R Z5720 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,Z5089,Z1018,Z1018⟩,⟨(R Z1870 u104 104),Z6078,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2783 u102 102),(R (R Z7293 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z256,Z4215,Z256,Z256⟩,⟨(R u24 Z1208 24),Z5306,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2212,(R (R Z6348 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3016,(R (R (R Z7458 u16 16) u80 80) u99 99),Z3016,Z3016⟩⟩,⟨⟨Z495,(R (R Z4541 u60 60) u124 124),Z495,Z495⟩,⟨(R u91 (R u76 Z1442 76) 91),(R Z5477 u102 102),(R u91 (R u76 Z1442 76) 91),(R u91 (R u76 Z1442 76) 91)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6584 u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3355,(R Z7709 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4781 u8 8) u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5783 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R Z6851 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3983 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1949,(R (R Z6174 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u103 Z2823 103),(R Z7364 u99 99),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z298 u102 102),Z4262,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5335,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u76 Z2275 76),Z6396,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7476 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R (R Z536 u12 12) u27 27),(R (R Z4580 u60 60) u124 124),(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,⟨(R u93 Z1490 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2459 u16 16),(R Z6620 u104 104),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3451,Z7748,Z3451,Z3451⟩⟩,⟨⟨Z894,(R (R (R Z4810 u8 8) u60 60) u124 124),Z894,Z894⟩,⟨Z1730,(R (R Z5857 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u49 Z2588 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3773,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z962 u27 27),(R (R Z4869 u8 8) u102 102),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1821,Z6004,Z1821,Z1821⟩,⟨Z2666,(R (R Z7069 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z4123,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1139,Z5218,Z1139,Z1139⟩,⟨Z2136,(R (R Z6293 u16 16) u80 80),Z2136,Z2136⟩,⟨Z2861,(R (R Z7417 u16 16) u80 80),Z2861,Z2861⟩⟩,⟨⟨(R u103 Z346 103),Z4350,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1353,(R (R Z5400 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2322 109),(R Z6504 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 Z3278 62),Z7524,(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4683 u60 60) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1527 93),(R Z5618 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),(R Z6723 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,(R Z7801 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,(R Z5064 u102 102),Z998,Z998⟩,⟨Z1837,Z6048,Z1837,Z1837⟩,⟨(R u62 Z2742 62),(R (R Z7188 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z190,(R (R Z4177 u60 60) u124 124),Z190,Z190⟩,⟨Z1187,Z5264,Z1187,Z1187⟩,⟨Z2185,(R (R Z6324 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u62 Z2965 62),(R (R Z7446 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z465,(R (R Z4411 u60 60) u124 124),Z465,Z465⟩,⟨(R u91 Z1407 91),(R (R Z5440 u60 60) u124 124),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6552,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3321,(R Z7605 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z671,(R (R Z4728 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1583 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),Z6815,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z5098,Z1025,Z1025⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6086,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2787,(R (R Z7304 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z270 u8 8),Z4231,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u24 Z1216 24),Z5314,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2239 u99 99),Z6360,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4551,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1450,(R (R Z5491 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u109 Z2420 109),(R Z6592 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3373,(R (R Z7733 u99 99) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z773 u80 80),(R Z4788 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5804 u60 60) u102 102) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R Z6858 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3994 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z6192,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R u103 Z2833 103),Z7383,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z317,Z4291,Z317,Z317⟩,⟨Z1311,Z5348,Z1311,Z1311⟩,⟨(R u76 Z2283 76),Z6412,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3232 u61 61),(R (R Z7481 u16 16) u80 80),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4599 u102 102),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1494 93),Z5572,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2473,Z6630,Z2473,Z2473⟩,⟨Z3456,Z7753,Z3456,Z3456⟩⟩,⟨⟨Z920,(R Z4819 u8 8),Z920,Z920⟩,⟨Z1736,(R (R Z5870 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R Z6984 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z971 91),(R (R (R Z4886 u8 8) u60 60) u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1825,Z6012,Z1825,Z1825⟩,⟨(R Z2675 u124 124),(R (R Z7075 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u76 Z175 76),Z4135,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1144 u88 88),(R Z5226 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2156,(R (R Z6300 u16 16) u80 80),Z2156,Z2156⟩,⟨Z2877,(R (R Z7421 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4358 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1357,(R (R Z5409 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u109 Z2326 109),Z6516,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3298,(R Z7534 u99 99),Z3298,Z3298⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4694,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3547,(R Z7811 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3850,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1002 24),Z5072,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1858,Z6060,Z1858,Z1858⟩,⟨(R u62 Z2751 62),(R (R Z7195 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4186,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),(R Z5281 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2189,(R (R Z6332 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7450 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z478,(R (R Z4458 u60 60) u124 124),Z478,Z478⟩,⟨(R u91 Z1411 91),Z5460,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2382,Z6566,Z2382,Z2382⟩,⟨Z3328,Z7690,Z3328,Z3328⟩⟩,⟨⟨Z714,(R Z4758 u8 8),Z714,Z714⟩,⟨(R u93 Z1593 93),(R Z5757 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),(R Z6840 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1035,(R (R Z5112 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1936,Z6094,Z1936,Z1936⟩,⟨(R Z2808 u39 39),(R Z7311 u99 99),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z284,(R (R Z4242 u60 60) u124 124),Z284,Z284⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5320,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2243,(R Z6368 u99 99),Z2243,Z2243⟩,⟨Z3042,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3042,Z3042⟩⟩,⟨⟨Z503,(R Z4556 u102 102),Z503,Z503⟩,⟨(R u29 Z1477 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2424 109),(R Z6602 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3390,(R Z7740 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4796 u8 8) u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,Z6863,Z2574,Z2574⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4016 u8 8) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,(R (R Z5191 u60 60) u124 124),Z1091,Z1091⟩,⟨Z2041,(R Z6204 u104 104),Z2041,Z2041⟩,⟨(R u24 Z2844 24),(R (R Z7401 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4304 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1321,(R Z5373 u102 102),Z1321,Z1321⟩,⟨(R u45 Z2299 45),(R Z6420 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3244,(R (R Z7487 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R u91 (R u76 Z546 76) 91),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u91 (R u76 Z546 76) 91),(R u91 (R u76 Z546 76) 91)⟩,⟨(R u93 Z1499 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6652,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3465,(R (R Z7772 u99 99) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z925,(R Z4828 u8 8),Z925,Z925⟩,⟨(R Z1759 u102 102),(R (R Z5970 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2614 113),(R (R Z7001 u99 99) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R (R (R Z4898 u8 8) u60 60) u124 124),Z989,Z989⟩,⟨Z1829,Z6024,Z1829,Z1829⟩,⟨(R Z2679 u124 124),(R (R Z7079 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z180,Z4151,Z180,Z180⟩,⟨Z1148,(R (R Z5232 u60 60) u124 124),Z1148,Z1148⟩,⟨Z2161,(R (R Z6310 u16 16) u80 80),Z2161,Z2161⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4370,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1389 91),Z5420,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u45 Z2331 45),(R Z6536 u99 99),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7552,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z4700 u60 60) u124 124),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1556 29),Z5711,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3585,Z7843,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3857,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1006 24),Z5083,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z6068 u99 99),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2764,Z7208,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),Z4195,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1202 24),Z5299,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2205,(R (R Z6340 u16 16) u80 80),Z2205,Z2205⟩,⟨(R Z2997 u126 126),(R (R (R Z7454 u16 16) u80 80) u99 99),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u76 Z488 76),Z4531,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R Z5470 u60 60) u124 124),(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,⟨(R u45 Z2394 45),(R Z6576 u99 99),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3339,(R Z7703 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R Z721 u80 80),(R Z4767 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u24 Z1624 24),(R (R Z5771 u60 60) u124 124),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2531 49),Z6845,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3644⟩⟩,⟨⟨⟨Z87,(R (R Z3963 u60 60) u124 124),Z87,Z87⟩,⟨Z1039,Z5141,Z1039,Z1039⟩,⟨Z1945,Z6126,Z1945,Z1945⟩,⟨(R u103 Z2819 103),Z7347,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z294,Z4252,Z294,Z294⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z5324 u60 60) u124 124),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6382,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7471 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z512,Z4575,Z512,Z512⟩,⟨(R u93 Z1486 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2452,(R Z6610 u104 104),Z2452,Z2452⟩,⟨Z3422,(R Z7744 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4802 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5844 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4035 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1107 24),Z5198,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6224,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u24 Z2850 24),(R (R Z7405 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u103 Z335 103),Z4326,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1328,Z5378,Z1328,Z1328⟩,⟨(R u109 Z2314 109),Z6432,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,Z7494,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z554 91),(R Z4620 u102 102),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1503 29),(R Z5599 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2492 49),Z6660,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3491,(R Z7776 u99 99),Z3491,Z3491⟩⟩,⟨⟨Z930,(R Z4855 u8 8),Z930,Z930⟩,⟨(R Z1763 u102 102),Z5978,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2649 u60 60),(R Z7009 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3765,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z936,(R Z4864 u8 8),Z936,Z936⟩,⟨Z1818,(R Z5996 u99 99),Z1818,Z1818⟩,⟨(R Z2654 u60 60),Z7017,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z164 u8 8),(R (R (R Z4040 u8 8) u60 60) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1127,Z5211,Z1127,Z1127⟩,⟨(R u109 Z2110 109),(R Z6258 u99 99),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u24 Z2856 24),(R (R Z7413 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z343,(R Z4335 u102 102),Z343,Z343⟩,⟨Z1349,(R Z5386 u102 102),Z1349,Z1349⟩,⟨(R u109 Z2319 109),Z6496,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3272,Z7515,Z3272,Z3272⟩⟩,⟨⟨(R u76 Z599 76),Z4671,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1508 29),Z5613,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2499 49),Z6680,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3500,(R Z7798 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z995 24),Z5060,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1834,Z6040,Z1834,Z1834⟩,⟨(R u113 Z2714 113),Z7088,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z185 76),Z4167,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u24 Z1155 24),(R Z5259 u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2182,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2182,Z2182⟩,⟨Z2942,(R (R Z7443 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),Z4406,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1401 91),(R Z5434 u102 102),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2336 45),Z6546,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,(R Z7589 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4720,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2519 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,Z5092,Z1019,Z1019⟩,⟨(R u45 Z1880 45),Z6080,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z7298 u16 16) u80 80) u99 99),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z264,(R Z4219 u102 102),Z264,Z264⟩,⟨(R u24 Z1210 24),(R (R Z5307 u60 60) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2236 u99 99),Z6350,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3020 u60 60),(R (R (R Z7459 u16 16) u80 80) u99 99),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4542 u60 60) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u91 Z1444 91),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2411 109),(R Z6586 u99 99),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3357,(R Z7711 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z750,(R Z4783 u8 8),Z750,Z750⟩,⟨(R Z1654 u88 88),(R (R Z5787 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2552 113),(R Z6853 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3986 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1050 29),(R Z5161 u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1950,Z6178,Z1950,Z1950⟩,⟨(R u103 Z2827 103),(R Z7370 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z299 u102 102),Z4276,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u93 Z1299 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u76 Z2277 76),Z6406,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7477 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R (R Z537 u12 12) u27 27),Z4587,(R (R Z537 u12 12) u27 27),(R (R Z537 u12 12) u27 27)⟩,⟨(R u93 Z1491 93),(R Z5554 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2460 u16 16),(R Z6622 u104 104),(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3452,Z7749,Z3452,Z3452⟩⟩,⟨⟨Z905,(R Z4812 u8 8),Z905,Z905⟩,⟨Z1733,(R (R Z5861 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u49 Z2589 49),(R (R Z6945 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z967 91),(R (R Z4872 u8 8) u102 102),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1822,Z6006,Z1822,Z1822⟩,⟨Z2667,(R (R Z7071 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u76 Z172 76),Z4124,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1140,(R (R Z5219 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2150,(R (R Z6294 u16 16) u80 80),Z2150,Z2150⟩,⟨Z2867,(R (R Z7418 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z347,Z4354,Z347,Z347⟩,⟨Z1354,(R (R Z5405 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u109 Z2323 109),Z6508,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 Z3279 62),Z7528,(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4684 u60 60) u124 124),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1528 93),(R Z5621 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6724,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,(R Z7802 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z5066,Z999,Z999⟩,⟨Z1838,Z6050,Z1838,Z1838⟩,⟨(R u62 Z2748 62),(R (R Z7192 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z194,(R (R Z4178 u60 60) u124 124),Z194,Z194⟩,⟨Z1192,(R (R Z5265 u60 60) u124 124),Z1192,Z1192⟩,⟨Z2186,(R (R Z6326 u16 16) u80 80),Z2186,Z2186⟩,⟨(R Z2970 u60 60),(R (R Z7447 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z466,(R (R Z4412 u60 60) u124 124),Z466,Z466⟩,⟨(R u91 Z1408 91),(R Z5455 u102 102),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2356 109),Z6558,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,Z7622,Z3323,Z3323⟩⟩,⟨⟨(R Z694 u16 16),(R Z4752 u8 8),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5744 u60 60) u124 124),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2524 49),Z6817,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1029,(R (R Z5099 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1927,Z6088,Z1927,Z1927⟩,⟨Z2796,(R (R Z7305 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z275,Z4234,Z275,Z275⟩,⟨(R u24 Z1219 24),Z5316,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2240 u99 99),Z6362,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z3024 u27 27) u60 60),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4552,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1451 76),Z5495,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2421 109),(R Z6594 u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3375,(R Z7734 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R Z774 u80 80),(R Z4789 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5807 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z6859 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4011 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6194,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2835,Z7386,Z2835,Z2835⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4294,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1315,(R (R Z5349 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u76 Z2286 76),(R Z6414 u99 99),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3234 u61 61),(R (R Z7482 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4602 u102 102),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1495 93),Z5573,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2482 u104 104),Z6636,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3458,(R (R Z7769 u99 99) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z921,(R Z4822 u8 8),Z921,Z921⟩,⟨Z1737,Z5954,Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R Z6992 u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3797,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),(R Z4888 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1826,Z6014,Z1826,Z1826⟩,⟨(R Z2676 u124 124),(R (R Z7076 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u76 Z176 76),Z4136,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1145 u88 88),Z5228,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2157,(R (R Z6306 u16 16) u80 80),Z2157,Z2157⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7422 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4359 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1358,Z5411,Z1358,Z1358⟩,⟨(R u109 Z2328 109),Z6524,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3299,Z7546,Z3299,Z3299⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4696,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3555,(R Z7812 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3852,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,Z5073,Z1003,Z1003⟩,⟨Z1859,Z6062,Z1859,Z1859⟩,⟨(R u62 Z2752 62),(R (R Z7196 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u65 Z226 65),Z4187,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5282 u60 60) u102 102) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2197,(R (R Z6334 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7451 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4459 u60 60) u124 124),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u91 Z1412 91),(R (R Z5461 u60 60) u124 124),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2383 45),(R (R Z6570 u99 99) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3331,Z7694,Z3331,Z3331⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4759 u8 8) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1594 93),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),Z6841,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1036 u88 88),(R Z5118 u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1937,Z6096,Z1937,Z1937⟩,⟨(R Z2810 u39 39),Z7314,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z285,(R (R Z4243 u60 60) u124 124),Z285,Z285⟩,⟨(R u29 Z1260 29),Z5321,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2244,Z6376,Z2244,Z2244⟩,⟨(R u91 Z3043 91),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u91 Z3043 91),(R u91 Z3043 91)⟩⟩,⟨⟨Z504,Z4563,Z504,Z504⟩,⟨(R (R u29 Z1483 29) u61 61),Z5502,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2435,(R Z6604 u104 104),Z2435,Z2435⟩,⟨Z3412,(R Z7741 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4798 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5813 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z6873,Z2575,Z2575⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4023 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5193,Z1095,Z1095⟩,⟨Z2042,Z6210,Z2042,Z2042⟩,⟨Z2846,(R (R (R Z7402 u16 16) u80 80) u99 99),Z2846,Z2846⟩⟩,⟨⟨Z332,Z4310,Z332,Z332⟩,⟨Z1322,Z5375,Z1322,Z1322⟩,⟨(R u45 Z2303 45),Z6426,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3258,(R (R Z7488 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u76 Z547 76),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1500,Z5580,Z1500,Z1500⟩,⟨(R (R Z2486 u80 80) u104 104),Z6654,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3467,(R (R Z7773 u99 99) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z926,(R (R (R Z4835 u8 8) u60 60) u124 124),Z926,Z926⟩,⟨(R Z1760 u102 102),(R (R Z5972 u16 16) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2616 113),(R Z7002 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z990 24),(R Z4900 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1830,Z6032,Z1830,Z1830⟩,⟨(R Z2680 u124 124),(R (R Z7080 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u76 Z181 76),Z4152,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1149 24),Z5234,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2171,(R (R Z6312 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u49 Z2895 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4378,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1391 91),(R Z5422 u102 102),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6538 u104 104),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7556,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4708,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1557 29),Z5712,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1007 24),Z5084,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6070 u104 104),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2773,(R Z7240 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z244,Z4200,Z244,Z244⟩,⟨(R u24 Z1203 24),(R (R Z5300 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2209,(R (R Z6342 u16 16) u80 80),Z2209,Z2209⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R (R Z7455 u16 16) u80 80) u99 99),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u76 Z489 76),Z4534,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5474 u102 102),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 Z2395 45),(R Z6578 u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3351,(R Z7705 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z722,(R Z4768 u8 8),Z722,Z722⟩,⟨(R Z1629 u16 16),Z5775,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2532 49),(R (R Z6848 u99 99) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3645⟩⟩,⟨⟨⟨Z88,(R Z3979 u8 8),Z88,Z88⟩,⟨(R Z1040 u88 88),Z5143,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1946,(R Z6134 u99 99),Z1946,Z1946⟩,⟨Z2820,Z7351,Z2820,Z2820⟩⟩,⟨⟨(R Z295 u102 102),Z4254,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1286 93),Z5326,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2269,Z6384,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7472 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z525,Z4576,Z525,Z525⟩,⟨(R u93 Z1487 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2456,(R Z6612 u104 104),Z2456,Z2456⟩,⟨Z3424,(R Z7745 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4803 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R (R Z5847 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2579 49),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3708⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4036 u8 8),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u24 Z1108 24),Z5203,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6228,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2852,(R (R Z7406 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u103 Z336 103),Z4330,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1335,(R (R Z5379 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u109 Z2315 109),Z6434,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3264,Z7495,Z3264,Z3264⟩⟩,⟨⟨(R u91 Z555 91),Z4659,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5605 u60 60) u124 124),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2493 49),Z6662,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3493,(R Z7779 u99 99),Z3493,Z3493⟩⟩,⟨⟨Z931,(R (R (R Z4856 u8 8) u60 60) u124 124),Z931,Z931⟩,⟨(R Z1786 u39 39),Z5980,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2650 u60 60),(R Z7010 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29222 ok29222)
