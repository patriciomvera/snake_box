import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s23725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952334995552) (lf 57349) (lf 57349)) (node (lf 64324987297813) (lf 1080980466318344268) (lf 64324987297813) (lf 64324987297813)) (node (lf 2072797) (lf 1153030367398641702) (lf 2072797) (lf 2072797)) (lf 3195139)) (node (node (lf 1188989885118226436) (lf 6443073552) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8389107757) (lf 9002947931467330224136) (lf 8389107757) (lf 8389107757)) (node (lf 16577847527) (lf 8781587028970692018232) (lf 16577847527) (lf 16577847527)) (lf 3195205)) (node (node (lf 157234323701774) (lf 1135001672419639340) (lf 157234323701774) (lf 157234323701774)) (node (lf 57730333745223) (lf 7231952417295469838350) (lf 57730333745223) (lf 57730333745223)) (node (lf 1974511) (lf 140753863868504) (lf 1974511) (lf 1974511)) (lf 3473789)) (node (node (lf 15772016811) (lf 1117009267900710964) (lf 15772016811) (lf 15772016811)) (node (lf 14430150867) (lf 140749300744214) (lf 14430150867) (lf 14430150867)) (lf 9298276040563618382004) (lf 100062001127478))) (node (node (node (lf 1204363) (lf 900814488306286608) (lf 1204363) (lf 1204363)) (node (lf 93694038668630720082395158) (lf 9298239993616737894484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876163) (lf 1062950678941237304) (lf 1876163) (lf 1876163)) (lf 3375377)) (node (node (lf 42334217707533) (lf 136355548889104) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564847) (lf 1153022669072302092) (lf 1564847) (lf 1564847)) (node (lf 15638257865) (lf 8781541999571487998020) (lf 15638257865) (lf 15638257865)) (lf 3359063)) (node (node (lf 12148121765) (lf 900815587818078254) (lf 12148121765) (lf 12148121765)) (node (lf 128107132035271) (lf 8781587005880947834894) (lf 128107132035271) (lf 128107132035271)) (lf 132507192074417) (lf 116561319460880)) (node (node (lf 130304007577765) (lf 1080963973643862070) (lf 130304007577765) (lf 130304007577765)) (node (lf 134704470319301) (lf 140747555405846) (lf 134704470319301) (lf 134704470319301)) (lf 16577880279) (lf 6442999872))) (node (node (node (lf 11074117765) (lf 1080959575597105168) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651826838) (lf 792711608869699592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 114361021169744) (lf 7047258149) (lf 7047258149)) (lf 3260709)) (node (node (lf 1225023080250851340) (lf 9297969755648862617644) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1613893) (lf 6051207674188580175886) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 9076861041537218084932) (lf 15906726059) (lf 15906726059)) (lf 3473761)) (node (node (lf 100617059360903) (lf 1135002771931103278) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344237589254090412032012) (lf 17181310996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8892402629997261095088) (lf 107213927219244)) (node (node (lf 105015240155303) (lf 109957605818432) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804116164807) (lf 891802892078989348) (lf 135804116164807) (lf 135804116164807)) (lf 1153058410315186360) (lf 1135017065582231619))) (node (node (node (lf 10134560903) (lf 1135007169977434128) (lf 10134560903) (lf 10134560903)) (node (lf 1007677) (lf 9002839845076273135624) (lf 1007677) (lf 1007677)) (node (lf 9003074085041038983332) (lf 140753327489132) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359031)) (node (node (lf 10256777044238822162438) (lf 1117002670293975084) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12027736550504384708614) (lf 7305658328797149446158) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127590573) (lf 1071971067906162768) (lf 139104127590573) (lf 139104127590573)) (lf 3285391)) (node (node (lf 12416589961) (lf 8855256909476329340980) (lf 12416589961) (lf 12416589961)) (node (lf 130855844003982) (lf 140751447654420) (lf 130855844003982) (lf 130855844003982)) (lf 136905641320629) (lf 900818892459933748)) (node (node (lf 16174686381) (lf 1135024762163740736) (lf 16174686381) (lf 16174686381)) (node (lf 761931) (lf 936845490657034278) (lf 761931) (lf 761931)) (lf 17249001711) (lf 116559172075604)))) (node (node (node (node (lf 286727) (lf 16643784771) (lf 286727) (lf 286727)) (node (lf 846777897163571364) (lf 1080981565829988428) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 193520556802128) (lf 8781587019075087368230) (lf 193520556802128) (lf 193520556802128)) (lf 3449251)) (node (node (lf 13490004101) (lf 963886874261880848) (lf 13490004101) (lf 13490004101)) (node (lf 1548461) (lf 1062924286098604040) (lf 1548461) (lf 1548461)) (node (lf 15503777959) (lf 1098979471933505592) (lf 15503777959) (lf 15503777959)) (lf 3162439)) (node (node (lf 157234323701774) (lf 810743595539005486) (lf 157234323701774) (lf 157234323701774)) (node (lf 57729796874309) (lf 882783598196326414) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943791) (lf 9076897092324469669996) (lf 16040943791) (lf 16040943791)) (lf 117660831105059)) (node (node (lf 59926403964965) (lf 9298239976024551850036) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430134419) (lf 882787996242837526) (lf 14430134419) (lf 14430134419)) (lf 1684411689229664342) (lf 136351656992822))) (node (node (node (lf 7158066364012550996100) (lf 94564442800144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101717107859607) (lf 1135024762163822678) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892547) (lf 891820490170613828) (lf 1892547) (lf 1892547)) (lf 3195157)) (node (node (lf 94567463469188) (lf 6715398563727063498796) (lf 94567463469188) (lf 94567463469188)) (node (lf 175926223028284) (lf 936825694213242892) (lf 175926223028284) (lf 175926223028284)) (node (lf 16712016101) (lf 936856480538820676) (lf 16712016101) (lf 16712016101)) (lf 3211609)) (node (node (lf 15369412773) (lf 95663954591790) (lf 15369412773) (lf 15369412773)) (node (lf 936859236700815496) (lf 1153051256509267982) (lf 936859236700815496) (lf 936859236700815496)) (lf 141303419347177) (lf 13087014928)) (node (node (lf 6936768500368374268044) (lf 8855392018564662329398) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134155184283858) (lf 891809494249029668) (lf 134155184283858) (lf 134155184283858)) (lf 16577650871) (lf 16644333632))) (node (node (node (lf 1105927) (lf 98961147199504) (lf 1105927) (lf 1105927)) (node (lf 171527639580724) (lf 7305649318299359805448) (lf 171527639580724) (lf 171527639580724)) (node (lf 7852564517) (lf 1098992670099800144) (lf 7852564517) (lf 7852564517)) (lf 3227943)) (node (node (lf 1543675923) (lf 8855256905078282829868) (lf 1543675923) (lf 1543675923)) (node (lf 97926681079912863791333380) (lf 7305586271203111387150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 8781587036667273412678) (lf 1941613) (lf 1941613)) (lf 3162467)) (node (node (lf 11879637157) (lf 9298113871936450363438) (lf 11879637157) (lf 11879637157)) (node (lf 14027415751) (lf 891820483057057812) (lf 14027415751) (lf 14027415751)) (lf 16577896691) (lf 810743601377476654)) (node (node (lf 131403519221903) (lf 6443073600) (lf 131403519221903) (lf 131403519221903)) (node (lf 118211594469526) (lf 936838888352776228) (lf 118211594469526) (lf 118211594469526)) (lf 14020088513050675347548) (lf 117660831105100))) (node (node (node (lf 11208351879) (lf 117653516058640) (lf 11208351879) (lf 11208351879)) (node (lf 1564861) (lf 882780299661443080) (lf 1564861) (lf 1564861)) (node (lf 7047274567) (lf 7305793459875714990136) (lf 7047274567) (lf 7047274567)) (lf 3277113)) (node (node (lf 14429642887) (lf 1080958476085723180) (lf 14429642887) (lf 14429642887)) (node (lf 118210990497927) (lf 8781397854696597929998) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135039063399415980) (lf 8707908152260916215888) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3195253)) (node (node (lf 828759099600830600) (lf 98962489475124) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 53331750395977) (lf 140753863868436) (lf 53331750395977) (lf 53331750395977)) (lf 139104933028069) (lf 98966986031156)) (node (node (lf 12282405043) (lf 136355548889152) (lf 12282405043) (lf 12282405043)) (node (lf 1810635) (lf 7305739406784581795878) (lf 1810635) (lf 1810635)) (lf 17181884654) (lf 136353669611587)))) (node (node (node (node (lf 1138821) (lf 138551552344160) (lf 1138821) (lf 1138821)) (node (lf 1098981675319574692) (lf 16643784780) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 827459) (lf 1044926379995103270) (lf 827459) (lf 827459)) (lf 3178761)) (node (node (lf 9597722763) (lf 1135023662652096528) (lf 9597722763) (lf 9597722763)) (node (lf 4362592311) (lf 9003056017858387312648) (lf 4362592311) (lf 4362592311)) (node (lf 13282160193960349040712) (lf 9076861034940148318264) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342663)) (node (node (lf 1368227) (lf 9297969756748374245422) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 891790797451083790) (lf 57729259970569) (lf 57729259970569)) (lf 1958063) (lf 100066497314832)) (node (node (lf 11068532857727317475340) (lf 1080963973643763766) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 64327135158341) (lf 8560181045397803286550) (lf 64327135158341) (lf 64327135158341)) (lf 136905775538391) (lf 109964249595968))) (node (node (node (lf 2483101701) (lf 810743593928343568) (lf 2483101701) (lf 2483101701)) (node (lf 135801968418967) (lf 138555109113952) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925283) (lf 1062957276011003972) (lf 1925283) (lf 1925283)) (lf 3359007)) (node (node (lf 3154255887) (lf 7895990184446622285868) (lf 3154255887) (lf 3154255887)) (node (lf 565315) (lf 9076861010750892507148) (lf 565315) (lf 565315)) (node (lf 16175145161) (lf 1153035866970128452) (lf 16175145161) (lf 16175145161)) (lf 3359067)) (node (node (lf 1368103) (lf 900815588086579246) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 891802890870751252) (lf 1663051) (lf 1663051)) (lf 141303419347121) (lf 16643547152)) (node (node (lf 1433647) (lf 136351656443958) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 140749300858916) (lf 65426915254343) (lf 65426915254343)) (lf 136905775554745) (lf 138546787147840))) (node (node (node (lf 4764803079) (lf 1135006070465789968) (lf 4764803079) (lf 4764803079)) (node (lf 16711622839) (lf 882802293115224072) (lf 16711622839) (lf 16711622839)) (node (lf 15638241477) (lf 129754184122456) (lf 15638241477) (lf 15638241477)) (lf 3375405)) (node (node (lf 115460667523219) (lf 954857684640202796) (lf 115460667523219) (lf 115460667523219)) (node (lf 954873085387358340) (lf 1153003977508569102) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68726792233005) (lf 1071965570348023878) (lf 68726792233005) (lf 68726792233005)) (lf 3211625)) (node (node (lf 11879637129) (lf 1080959575597514798) (lf 11879637129) (lf 11879637129)) (node (lf 14027382927) (lf 936857579513495572) (lf 14027382927) (lf 14027382927)) (lf 16577880243) (lf 95668451147822)) (node (node (lf 8781505959783715651750) (lf 963886874261880896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348821) (lf 9002947946860493013028) (lf 53332287348821) (lf 53332287348821)) (lf 114852565098911132447113276) (lf 131952334995532))) (node (node (node (lf 13356032135) (lf 138546787123216) (lf 13356032135) (lf 13356032135)) (node (lf 1564843) (lf 1153029265873731592) (lf 1564843) (lf 1564843)) (node (lf 7449927719) (lf 7674737348549831868472) (lf 7449927719) (lf 7449927719)) (lf 3350935)) (node (node (lf 1515671) (lf 8855392013067104190508) (lf 1515671) (lf 1515671)) (node (lf 1646665) (lf 891809492772634638) (lf 1646665) (lf 1646665)) (node (lf 1648379043718709350) (lf 9076861048134287851600) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 3277175)) (node (node (lf 1044936280432230536) (lf 900818887963639860) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 62127843418129) (lf 792724803948953622) (lf 62127843418129) (lf 62127843418129)) (lf 136905641205941) (lf 136351522775092)) (node (node (lf 16308953267) (lf 1080973869248512072) (lf 16308953267) (lf 16308953267)) (node (lf 6510321749) (lf 7674728331454972461094) (lf 6510321749) (lf 6510321749)) (lf 16510730430) (lf 117658683703382)))) (node (node (node (node (lf 1138823) (lf 138555109695612) (lf 1138823) (lf 1138823)) (node (lf 31339772698647) (lf 138555109113932) (lf 31339772698647) (lf 31339772698647)) (node (lf 106994141370981130044981282) (lf 891813893100847160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 13624270987) (lf 1135024762163740688) (lf 13624270987) (lf 13624270987)) (node (lf 516151) (lf 7674584201973245181964) (lf 516151) (lf 516151)) (node (lf 136905372803303) (lf 7674737355146901635140) (lf 136905372803303) (lf 136905372803303)) (lf 3490125)) (node (node (lf 10773132750418740527108) (lf 819750796135940142) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745161) (lf 9076689875064563744782) (lf 57730333745161) (lf 57730333745161)) (lf 13577312605488510992464) (lf 13086752784)) (node (node (lf 130304007577771) (lf 900819987475267638) (lf 130304007577771) (lf 130304007577771)) (node (lf 64327403610133) (lf 8560226081394077073430) (lf 64327403610133) (lf 64327403610133)) (lf 16712130743) (lf 116561319460928))) (node (node (node (lf 4630683653) (lf 95662612267024) (lf 4630683653) (lf 4630683653)) (node (lf 7010591510958326464662) (lf 140749837393976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 1044943977013116998) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 95667109314694) (lf 810742495222071340) (lf 95667109314694) (lf 95667109314694)) (node (lf 1614019) (lf 96766552866830) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 1098986069003272260) (lf 7315742795) (lf 7315742795)) (lf 3539291)) (node (node (lf 12282355879) (lf 963865983540887598) (lf 12282355879) (lf 12282355879)) (node (lf 59928820162635) (lf 101166881374228) (lf 59928820162635) (lf 59928820162635)) (lf 132506789224625) (lf 819749701120606252)) (node (node (lf 11142328850567594852390) (lf 1135043457754038326) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104419557713788998) (lf 7674728330355460833316) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 136905641238713) (lf 109957605818435))) (node (node (node (lf 2617434119) (lf 954863182198259728) (lf 2617434119) (lf 2617434119)) (node (lf 16711622837) (lf 1098975075229401096) (lf 16711622837) (lf 16711622837)) (node (lf 15906676901) (lf 1062977067220303976) (lf 15906676901) (lf 15906676901)) (lf 3408175)) (node (node (lf 1237015) (lf 136350985093164) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 7674584203072756809742) (lf 1630279) (lf 1630279)) (node (lf 139104127639725) (lf 1153049061244076102) (lf 139104127639725) (lf 139104127639725)) (lf 3342697)) (node (node (lf 12416589989) (lf 9298239972726016966702) (lf 12416589989) (lf 12416589989)) (node (lf 16040681615) (lf 140750776483860) (lf 16040681615) (lf 16040681615)) (lf 68727329169461) (lf 136352529498158)) (node (node (lf 8781505959233624260750) (lf 1135023662652096576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691792317210438565960) (lf 140748494929956) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1153060609204256956) (lf 138549404860492))) (node (node (node (lf 1188959098322862084) (lf 136352864206864) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4362575917) (lf 8707754990291166740488) (lf 4362575917) (lf 4362575917)) (node (lf 16040927463) (lf 1153030368606601272) (lf 16040927463) (lf 16040927463)) (lf 3473729)) (node (node (lf 1548429) (lf 1117010366875484204) (lf 1548429) (lf 1548429)) (node (lf 40136939708425) (lf 1062946278613024782) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090799) (lf 1062977062656868440) (lf 132507192090799) (lf 132507192090799)) (lf 3219847)) (node (node (lf 11745468587) (lf 1080962874132234292) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192721) (lf 891809493309505558) (lf 62128917192721) (lf 62128917192721)) (lf 139104664330421) (lf 100060658950198)) (node (node (lf 64324987412517) (lf 136352864403528) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369941) (lf 891803991590617126) (lf 8389369941) (lf 8389369941)) (lf 141304224751857) (lf 136353803845699))))) (node (node (node (node (node (lf 155653) (lf 131948912312387) (lf 155653) (lf 155653)) (node (lf 93091568025198314593337380) (lf 136353669611596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1585320401323098192) (lf 936839987864404006) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3219847)) (node (node (lf 1122439) (lf 131948912148496) (lf 1122439) (lf 1122439)) (node (lf 12685058221) (lf 9076734907762302648328) (lf 12685058221) (lf 12685058221)) (node (lf 16040911015) (lf 9002947957855609290808) (lf 16040911015) (lf 16040911015)) (lf 3260741)) (node (node (lf 19193315342) (lf 1117024660526858284) (lf 19193315342) (lf 19193315342)) (node (lf 48933166964745) (lf 7305739393590442262542) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194287) (lf 9076861061328427384936) (lf 16175194287) (lf 16175194287)) (lf 3506557)) (node (node (lf 8633859947400709554314) (lf 1080962874132398132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309199059) (lf 7674674279463350894614) (lf 16309199059) (lf 16309199059)) (lf 9150688575524852891828) (lf 107214598307894))) (node (node (node (lf 1335435) (lf 94563100622864) (lf 1335435) (lf 1335435)) (node (lf 93696104730989123407855654) (lf 1135043459767304276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876131) (lf 1098979475960266808) (lf 1876131) (lf 1876131)) (lf 3408145)) (node (node (lf 9887652990688889487364) (lf 1135039055815114768) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1441187619047702584) (lf 7305793435686459179020) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136905372803301) (lf 9002902928456405270596) (lf 136905372803301) (lf 136905372803301)) (lf 3424599)) (node (node (lf 11611185285) (lf 95662612414510) (lf 11611185285) (lf 11611185285)) (node (lf 128106595147913) (lf 9076734911060837531662) (lf 128106595147913) (lf 128106595147913)) (lf 141303419363537) (lf 117660831105040)) (node (node (lf 130304812916909) (lf 136351656280118) (lf 130304812916909) (lf 130304812916909)) (node (lf 134705007206597) (lf 9076861016248450646038) (lf 134705007206597) (lf 134705007206597)) (lf 16577880247) (lf 13087014976))) (node (node (node (lf 13221601413) (lf 136351119163408) (lf 13221601413) (lf 13221601413)) (node (lf 9076653868811560468630) (lf 1152999579059339272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693637) (lf 1044949474571255888) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 1225023080250851336) (lf 819749694476828716) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 46734412161093) (lf 6124994650483552600078) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943819) (lf 1153055658179723332) (lf 16040943819) (lf 16040943819)) (lf 3490145)) (node (node (lf 127005875364007) (lf 954858784957300782) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827885064449117683724) (lf 936849882931986452) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9445818463007429755056) (lf 136350985904172)) (node (node (lf 97318524477583) (lf 136352864206912) (lf 97318524477583) (lf 97318524477583)) (node (lf 118211661586583) (lf 8560181053094384680996) (lf 118211661586583) (lf 118211661586583)) (lf 1153058410180968632) (lf 1135017070347386952))) (node (node (node (lf 11208302727) (lf 109955995140112) (lf 11208302727) (lf 11208302727)) (node (lf 516139) (lf 1153022668803866632) (lf 516139) (lf 516139)) (node (lf 1892455) (lf 140753461706862) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 12282159251) (lf 954857684640301100) (lf 12282159251) (lf 12282159251)) (node (lf 14430052551) (lf 7674593210272011567118) (lf 14430052551) (lf 14430052551)) (node (lf 1135039063399416036) (lf 1098992666073038928) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408241)) (node (node (lf 15637881009) (lf 9297978767246163886132) (lf 15637881009) (lf 15637881009)) (node (lf 130855843971214) (lf 129749620555796) (lf 130855843971214) (lf 130855843971214)) (lf 139104664576213) (lf 900827139937992756)) (node (node (lf 131953275027628) (lf 131948912312384) (lf 131953275027628) (lf 131953275027628)) (node (lf 680011) (lf 96768164036646) (lf 680011) (lf 680011)) (lf 17249001663) (lf 116554675683395)))) (node (node (node (node (lf 548871) (lf 16644595808) (lf 548871) (lf 548871)) (node (lf 9002857885867424759972) (lf 136353803845708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 193520556769360) (lf 9002947947960004640806) (lf 193520556769360) (lf 193520556769360)) (lf 3482023)) (node (node (lf 1646729) (lf 116554675683344) (lf 1646729) (lf 1646729)) (node (lf 16980091053) (lf 1098953083654438920) (lf 16980091053) (lf 16980091053)) (node (lf 1908841) (lf 140749837107256) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 303139) (lf 810743596881182766) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 8560172033800502018062) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943791) (lf 1153056760375722092) (lf 16040943791) (lf 16040943791)) (lf 94568939094032)) (node (node (lf 59926403915789) (lf 100060658925622) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929188018558074372242) (lf 1153029266813255702) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1684411689229664310) (lf 136351656206390))) (node (node (node (lf 1089541) (lf 1080958476085461008) (lf 1089541) (lf 1089541)) (node (lf 135802102669479) (lf 9298239994716249522262) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892515) (lf 936856486444400708) (lf 1892515) (lf 1892515)) (lf 3277077)) (node (node (lf 1171471) (lf 783720897457799212) (lf 1171471) (lf 1171471)) (node (lf 175926223028280) (lf 9076734909961325903884) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241481) (lf 8560226106682844512324) (lf 15638241481) (lf 15638241481)) (lf 3277145)) (node (node (lf 99517413499013) (lf 1080959575597252654) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044945627757707400) (lf 1153052356020912142) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507057856721) (lf 131952334995472)) (node (node (lf 8707709976289488486564) (lf 1117009268034928694) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134155184283844) (lf 936845490522816548) (lf 134155184283844) (lf 134155184283844)) (lf 9150697582724241866934) (lf 16643547200))) (node (node (node (lf 1006706695) (lf 98962489376784) (lf 1006706695) (lf 1006706695)) (node (lf 12416639157) (lf 7674584199774221926408) (lf 12416639157) (lf 12416639157)) (node (lf 6778560549) (lf 1107999869354557520) (lf 6778560549) (lf 6778560549)) (lf 3260711)) (node (node (lf 12013723795) (lf 1116992774689177644) (lf 12013723795) (lf 12013723795)) (node (lf 97926681115941660810297348) (lf 7674521152677973508110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930637) (lf 9076734941847163109446) (lf 68727060930637) (lf 68727060930637)) (lf 3195235)) (node (node (lf 11208532105) (lf 963865984212058158) (lf 11208532105) (lf 11208532105)) (node (lf 16040730827) (lf 936856480001851412) (lf 16040730827) (lf 16040730827)) (lf 16443662547) (lf 95668450885678)) (node (node (lf 96218744414351) (lf 131948912148544) (lf 96218744414351) (lf 96218744414351)) (node (lf 135254360342678) (lf 8560226089090658467876) (lf 135254360342678) (lf 135254360342678)) (lf 14020088513050675347516) (lf 10939531340))) (node (node (node (lf 13355835527) (lf 6442975248) (lf 13355835527) (lf 13355835527)) (node (lf 1548467) (lf 8560172030501967134728) (lf 1548467) (lf 1548467)) (node (lf 7047274535) (lf 882806687940509752) (lf 7047274535) (lf 7047274535)) (lf 3309881)) (node (node (lf 14429905047) (lf 136350985191468) (lf 14429905047) (lf 14429905047)) (node (lf 15503909063) (lf 1153012773601722382) (lf 15503909063) (lf 15503909063)) (node (lf 1135037413930598572) (lf 8781695128555888640080) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3277173)) (node (node (lf 1044936280432230564) (lf 1080962874132135988) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535388905489) (lf 792723704437309462) (lf 44535388905489) (lf 44535388905489)) (lf 139104933028053) (lf 98962489499700)) (node (node (lf 12148170899) (lf 1135039055815114816) (lf 12148170899) (lf 12148170899)) (node (lf 1728715) (lf 7674674288259443916838) (lf 1728715) (lf 1728715)) (lf 140753999085758) (lf 136353670520916)))) (node (node (node (node (lf 1204357) (lf 136355548889155) (lf 1204357) (lf 1204357)) (node (lf 1098981675520925860) (lf 138546787385420) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 827427) (lf 140748629147686) (lf 827427) (lf 827427)) (lf 3211529)) (node (node (lf 11476770955) (lf 117654187327504) (lf 11476770955) (lf 11476770955)) (node (lf 4362592303) (lf 9076861008551869251592) (lf 4362592303) (lf 4362592303)) (node (lf 1621353597059760200) (lf 1153051259327840312) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3293515)) (node (node (lf 1400995) (lf 819750793988456494) (lf 1400995) (lf 1400995)) (node (lf 57730333810761) (lf 8560181040999756775438) (lf 57730333810761) (lf 57730333810761)) (lf 1974385) (lf 100060054863888)) (node (node (lf 11068532865973856059404) (lf 136351656181814) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51133264076821) (lf 8707754997987748134934) (lf 51133264076821) (lf 51133264076821)) (lf 136905775538359) (lf 10939367488))) (node (node (node (lf 4630585349) (lf 819750793317302288) (lf 4630585349) (lf 4630585349)) (node (lf 105015642742935) (lf 1135043461646352496) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990851) (lf 140750643134532) (lf 1990851) (lf 1990851)) (lf 3408159)) (node (node (lf 9961448974183116652550) (lf 783720899605282860) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 581699) (lf 1153051256375050252) (lf 581699) (lf 581699)) (node (lf 16712016073) (lf 1044942872669519940) (lf 16712016073) (lf 16712016073)) (lf 3391835)) (node (node (lf 10846928735012479320070) (lf 7822320302841473335342) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328511995280900106) (lf 936838887815544852) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 132507057660081) (lf 138549404860432)) (node (node (lf 25841409253391) (lf 1135007169977778230) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106488855) (lf 7674674287159932289060) (lf 48934106488855) (lf 48934106488855)) (lf 141303956300009) (lf 138551552344128))) (node (node (node (lf 1543626759) (lf 100059853537296) (lf 1543626759) (lf 1543626759)) (node (lf 16711622839) (lf 96766150770696) (lf 16711622839) (lf 16711622839)) (node (lf 15638241445) (lf 130853695766616) (lf 15638241445) (lf 15638241445)) (lf 3391789)) (node (node (lf 1243022085866012676) (lf 963864884029161516) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1026930679425286276) (lf 792723703900438542) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110016824881924623630630956) (lf 1098987168514900038) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3228009)) (node (node (lf 15637815463) (lf 136351119573038) (lf 15637815463) (lf 15637815463)) (node (lf 16040730767) (lf 108857557303316) (lf 16040730767) (lf 16040730767)) (lf 16309182643) (lf 95663954616366)) (node (node (lf 8781442908838841073806) (lf 116554675683392) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106603593) (lf 9076734923155465437220) (lf 48934106603593) (lf 48934106603593)) (lf 141304224719085) (lf 131948912148547))) (node (node (node (lf 7305658333200028598407) (lf 109956263641104) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466539) (lf 7674737322161552801800) (lf 1466539) (lf 1466539)) (node (lf 7986798663) (lf 891813887195267128) (lf 7986798663) (lf 7986798663)) (lf 3375425)) (node (node (lf 12416376969) (lf 1117009267363840044) (lf 12416376969) (lf 12416376969)) (node (lf 44535120453701) (lf 936845489046421518) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503521126143666995246) (lf 9076870055333542608976) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3342711)) (node (node (lf 1044936280432214152) (lf 1117002670830846004) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 62128917192777) (lf 7305658333195195957270) (lf 62128917192777) (lf 62128917192777)) (lf 136905641074869) (lf 136351521988660)) (node (node (lf 16308920467) (lf 136352864239688) (lf 16308920467) (lf 16308920467)) (node (lf 6510321741) (lf 882796792335859750) (lf 6510321741) (lf 6510321741)) (lf 17249050873) (lf 117654187327555)))) (node (node (node (node (lf 1204359) (lf 810742494416699408) (lf 1204359) (lf 1204359)) (node (lf 65424767508519) (lf 1080980466318442580) (lf 65424767508519) (lf 65424767508519)) (node (lf 1892581) (lf 936849889374634040) (lf 1892581) (lf 1892581)) (lf 3195149)) (node (node (lf 909820592747806859) (lf 131948912312336) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 516143) (lf 96766419206156) (lf 516143) (lf 516143)) (node (lf 132506789404873) (lf 891820484265033796) (lf 132506789404873) (lf 132506789404873)) (lf 3539277)) (node (node (lf 10773348923200854310916) (lf 8855256906177794457646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455614661) (lf 1153030365788028942) (lf 114912455614661) (lf 114912455614661)) (lf 1657386792662171728) (lf 109964249595920)) (node (node (lf 95119232770189) (lf 1117002670965063734) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327135043605) (lf 8781587010278994346006) (lf 64327135043605) (lf 64327135043605)) (lf 136905775440087) (lf 117660831105088))) (node (node (node (lf 4630814725) (lf 954858784151683088) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925158) (lf 891820486613844036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315726437) (lf 1062958375522631750) (lf 7315726437) (lf 7315726437)) (lf 3522847)) (node (node (lf 9346855575561) (lf 810742496027377708) (lf 9346855575561) (lf 9346855575561)) (node (lf 1630403) (lf 882783596853755918) (lf 1630403) (lf 1630403)) (node (lf 7449960523) (lf 1107993268392230980) (lf 7449960523) (lf 7449960523)) (lf 3318163)) (node (node (lf 11745419399) (lf 95663954690094) (lf 11745419399) (lf 11745419399)) (node (lf 44535388872717) (lf 108863462883348) (lf 44535388872717) (lf 44535388872717)) (lf 141303419117745) (lf 94568939257900)) (node (node (lf 11142328850567594852366) (lf 109956263641152) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12617969311018801217558) (lf 882795692824231972) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 141303956185273) (lf 109964249792584))) (node (node (node (lf 4764917767) (lf 100062001020944) (lf 4764917767) (lf 4764917767)) (node (lf 2039993) (lf 140749300629512) (lf 2039993) (lf 2039993)) (node (lf 16443547845) (lf 1099005864239333480) (lf 16443547845) (lf 16443547845)) (lf 3457327)) (node (node (lf 3691175955) (lf 1135001672419377196) (lf 3691175955) (lf 3691175955)) (node (lf 12027664485213765386246) (lf 1153011674090078222) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104396091621) (lf 9076861042636729712710) (lf 139104396091621) (lf 139104396091621)) (lf 3178861)) (node (node (lf 11879620745) (lf 1135043457217167406) (lf 11879620745) (lf 11879620745)) (node (lf 16040648847) (lf 1044949469739221012) (lf 16040648847) (lf 16040648847)) (lf 13724904574675183108148) (lf 1135002774548742190)) (node (node (lf 11879702701) (lf 117654187327552) (lf 11879702701) (lf 11879702701)) (node (lf 1549287205854937160) (lf 9076861023945032040484) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 1153060609204125884) (lf 138546787221571))) (node (node (node (lf 9740205138888510980100) (lf 1135017065582231568) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8389140541) (lf 1153030365385375752) (lf 8389140541) (lf 8389140541)) (node (lf 16577798375) (lf 936849883469054008) (lf 16577798375) (lf 16577798375)) (lf 3506497)) (node (node (lf 1810573) (lf 9298122878036193493036) (lf 1810573) (lf 1810573)) (node (lf 48933703852103) (lf 1071953477867782158) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194343) (lf 1099005860212703320) (lf 16175194343) (lf 16175194343)) (lf 3375485)) (node (node (lf 11611234443) (lf 136351522062388) (lf 11611234443) (lf 11611234443)) (node (lf 16174948553) (lf 936845489583292438) (lf 16174948553) (lf 16174948553)) (lf 134705544077493) (lf 954870335600754742)) (node (node (lf 31339638464533) (lf 1135017065582428232) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369933) (lf 8560181054193896308774) (lf 8389369933) (lf 8389369933)) (lf 141304157634800) (lf 136353804738646))))) (node (node (node (node (node (lf 90119) (lf 131954482479200) (lf 90119) (lf 90119)) (node (lf 134702322573477) (lf 1135023662652096588) (lf 134702322573477) (lf 134702322573477)) (node (lf 1585320401323098192) (lf 8560226090190170095654) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3285391)) (node (node (lf 13490004103) (lf 16643620880) (lf 13490004103) (lf 13490004103)) (node (lf 1548469) (lf 1153035862943596552) (lf 1548469) (lf 1548469)) (node (lf 16577781959) (lf 1153035866164822072) (lf 16577781959) (lf 16577781959)) (lf 3293509)) (node (node (lf 19193643030) (lf 1135043457082949676) (lf 19193643030) (lf 19193643030)) (node (lf 57729259986953) (lf 7674674275065304383502) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194287) (lf 1153055660595642472) (lf 16175194287) (lf 16175194287)) (lf 3539325)) (node (node (lf 1417261) (lf 136351522226228) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1153022669743390742) (lf 14295916691) (lf 14295916691)) (lf 9298276040562678857908) (lf 1080963977066709046))) (node (node (node (lf 1597579) (lf 954857684640038928) (lf 1597579) (lf 1597579)) (node (lf 93696104730989123407855638) (lf 1080981565830070358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 1107986675215024184) (lf 1925351) (lf 1925351)) (lf 3457297)) (node (node (lf 11610988683) (lf 138555109113872) (lf 11610988683) (lf 11610988683)) (node (lf 1441187619047702584) (lf 882782498684698636) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16175145189) (lf 9076689904751377694788) (lf 16175145189) (lf 16175145189)) (lf 3539287)) (node (node (lf 15369347237) (lf 954858784151830574) (lf 15369347237) (lf 15369347237)) (node (lf 128107132035269) (lf 1153049057485979662) (lf 128107132035269) (lf 128107132035269)) (lf 141303419363505) (lf 10939531280)) (node (node (lf 130304007577741) (lf 1135007169977614390) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364932) (lf 7305658340891777351716) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577781975) (lf 131952334995520))) (node (node (node (lf 13221798021) (lf 1135002771930857488) (lf 13221798021) (lf 13221798021)) (node (lf 1515577) (lf 1153003977105915912) (lf 1515577) (lf 1515577)) (node (lf 7315693605) (lf 1062963873080770640) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 1225023080250834952) (lf 7822239236948668891180) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 97926681115943860034904130) (lf 792716007318929422) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040943787) (lf 936857580050448454) (lf 16040943787) (lf 16040943787)) (lf 3514795)) (node (node (lf 127005338427527) (lf 8855392014166615818286) (lf 127005338427527) (lf 127005338427527)) (node (lf 100344827939109294114947084) (lf 1098979471933243412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1990771) (lf 1135001675037114412)) (node (node (lf 131403519221927) (lf 116553870311488) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804116066455) (lf 8781541981979301953572) (lf 135804116066455) (lf 135804116066455)) (lf 1024123) (lf 116559171977292))) (node (node (node (lf 13355786375) (lf 5100797968) (lf 13355786375) (lf 13355786375)) (node (lf 417835) (lf 7305793433487435923464) (lf 417835) (lf 417835)) (node (lf 7449944167) (lf 140753864360052) (lf 7449944167) (lf 7449944167)) (lf 3178809)) (node (node (lf 14429642899) (lf 963864884029259820) (lf 14429642899) (lf 14429642899)) (node (lf 15503794375) (lf 747675609374965774) (lf 15503794375) (lf 15503794375)) (node (lf 9298240007368016167084) (lf 1107999865461997648) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3457393)) (node (node (lf 15637815433) (lf 98961147297844) (lf 15637815433) (lf 15637815433)) (node (lf 130855441318030) (lf 17180590100) (lf 130855441318030) (lf 130855441318030)) (lf 139104664576181) (lf 98961147322420)) (node (node (lf 1466419) (lf 16643784768) (lf 1466419) (lf 1466419)) (node (lf 1558312547454173258) (lf 1107982276497424422) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 17248936127) (lf 116561319559252)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138549404860512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1098981675520925874) (lf 1135024762163740748) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 843877) (lf 9076734924254977064998) (lf 843877) (lf 843877)) (lf 3547567)) (node (node (lf 1138699) (lf 1080980466318344208) (lf 1138699) (lf 1138699)) (node (lf 2072765) (lf 1107960283043397640) (lf 2072765) (lf 2072765)) (node (lf 13282160193960349040712) (lf 9003056044246666379320) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260743)) (node (node (lf 319523) (lf 8855247898978539700270) (lf 319523) (lf 319523)) (node (lf 57730333745221) (lf 8781532962685419290638) (lf 57730333745221) (lf 57730333745221)) (lf 1958119) (lf 95668450738192)) (node (node (lf 11068316684945203691532) (lf 954863182198341686) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1744981) (lf 7674737329858134196246) (lf 1744981) (lf 1744981)) (lf 13798700558169410289718) (lf 1135007172595253302))) (node (node (node (lf 872488965) (lf 136350984929296) (lf 872488965) (lf 872488965)) (node (lf 100617327796375) (lf 136355548889184) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990891) (lf 107763951403076) (lf 1990891) (lf 1990891)) (lf 3162391)) (node (node (lf 1140973579) (lf 783720898263105580) (lf 1140973579) (lf 1140973579)) (node (lf 175926223011896) (lf 1044912086343942156) (lf 175926223011896) (lf 175926223011896)) (node (lf 136905372803273) (lf 8707800059272789360708) (lf 136905372803273) (lf 136905372803273)) (lf 3293529)) (node (node (lf 125906229502117) (lf 136351119310894) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747592) (lf 1153056754067488782) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 132507057856689) (lf 131948912074768)) (node (node (lf 8707709976289488486540) (lf 9298113876334496874550) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761367) (lf 96768029818916) (lf 1761367) (lf 1761367)) (lf 141303956300021) (lf 16644595776))) (node (node (node (lf 1543577607) (lf 1080962874132037648) (lf 1543577607) (lf 1543577607)) (node (lf 136901614297269) (lf 1153011673687425032) (lf 136901614297269) (lf 136901614297269)) (node (lf 15906709733) (lf 140751448440912) (lf 15906709733) (lf 15906709733)) (lf 3309863)) (node (node (lf 14161207443) (lf 9297978762848117375020) (lf 14161207443) (lf 14161207443)) (node (lf 125908377215173) (lf 8559964868217642598414) (lf 125908377215173) (lf 125908377215173)) (node (lf 68727060930605) (lf 1153035867104346182) (lf 68727060930605) (lf 68727060930605)) (lf 3309923)) (node (node (lf 15637733541) (lf 1117010367009701934) (lf 15637733541) (lf 15637733541)) (node (lf 14027415695) (lf 107758045659156) (lf 14027415695) (lf 14027415695)) (lf 16443662515) (lf 95668450983982)) (node (node (lf 105015105872015) (lf 16643620928) (lf 105015105872015) (lf 105015105872015)) (node (lf 135254360244374) (lf 8707800041680603316260) (lf 135254360244374) (lf 135254360244374)) (lf 14020088513050675216444) (lf 6443073603))) (node (node (node (lf 11208417415) (lf 131948912050192) (lf 11208417415) (lf 11208417415)) (node (lf 1548459) (lf 9002893888271801679880) (lf 1548459) (lf 1548459)) (node (lf 7986864231) (lf 9002893914660080746552) (lf 7986864231) (lf 7986864231)) (lf 3359035)) (node (node (lf 963870385950048390) (lf 1135001672419475500) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14430036103) (lf 828759097989333006) (lf 14430036103) (lf 14430036103)) (node (lf 1135039063399366828) (lf 9003056057440805912656) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3162487)) (node (node (lf 1044931881714614408) (lf 136351521964084) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 62128917192781) (lf 7305649325995941199894) (lf 62128917192781) (lf 62128917192781)) (lf 139104933028021) (lf 107214464090164)) (node (node (lf 16308936883) (lf 138555109113920) (lf 16308936883) (lf 16308936883)) (node (lf 14765670602) (lf 1153022670817132582) (lf 14765670602) (lf 14765670602)) (lf 17181884606) (lf 1135023662652096579)))) (node (node (node (node (lf 1335429) (lf 1135039055815114819) (lf 1335429) (lf 1335429)) (node (lf 1499191) (lf 136355548889164) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 9076861025044543668262) (lf 942183) (lf 942183)) (lf 3260681)) (node (node (lf 13624254603) (lf 1080981565829988368) (lf 13624254603) (lf 13624254603)) (node (lf 532543) (lf 1153051256106614792) (lf 532543) (lf 532543)) (node (lf 1621357445551800392) (lf 9076897063737167347768) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3391821)) (node (node (lf 1466531) (lf 819750794793762862) (lf 1466531) (lf 1466531)) (node (lf 48933703852041) (lf 8707754993589701623822) (lf 48933703852041) (lf 48933703852041)) (lf 62129856946281) (lf 10939269136)) (node (node (lf 11068532865973856010252) (lf 1135007169977516086) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327403610181) (lf 8781541974282720559126) (lf 64327403610181) (lf 64327403610181)) (lf 16712130791) (lf 5100822592))) (node (node (node (lf 2483134469) (lf 95661806960656) (lf 2483134469) (lf 2483134469)) (node (lf 135802505322663) (lf 74775045799944) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990819) (lf 936857585956028486) (lf 1990819) (lf 1990819)) (lf 3440927)) (node (node (lf 11745222795) (lf 1116988376642601004) (lf 11745222795) (lf 11745222795)) (node (lf 614467) (lf 675618010907705358) (lf 614467) (lf 614467)) (node (lf 9150666052579048063176) (lf 1062957271447437380) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440987)) (node (node (lf 10847144907794593103878) (lf 900815589428756526) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1925323) (lf 891803990382395412) (lf 1925323) (lf 1925323)) (lf 141303419314385) (lf 138546787147792)) (node (node (lf 61026049777679) (lf 1117024661197946934) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254295) (lf 1153022670682914852) (lf 65426915254295) (lf 65426915254295)) (lf 136905775456441) (lf 954873085252239432))) (node (node (node (lf 2617368583) (lf 900819985864507408) (lf 2617368583) (lf 2617368583)) (node (lf 1515701) (lf 1044931879700856840) (lf 1515701) (lf 1515701)) (node (lf 16443613413) (lf 134152230699096) (lf 16443613413) (lf 16443613413)) (lf 3457325)) (node (node (lf 1243039678052057092) (lf 94564442964012) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8412670170696942895236) (lf 7231862345302922264590) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104396091627) (lf 1107994367903858758) (lf 139104396091627) (lf 139104396091627)) (lf 3260777)) (node (node (lf 15637880999) (lf 1135002771931267118) (lf 15637880999) (lf 15637880999)) (node (lf 16040681671) (lf 1044943972181000212) (lf 16040681671) (lf 16040681671)) (lf 1108019665060905138) (lf 107214061436974)) (node (node (lf 8781505959783715651726) (lf 1080980466318344256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287348809) (lf 1153035864822644772) (lf 53332287348809) (lf 53332287348809)) (lf 139104664527037) (lf 16644333644))) (node (node (node (lf 1122313) (lf 963880277192015888) (lf 1122313) (lf 1122313)) (node (lf 104466222563498) (lf 891787498916200456) (lf 104466222563498) (lf 104466222563498)) (node (lf 7986798631) (lf 8560181064089500958776) (lf 7986798631) (lf 7986798631)) (lf 3408193)) (node (node (lf 1515657) (lf 9298113870836938735660) (lf 1515657) (lf 1515657)) (node (lf 48933166964805) (lf 96766553423886) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194347) (lf 1153055658985029712) (lf 16175194347) (lf 16175194347)) (lf 3449251)) (node (node (lf 1400875) (lf 954862082686812212) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 7674593214670058078230) (lf 53331750363153) (lf 53331750363153)) (lf 139104664461525) (lf 1135006073083625524)) (node (node (lf 8929043885775664726162) (lf 1135017065582264392) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389402717) (lf 1153029267886997542) (lf 8389402717) (lf 8389402717)) (lf 17249050865) (lf 117660831187030)))) (node (node (node (node (lf 1335431) (lf 819749693805658128) (lf 1335431) (lf 1335431)) (node (lf 65424767508503) (lf 136353669709908) (lf 65424767508503) (lf 65424767508503)) (node (lf 1925349) (lf 101166881636408) (lf 1925349) (lf 1925349)) (lf 3244301)) (node (node (lf 1155085) (lf 16643784720) (lf 1155085) (lf 1155085)) (node (lf 12819292335) (lf 140749300662284) (lf 12819292335) (lf 12819292335)) (node (lf 136904835915977) (lf 8560181070686570725444) (lf 136904835915977) (lf 136904835915977)) (lf 3391829)) (node (node (lf 10773348927598900822020) (lf 1116992774823395374) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595147973) (lf 936826793724870670) (lf 128106595147973) (lf 128106595147973)) (lf 1657386792527921232) (lf 10939367440)) (node (node (lf 103915728511141) (lf 954863182198439990) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726248130400632900) (lf 1153035863883120662) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905775440055) (lf 6442975267))) (node (node (node (lf 9463472261) (lf 963865983540641808) (lf 9463472261) (lf 9463472261)) (node (lf 9076653869361651925142) (lf 936856482887630916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852597349) (lf 1071965574777389126) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 44531361898505) (lf 810742497369554988) (lf 44531361898505) (lf 44531361898505)) (node (lf 1663171) (lf 891790796242714638) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 140750642413636) (lf 16040960235) (lf 16040960235)) (lf 3375457)) (node (node (lf 15503581351) (lf 1080959575597350958) (lf 15503581351) (lf 15503581351)) (node (lf 59928551661581) (lf 114361021104148) (lf 59928551661581) (lf 59928551661581)) (lf 9445818464107210014928) (lf 107213927055404)) (node (node (lf 97318524510375) (lf 954873077803057216) (lf 97318524510375) (lf 97318524510375)) (node (lf 12618104419557713788950) (lf 1153029267752779812) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1153058410315284664) (lf 1080973874818842696))) (node (node (node (lf 4765048839) (lf 1080963973643681808) (lf 4765048839) (lf 4765048839)) (node (lf 516157) (lf 7231952413996934955016) (lf 516157) (lf 516157)) (node (lf 16443547813) (lf 1099008063262589036) (lf 16443547813) (lf 16443547813)) (lf 3506479)) (node (node (lf 3691175943) (lf 900814488574951468) (lf 3691175943) (lf 3691175943)) (node (lf 12027736542807803314182) (lf 792724803412082702) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057823917) (lf 1044949469739286608) (lf 132507057823917) (lf 132507057823917)) (lf 3162479)) (node (node (lf 15637815461) (lf 819754092523339828) (lf 15637815461) (lf 15637815461)) (node (lf 130855844004038) (lf 1062963868517138452) (lf 130855844004038) (lf 130855844004038)) (lf 139104933028083) (lf 1135002771931029550)) (node (node (lf 132503030849709) (lf 1080981565829988416) (lf 132503030849709) (lf 132503030849709)) (node (lf 1549291054346977352) (lf 828759099599945766) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 1153060608667254972) (lf 138551552344140))) (node (node (node (lf 1188989884648439812) (lf 116553870311440) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4094074925) (lf 936823495189987336) (lf 4094074925) (lf 4094074925)) (node (lf 15638257863) (lf 8560226100085774745656) (lf 15638257863) (lf 15638257863)) (lf 3522881)) (node (node (lf 1810621) (lf 1080958476085887020) (lf 1810621) (lf 1810621)) (node (lf 57729796874311) (lf 1107982274886811662) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194343) (lf 140753058463832) (lf 16175194343) (lf 16175194343)) (lf 3391869)) (node (node (lf 15772000427) (lf 1135006070465986612) (lf 15772000427) (lf 15772000427)) (node (lf 16107839688) (lf 96767090294806) (lf 16107839688) (lf 16107839688)) (lf 9298276040563618513108) (lf 963877534855512118)) (node (node (lf 64325255864357) (lf 1135043458961997896) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980353237) (lf 8781541983078813581350) (lf 16980353237) (lf 16980353237)) (lf 3162371) (lf 1135024762163740739))))) (node (node (node (node (node (lf 155655) (lf 16644333664) (lf 155655) (lf 155655)) (node (lf 134702859460773) (lf 117654187327564) (lf 134702859460773) (lf 134702859460773)) (node (lf 193520556802136) (lf 8707800042780114944038) (lf 193520556802136) (lf 193520556802136)) (lf 3350935)) (node (node (lf 1122437) (lf 138546787221520) (lf 1122437) (lf 1122437)) (node (lf 16980091061) (lf 1044909887320686600) (lf 16980091061) (lf 16980091061)) (node (lf 16577781927) (lf 1044936275599753272) (lf 16577781927) (lf 16577781927)) (lf 3342661)) (node (node (lf 19193643022) (lf 810743594733699118) (lf 19193643022) (lf 19193643022)) (node (lf 48933703852101) (lf 1153022669206519822) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958123) (lf 9076870070726705397868) (lf 1958123) (lf 1958123)) (lf 3383707)) (node (node (lf 24741897609229) (lf 1135006070466150452) (lf 24741897609229) (lf 24741897609229)) (node (lf 16309215443) (lf 7305793441184017317910) (lf 16309215443) (lf 16309215443)) (lf 2023543) (lf 1080971125167358006))) (node (node (node (lf 1335443) (lf 963864884028997648) (lf 1335443) (lf 1335443)) (node (lf 93696104730988573316399126) (lf 136353803927638) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990887) (lf 140749837828152) (lf 1990887) (lf 1990887)) (lf 3522833)) (node (node (lf 11610988677) (lf 6641611587432091074604) (lf 11610988677) (lf 11610988677)) (node (lf 1441187619047702584) (lf 891789697939456012) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136904835899593) (lf 1153030369411907652) (lf 136904835899593) (lf 136904835899593)) (lf 3178841)) (node (node (lf 12148056197) (lf 963865983540789294) (lf 12148056197) (lf 12148056197)) (node (lf 1044949476249747652) (lf 9076861011850404134926) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 132507191877809) (lf 6442999824)) (node (node (lf 130303739076749) (lf 954863183003811894) (lf 130303739076749) (lf 130303739076749)) (node (lf 120960574963908) (lf 7674593222366639472676) (lf 120960574963908) (lf 120960574963908)) (lf 16577781943) (lf 131954482479168))) (node (node (node (lf 882795696314450053) (lf 98960341893136) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 35737953558581) (lf 7231862342004387381256) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852564549) (lf 1071971072335528016) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 1204243) (lf 819749696624312364) (lf 1204243) (lf 1204243)) (node (lf 97926090784102505085681668) (lf 6789077437138304417806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071986469458493610) (lf 8560226107782356140102) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539297)) (node (node (lf 8486322024707295297670) (lf 1117009267498057774) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114897932) (lf 140749836845076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7986913395) (lf 1135001672419401772)) (node (node (lf 105015240155279) (lf 117653516156992) (lf 105015240155279) (lf 105015240155279)) (node (lf 135254360342726) (lf 1153030367264423972) (lf 135254360342726) (lf 135254360342726)) (lf 2072701) (lf 116553870311491))) (node (node (node (lf 10134610055) (lf 116553870213136) (lf 10134610055) (lf 10134610055)) (node (lf 11585104751533025017898) (lf 7674728314962298044424) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7986815079) (lf 140753998577782) (lf 7986815079) (lf 7986815079)) (lf 3211577)) (node (node (lf 12282159239) (lf 94564443062316) (lf 12282159239) (lf 12282159239)) (node (lf 127008023060679) (lf 8560036925811680657422) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080994218402152620) (lf 140751447720016) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3482023)) (node (node (lf 15637880969) (lf 963869282075672628) (lf 15637880969) (lf 15637880969)) (node (lf 1712209) (lf 1108015258624950292) (lf 1712209) (lf 1712209)) (lf 134706483601589) (lf 107214463926324)) (node (node (lf 3691421747) (lf 138546787385408) (lf 3691421747) (lf 3691421747)) (node (lf 1810643) (lf 140749300875302) (lf 1810643) (lf 1810643)) (lf 16577847487) (lf 1080980471888609364)))) (node (node (node (node (lf 1106053) (lf 138546787385411) (lf 1106053) (lf 1106053)) (node (lf 1098979476296319140) (lf 131948912312396) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 942181) (lf 1153035864956862502) (lf 942181) (lf 942181)) (lf 3383707)) (node (node (lf 1006739467) (lf 136353669611536) (lf 1006739467) (lf 1006739467)) (node (lf 1564735) (lf 140746615881736) (lf 1564735) (lf 1564735)) (node (lf 1621357445551800420) (lf 1153049060304551992) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3293511)) (node (node (lf 1351843) (lf 1116991675311751214) (lf 1351843) (lf 1351843)) (node (lf 48933166948361) (lf 7674737325460087685134) (lf 48933166948361) (lf 48933166948361)) (lf 16040911023) (lf 98966985670672)) (node (node (lf 11068532865973856059428) (lf 100062001102902) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 64327403610195) (lf 891795195497594902) (lf 64327403610195) (lf 64327403610195)) (lf 16712130803) (lf 1135007169977540662))) (node (node (node (lf 1409359877) (lf 1135001672419213328) (lf 1409359877) (lf 1409359877)) (node (lf 135801968418983) (lf 1135039055815114848) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925315) (lf 1044942877501489220) (lf 1925315) (lf 1925315)) (lf 3277079)) (node (node (lf 1140973575) (lf 7822203208151649861676) (lf 1140973575) (lf 1140973575)) (node (lf 1597507) (lf 9003074034455920082956) (lf 1597507) (lf 1597507)) (node (lf 16712081641) (lf 8781587035567761784900) (lf 16712081641) (lf 16712081641)) (lf 3342681)) (node (node (lf 8412526040113556504708) (lf 1135002771931004974) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 936831191234035732) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 141303419347153) (lf 16644333584)) (node (node (lf 8707709974640019669132) (lf 1080963973644025910) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106587159) (lf 1062946280089419812) (lf 48934106587159) (lf 48934106587159)) (lf 136905775554793) (lf 138549404860480))) (node (node (node (lf 2617319431) (lf 136351521865744) (lf 2617319431) (lf 2617319431)) (node (lf 1515703) (lf 7231871349203642138632) (lf 1515703) (lf 1515703)) (node (lf 16443580645) (lf 127555160834136) (lf 16443580645) (lf 16443580645)) (lf 3326247)) (node (node (lf 14161436819) (lf 94563100786732) (lf 14161436819) (lf 14161436819)) (node (lf 1026937276696404162) (lf 8781325797102559870990) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129722466349) (lf 1044943972181147718) (lf 62129722466349) (lf 62129722466349)) (lf 3178857)) (node (node (lf 12416589991) (lf 9298122879135705120814) (lf 12416589991) (lf 12416589991)) (node (lf 16040730823) (lf 140750642249748) (lf 16040730823) (lf 16040730823)) (lf 16577880275) (lf 95662612439086)) (node (node (lf 131403384938639) (lf 138546787221568) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108003719927611542) (lf 8781587017975575740452) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14020088513050138345532) (lf 13087014988))) (node (node (node (lf 13355901063) (lf 16643522576) (lf 13355901063) (lf 13355901063)) (node (lf 1564851) (lf 9076680864566774104072) (lf 1564851) (lf 1564851)) (node (lf 7449927751) (lf 1153029269094957112) (lf 7449927751) (lf 7449927751)) (lf 3391803)) (node (node (lf 1237129) (lf 954857685445673004) (lf 1237129) (lf 1237129)) (node (lf 8486466154191170060422) (lf 882802293517877262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 1153049061915164752) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 1044936279761125512) (lf 1135006070465888308) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 53331750395921) (lf 7674584207470803320854) (lf 53331750395921) (lf 53331750395921)) (lf 136905641205973) (lf 1080971125033140276)) (node (node (lf 12282388627) (lf 109957605851208) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 7305793449980110340134) (lf 1810525) (lf 1810525)) (lf 17181819070) (lf 1135023667417153620)))) (node (node (node (node (lf 1597573) (lf 138555109113923) (lf 1597573) (lf 1597573)) (node (lf 31339772796951) (lf 1135039055815114828) (lf 31339772796951) (lf 31339772796951)) (node (lf 843843) (lf 882806693846089784) (lf 843843) (lf 843843)) (lf 3293449)) (node (node (lf 11476787339) (lf 136353803845648) (lf 11476787339) (lf 11476787339)) (node (lf 4228309039) (lf 1153055654153191432) (lf 4228309039) (lf 4228309039)) (node (lf 1621357445551784008) (lf 1153055657374416952) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3457357)) (node (node (lf 1351717) (lf 7822239238048180518958) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 8781541969884674048014) (lf 57729796874249) (lf 57729796874249)) (lf 62129856913489) (lf 4496818192)) (node (node (lf 97318390292621) (lf 7822320307239519846454) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 1153030366324899862) (lf 48933972254741) (lf 48933972254741)) (lf 16712130775) (lf 13086851136))) (node (node (node (lf 2483200005) (lf 900815587817930768) (lf 2483200005) (lf 2483200005)) (node (lf 135801968320663) (lf 101166881923128) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929278100447367282850) (lf 108863463030854) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473695)) (node (node (lf 11745222791) (lf 9297942734051098345516) (lf 11745222791) (lf 11745222791)) (node (lf 680003) (lf 747675606019375118) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 1071964470836396100) (lf 7449976939) (lf 7449976939)) (lf 3490139)) (node (node (lf 10847144912192639614982) (lf 954858784151928878) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663115) (lf 936839987327189012) (lf 1663115) (lf 1663115)) (lf 141303419314353) (lf 783720904101576748)) (node (node (lf 11142112669538808283150) (lf 9298239977124063477814) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426780905495) (lf 7305793448880598712356) (lf 65426780905495) (lf 65426780905495)) (lf 141303956283625) (lf 963880284506996808))) (node (node (node (lf 4764852231) (lf 100060658843664) (lf 4764852231) (lf 4764852231)) (node (lf 16711622837) (lf 1062946278210371592) (lf 16711622837) (lf 16711622837)) (node (lf 15906676933) (lf 17181311064) (lf 15906676933) (lf 15906676933)) (lf 3359023)) (node (node (lf 10182981059645083369476) (lf 1080958476085624876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1026937276495052932) (lf 7305649321597894688782) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507057873069) (lf 140750776631366) (lf 132507057873069) (lf 132507057873069)) (lf 3309929)) (node (node (lf 15637733513) (lf 1117024660661076014) (lf 15637733513) (lf 15637733513)) (node (lf 13624729743) (lf 1071965570347876372) (lf 13624729743) (lf 13624729743)) (lf 2007157) (lf 136351120121902)) (node (node (lf 8781505959783715618958) (lf 136353669611584) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287332425) (lf 1044925280483475492) (lf 53332287332425) (lf 53332287332425)) (lf 1153060609204256988) (lf 16643620931))) (node (node (node (lf 40133315338247) (lf 1080973869248479248) (lf 40133315338247) (lf 40133315338247)) (node (lf 4362575925) (lf 8560181037701221892104) (lf 4362575925) (lf 4362575925)) (node (lf 6912794663) (lf 8781541992974418231352) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 12349259912) (lf 963864884700430380) (lf 12349259912) (lf 12349259912)) (node (lf 57729259987013) (lf 1044931880103510030) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194347) (lf 1153056758496673872) (lf 16175194347) (lf 16175194347)) (lf 3187075)) (node (node (lf 3154485291) (lf 98962489573428) (lf 3154485291) (lf 3154485291)) (node (lf 62127843385361) (lf 828759098526203926) (lf 62127843385361) (lf 62127843385361)) (lf 139104664461493) (lf 100066497396790)) (node (node (lf 1482805) (lf 954873078608461896) (lf 1482805) (lf 1482805)) (node (lf 6241820749) (lf 7674737338654227218470) (lf 6241820749) (lf 6241820749)) (lf 17249018097) (lf 1080981571400237142)))) (node (node (node (node (lf 1597575) (lf 94562295316496) (lf 1597575) (lf 1597575)) (node (lf 65424633159703) (lf 1117024663211212884) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990885) (lf 1044936280431722552) (lf 1990885) (lf 1990885)) (lf 3244303)) (node (node (lf 42332338626571) (lf 138546787385360) (lf 42332338626571) (lf 42332338626571)) (node (lf 1564855) (lf 9002839847275296391180) (lf 1564855) (lf 1564855)) (node (lf 16712016103) (lf 8707755023276515573828) (lf 16712016103) (lf 16712016103)) (lf 3424597)) (node (node (lf 88255274414894044026257412) (lf 9297978763947629002798) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 110514274869385) (lf 8560226076996030562318) (lf 110514274869385) (lf 110514274869385)) (lf 141303419363561) (lf 5100822544)) (node (node (lf 97318390243469) (lf 100062001201206) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762089264516544363790356) (lf 1044917583902081046) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905775308983) (lf 10939531328))) (node (node (node (lf 13221568645) (lf 95663954444304) (lf 13221568645) (lf 13221568645)) (node (lf 9076626847213796245654) (lf 140750642700356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7047258181) (lf 140750777352262) (lf 7047258181) (lf 7047258181)) (lf 3195173)) (node (node (lf 44531361882121) (lf 1116991675177533484) (lf 44531361882121) (lf 44531361882121)) (node (lf 1728707) (lf 936826793187508238) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 1153049061109858372) (lf 15906726091) (lf 15906726091)) (lf 3408225)) (node (node (lf 12282290311) (lf 136351119409198) (lf 12282290311) (lf 12282290311)) (node (lf 100344827939109294114947140) (lf 11811880980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9445818464107210014896) (lf 94568939520044)) (node (node (lf 97318524510351) (lf 963880277192015936) (lf 97318524510351) (lf 97318524510351)) (node (lf 12618104419007622332438) (lf 7674737337554715590692) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1121531563521933496) (lf 136352864952392))) (node (node (node (lf 9597689991) (lf 136351656099856) (lf 9597689991) (lf 9597689991)) (node (lf 499755) (lf 7305739390291907379208) (lf 499755) (lf 499755)) (node (lf 15369543845) (lf 1108015262517346412) (lf 15369543845) (lf 15369543845)) (lf 3391797)) (node (node (lf 5838921751) (lf 900814489917128748) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821732469624815622) (lf 7231871352502177021966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091565) (lf 1062963868517204048) (lf 139104396091565) (lf 139104396091565)) (lf 3244399)) (node (node (lf 15637717129) (lf 819754094670823476) (lf 15637717129) (lf 15637717129)) (node (lf 114362766901390) (lf 1071971067906097172) (lf 114362766901390) (lf 114362766901390)) (lf 136905641320661) (lf 819754099167117364)) (node (node (lf 16174686383) (lf 136353803845696) (lf 16174686383) (lf 16174686383)) (node (lf 1549291054346960968) (lf 891809494383247398) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 1139544861982818492) (lf 963886881576763476))) (node (node (node (lf 1188989885118226438) (lf 117653516156944) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8389107765) (lf 8560226073697495678984) (lf 8389107765) (lf 8389107765)) (node (lf 15638257831) (lf 8707800052675719594040) (lf 15638257831) (lf 15638257831)) (lf 3547567)) (node (node (lf 14765490316) (lf 136350985355308) (lf 14765490316) (lf 14765490316)) (node (lf 44535120453641) (lf 140749300678670) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192058031) (lf 1108015258624950360) (lf 132507192058031) (lf 132507192058031)) (lf 3416479)) (node (node (lf 11745452171) (lf 954862083492184116) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 1107982275423682582) (lf 5839167571) (lf 5839167571)) (lf 9298276040563618513076) (lf 100066497658934)) (node (node (lf 64325255864341) (lf 116554675683404) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810645) (lf 9002902911963730853926) (lf 1810645) (lf 1810645)) (lf 3187075) (lf 1135024766928781398))))))
set_option maxRecDepth 524288 in
private def p23725 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12463b8be115c6071c0df83571ae6013c05f804b0bfe0b1c63b8ae300ee06c45f88b3701e22fac6018be1039230241ab82bb075a0f141e182e3181a0fb469c8d43180e11b46028d6f88a20b3a6a1c457059d34ee22b82d69a730e341d18b5703fe302a63bc04f009634e41a88adf0636077c1be45ff858e02fc03b804b00ea002400080f10bfe31dc5798abf160a07140a9814916422c7c56c8465178531de02484890576070c6158b3d1836310463b8c43063a11440a682ef17560eb40fd8b57071a0b3a5abc00700022d5a668c6f90c5131de0e181cd0396012408882bb091631d60b9804506ae02d46b580288dbb1bdc36e45ff813a0b1c2ff8489009201d434182bb18ea0bba341c34903860aec18d8683019603346a181c098eb077c5e2c2e306f92f0e22081fb15f3124c08e86459af21b422ffc0f10576012c03a835115de0c6c1be84f302e614d457f44f388be011416940d38c52034a236c46d0876145425b84930d9e17fc36e84f2858f0b1c10a80bf009a013c02880490c8a2be45c68d5516e92be605f8077009e01440248bc3186a2fdc6628111028e120c23f814919922be46634bc3817e01dc027804b009235545718c03166e02e401080ed075a2d52322c2c7042a01dc026804f00a201245888bc316f22dcc0888147090611fc0a48b95172219145b64bc3842a0b1c588804d009e012c0248d5515870d445614b1180ee013c028804901e235bc6bb8b1101720084011835301da0eb45988bf9166a2d561cb8007000235c2598c049000e00040a3847f02922cc46678c7516aa2f0c1cb81fb16af035c69d83da96630024000843f16622f146688b5718ee07ec1cb83db023a1aa46bcc6f90c7d2cc657c864517812be657c8645072e2cc2588c077009e0144025804915c22c4455e8111028e0e5c241847f162e2be45894d7780ee013c02580491aaa0d441a78ae5156e2ba41cb8af915ce14e4190837c9aeb0eb41ed4d6f809e014402580491a9e2bc45ef8b3b186e0d4c0888147072e30f423f8af91871353e6aa8d3986a22b72163c215017e01dc026804f00a2012c163862b1ada35bc1a8834f15862b3c0a98149159a2b04322c465087e00240008d390926028436c811b0c0f181c322462b858e02fc02780510c5635d46bb8d4f17ed35de05f8077009e012c024800700020aec6bb8ae3166e300c0e4839718122be4602847d05de0eb46b84d77838a070c5908abf163a0e5c0a98af9163d35d616080bf009e012c03a804906520cbc171815315c6071c0df83571ae703b46b5c0cb019a358e13a8d4381fa0fb2315c2c700ee02740278051009618ac6a08d4f15c22cd45fc81c9072e2ff457c8d4317f5353e03b8051009607140e18b17157a2c441cb8af902a62c4a6a0c2c100ee013c025807500920d241a8834f1a822adc5728ae9072e2be45738d438a720df26a0c2bb022206f424482ef02920394023809b005118ae31582c68d0704440de809b0292011c014462b858201dc027805100ea002c00380011a820cac0a98b3517f20e5c06a862b0c0a1a0c165844b1ad5350603b804f009601241a48351069e0b8c19080ed019603341f680fd03822adc5728ae715d234fe1cb8af8838307040de8274858f02fc02680510096358c05f807701e20b1c623c04f00a2012c005800700022bcc61a8be1167a306c620835b072e311c57c8c43029a34fc5d542c781e201dc02780510096002c0038001058e2bdc5788bdf18322cec61b8353072e30f457c8c39029a2ea469fc44b03f6353c1654af9801600046b94af780ee013c025804905760d4456e8af5157212241cb82ef075a350419e837d15f234fc2958af6858f01dc028804b15f6350c1634afb801600041a8834f06422bd455c8af715f60e5c6b9c43f08ca124c69b82ca9ae30f6c35486f90c5203526b7cac903862dca6b2c6e10d55350e0508d649a7f10fc00580011a7e0b2a318cd430c6135b656581c316e90b1e005800700022cec1638c369ad70c846b4c15d174935766ae86308c1f18c43078d678d7a10226b2c2c1009e014403a8009000e00045ef8b3b065630dc1cb80d5029a18ac5d486050896190408d4d6396f635365bc835115890b1e1cb80d51a9a0b1a6b0c111028d357e0bc81db03a9357638386bc9ab705e40ea4d599a8a10226abc5110bdd35560888489028d354e34086f90ccd35462fa89e68c3b1bbc30e4d3988ca34e21d5c3ff0755353e06b8d4d8d06352e370862a9a9315242be4d3b9a7618a26a3c6f90d011a8638386a08ca71bfc3294d458dfa1afa6a1c7070df51a8e2fa85f713d9182630486a28d0b1a1435d86429a83002c00082c71a7f0f6c69ec6811a771be43544d398016000421f82c9092634de34086f90da134d625e84e48dcb05e40e8460b8c161b92699c27303b134c6089811504e934be0bc81ac9a3b0a4468e4d2d8c1618940604d2b9a420a92694c121050606a232fc6ff0cbd349e15e82bf07d91b8e371851c9a4b07a4691c179050609d2690c6fd0ce9347e1418121035d34760f382249a3718f433ec6f70c8d1836306867c8cb71b9c32d46578e0e195a68cc3810751345e28d85cf0dc71b8c37ec6ff0df9345614a8d138552344608386c98ce618e63838630855b1b1431c42ab8d9e1bdc364425d855a09741554d0f852a0412686c33506b9) (q (ReplayFast.packedGroup 6 0x46c0c2818b03c614cc58a40cd85560d4c0668237046617c20e6cab5064a11441c682d4819b0d3402481cb01da008406580cd017207346b142ab801601dc02882ab03860d4c1d6811101e203ac5988c188397025c0e580b885570eb4005807700a203ac59d8c3716aa30a460c81cf016a2ea20cec58d081e124a005c2ab039202fc03b804f0096118c1908ae3180603c45f58b37057601242a2800b180a11f4177831d17e22b340ae8ba680170d6c6048049187a34fc5d38bf10016067405c400b86b6302469f8bf1187a2e9c22f810f06ae0aec04b85d500160b9427945d588be011408781a1025e07dc55a838d1a75002e6048c07098e002a0cec45f008a043c02481c7037e02d40ed8d4f025e032c0fb8275156a06741cc8c0a8a8b300c0788beb166e0aec1d683c301d62d545f882e306ae0fb469c89970732302c22d82ce86430aac025804f06a22b940788ab700ee01242a285d505760c8423e82ee8bab012c027834f15d20aec03a8ae702de34fc56f831b09e51516155804b009e0d445728ab708c601dc03a83ad16aa17fa236c1e90475118e15580bf009e012c56e835117c1081e13d82a8833b116c022819d040e04ba155cabb045a08cc11b82290d0611b424482bb039202fc03b804b00ea0124004800101d60bbc1558b0516462afc0a98149163e118c56c42ab8912044415d8049001200040e1835706b602e40a98149012e0cbc1558cf3179e2d7c6408ceb08c7119c5e142ab8012001c00082ab0a2615145a18bb318fa110413a8465092a1b4430186290c7e047408d81f70402062c64180d518fe116c1c685310baa118a2a2c007000215145ad8bcb01a707ec12486670c06034a2a2c51308ca125436a86050cd209242328513092a1b44301863f001200042a28441187a046c0c58b5d0a622d822a2cb3303fe2f4422d8bd50a62131c5e6800b886e151400542ab801200041558bb318fa110423284930da2078c301818515810aae004800104ea078c0c281a3098e0aac5ad8bcb19d207ec2228249023a2b3e6bc86668557119456784370a8a002c5ae8c3d1799002e232800b001212dc28a843b08320aac24a4acf8012000421c845b09261b4436a86030c0a18fc334811b04922ccc0ff8bd095771a0c23680bf00ee012c0248d55038607140a98149029e2c145908b1f15b230f455f468388da02fc0258af30d0608dc119835b0be11a0e23680bf0d0630ac0258af30912044415d81c900ee01d40248d55039607340788b3d1836310455d831d029a0bbc5d583ad03f6266c5ab8399189a16dc6244abb81e20aec63a46ab8c0a1aac1ed4ab5800e000460682488d0711b405f807701e2311a236c48900ee012c024846d06a22ad43418d550452054c0a48aba958f06140f14ac18c7e046a55dc2bb009203ac177834f06362c345808b0b15aa30f455d468388da01240ef809d00ea1a0c1be4ab588da0d4424481110576012455a82ef06920dec5608d5502922b1a566c44b001600041cb81fb0596354c1244ac78582027403a804901c6011c014809b02f6078a560c1390c552ad6236809d00922ad40758d54956b0b8c6a0446d89120aec0e48077009601d4024835108da2bbc18d82ef06fa13cc07880eb02e612bc4cd446d809601dc24482bb009211b457d82ee88db0b8c57b44638b8216120e4c215017e01dc026804f00a2012c0248009000207242368b8d15922de45b981c30222051c20d842508c611fc0a48b9116da110424986d10c0618fc08d81850316350c5c9446d842a0134027804b009211b45bd8b751ada3552236c077009a013c0258ac3058f0134028804b06a20d3c6a68acf02a605240a78acd15822b1c57c81fb1569072610a80bf00ee013c028804b009211b40e48b0f186a2fdc0e18111028e120c23f8149029e33246638bbf18e230f45a841c988da0b1c10a804f00a2012c0248b0317de2f7c57081c9017203c40088021166a03b463bcd77075a013c0288bf900962b841a680751ae60fb41c08c771af70ae416b4d73809e01445f482b900ea35cc63b82d69ae701dc0278051071a0e8c5ab81ff17fd0726027805108da2c0c5ef804b15c206fc0e3821500920d346b9846d009e01440258b0315c20b1c5f78bdf016a07245fe8077009203c40728b3517d2353c5d281fb15f22fec6bbc5391ae30c941be4d4f8572043c0228028960711b4163821500ee01440258049001200040888b03028e106c212846308fe30645788b1302922b5c22084930da2180c31f811b030a062c58a8d438a66139a60cc1110092051c23f8483090e02e40788011004203b41e38381183232846148c9d169231a40a48c3d176d3066214841b05ad2c0e23680510096306457881c5162e01440258abd81e22af4581807700a2012c0a9814916262b5c61ec1fb15f13066028846d03860b1c61481cf039a072c10a807700920d3405a8ba91ae5303606b8cd10ccd2ea60788c1916760ae461e8111009203940148045175207ec57c8c39064a0df429a8c3e95f30024000846508822be2236c2c7042a02fc03b804f009601d402482bb08da35546068bf115c602e41ab80f10022008459b8beb180603b41d683c305c60fb469c82d508a231de22f816e981b08546aa8d4f06a217fe56f80f106360aec1be84f30a7205ba236c5ff058e085405f804f0096) (ReplayFast.packedGroup 6 0x11d408681370436058c5d94ba996aa04da347cba90d1d2c16027807c882f2e4c5d38ceb177e2c1420b8baa960b0aec01580331772114418e82d2882f31dc5e4804f00fa184c30b86f90d761a04326866b180e013c086847b026e092420b847103ee2f3c5828521177231fe2288c7e99e70f041f64ceb97262e9c0278bff97fe013c5e1cb9b00f906fe5788bc30d11066623782dc812f06fc0cc8097030533a62c78436999701445fe4235842a051a117c22f046a09d2664c04f19072e4c5d34c0d8ce21bca365c6f90d961062376c6f70dd9302e6068bb281c314dc5ea4003800603825cac47d18160c745dc82b100662e52605c2bb05de302c6ba4c818b6e2f5257bc10d009e020623a8af680ff12f4273400180fe00040404c7f863a12d263ec2b100660b2a63bcbb318eb058c5d54c7188ea2fec5e94c07842a08646038c47878a2dba61ec10d026e11c42f08bce983303840648b32981b16ec5ea4c0b87322cca604c18104e9301e23e82bb05de16ac18e854917722e645e84ae195c21a025ccc03317312c1601982cb17320e345e8844f160930160868477026d2b9e086821915ce01fa5ffc6190ce21a445784bfd856611cc1d882de97f716cc5ea4bf783ee09225f5c31917912fa603e8be18c3219c436c849297bf2e4403e4bc38dee184403e4ba98d7619325d2c43b09252e6e0178b3297330ac42238b95872a0b2a5c9c15317552e4630c86710d220b7216dc2b305b52b3615d831f15992e361c083ca9707152422d843696f70e5c1654b79843e2d72597cb2f00a22dd636b807d16e71aec30b4241890a0194177423f847e09bc1204b6d807a2c2a029c053011e0032341c10b0d052d7e2be81ed09d92d760868b508c3f1924377861e96af043409a8b5595ca01f25a8c46b00b204da5a1c5490b6216aa59ec10d0192086409b80e10c961b843174213824e083e109826b041d2cee17183c6966f14042f44b358542355a460c27b04ee09e446045d5853e17b22c2c59900ed160614a85d489db161420f858089d313b420e84e8966317141fd80a107c213440c987010cab1b9c32a409986c60d7404c80b8965f11a42494b2182ee06ea58fc45f025d2c662a4857e962f152422d857e962b0a7411c4b1388ae13b234dc627068619fc34d4b1199c2337428a8cde961f19c436c411b821600d40c5811a961b024405c4b0b812202a2582c5490b052c0e08886f5890e051a331c6f50cc52c061ff83a895f70e0c2aa46e98df21ba257cc11302f600a256fc05115bd2bde10d813695e7007421b4af188ee0b7615982dc8dd7190437086ea95d30444241843695cf04dc572c67d0c212b8e02f86048c7f01ec31f8ae18df2184a56fc2b305ba01ec56bc6890dee184234fc6f50d3d2b5628880b906bd2b3601f82d4959710dc2a783ec823f042c01a8441023d2b26006863d0dee17f2561c29305492b0613d85ca957f0fd42e442c985620b2255ec6f70d112aee085811a8b9717142e545c98b8a172255bc5c504fe172a4cbc54b07d91a0e0fd8441006e0472315c43f061a124a314c2490c8e1bdc332460582f2025c05c46038af2176a2ffc36f018117561a684068a8b16a42f645398526081a231c5750ac610da1f0c28109a2173a1dec27b07ea0e86204834d85520d1e36186c50cf50d0e1a183e1068d0c861f883d708050b1e1fd84cb1a2d0aae1de86090c6908a619a85070bde09c426341c98bb617742a48455086d071e04a80a881a7163c2f6400b854217c2004c4410235001e05f804d00a2012c003800b171a2b24004835317290026003804d001601440278b7316f2054c5c88465001101de14f85ea8013001c026800b00a2013c5b98b7900962b240e18153172202fc5c68077001200040a48b6d0882124c36886030c7e046c0c2818b03c614cc5c9400b800e02fc03b804d009e012c0058b7b15962dd40a98149029e2dbc069835b1735034e5cc846508822e0c004800109261b44301863f023a07ec597400b800e0134027804b00162b0a066c07501ed002e0038077058d001e05f8077009e01440258049001200040058007161e30d45fb81c30222054c66380cd1992120c0a38229046e05246388ccb177e119c22084930da2180c31f811d03f62d42066c153198e03c45a88c71187a05245df40078016013c028804b019a2b84003835317f9001e005804f00a203345ef81c900ee001c0e3804f00a2012c570804901722cd45fc8011009e014415580d31ad10aae122804f00a2012c570834d00ea2fec0b78d3f17de117c6bd838d156a07fc5ff81cd87420e8c1f640078016013c02880cd000e071e0788be8800f002c027805100960334570807703922f7c00380b501c62cd45fc81c717f614e46b48051009e2b346b88bee838f01dc0278051009234fc61e8bef1a9e2e92069c0250022013c0288acd03f607345f740078016013c02880cd01e22fa4003804900960144027800b019a2f7c0788ae1017200440108b1101da2cd463b8bee800f002c02880cd009e01240258bdf166a2b8405a834d037e071c0e48007000218ac5f78d6b1a9e034c5d240cd801601440258049022203345788321162e07142418153028e2c4c11b8b1908ce0aaa190c00b00a2012c0668abd15e10aae028804b15e2054c5898077001200040a48ad70882124c36886030c7e))) (q (ReplayFast.packedGroup 6 0x17602e8c0484830aec1204411821e2c7a08dc4450235103e02e8af087170ae46b741cb80d2072a0c1c113030504be087812e85a30ae416842ef85760bba0fac11503e90c7e15f838a85a70ae416942cf85720b3a16bc4850cd90b5614f8544846b01c46aa4233857213ca0cec27304e208ea030c381078d014e02980ef00c1051e1f4836080c308cc0ce8b6f174e01640a3806108d62ecc16a82f11792104c15d823500a50b565e48b6f028e0aec0298061176608cc5d3810d08d608645a8864f0ce21abc36c862b09262ee421c831f159a0e341ed8235875a0ed41208bd28467014c0a88baa810300e4040422d88ae2e520ffc29d1a49068e2b08ae8833b03d40294147977e01845e48301166611a41598053028e2dbc1d982df0d121bdc35383db071a0e641cb8bd11772116c15c803f01160b520a3c0ef00a5025e1f583ce80a7292c0308beb00a502361ce86bf00df1bfc34e4053949601bc5d3804f1666292c04b8bfb00de2e9c030846b075a2f2c30c86710db21bcc249840f00a62dbc1e2858917a5014e5d58a4b1792025c5fd806f174e018423581a317722f2c30c86710db2124c24a8513075a1abc5ff8bd1174a2f341198a99021a185c35d864d026a06c420886130df2180401780c9001a014c0468ad900d602e2037c22d00dd0206158843f16f501be04b83ad1756292c0308bfb00de0124027804d00962e9c5b78ad9022212241e281c317a6051c10a819d0ce218640008007161a2a62037cbb317f6292c0308097075a2eac5998bcb0c32185c33886bb0db21bcc32680f7078a01bc5e98467010206742498ba7042a103c0888489028e30f40054097812e03c40ff4233981a2fda0ffcb6f012e08cc5d38a4b179201345e1806108d6186430b86710d761b64326849316f210f45e981ff17a108ce04b822d829e2eaa0ffc06103fe2e9c23586190c2e19c435d86910c9a2d7410a8b43090a2efc115c2b316a907fe243822b1685068e0198b750c55025e5258097174e013c030846b17f62ecc5998bcb0c2e1aec326808117a612143354097966603dc5fd848900de04445d58a4b046a012c56c81c3028e08b4119821505760d5c0308bcf17a6119c24582ef065e2ecc55a80970daa1b5c37086bb0cd2185c124800103fe001c5e88a9908b6010c16b409780c2124c5d28495087a2f342898bd517a2025c2e98275034613a255ac38d156a07fc0e68bd0846b292c5e18061179e2f4c2338bfb01ee01bc2448bab0c3219c436c86f30926103c11a8c3d822207140a382150b1508d60308bd308ce1b64249840f0de604442c5800b04692fde0d28b12979f01845fd80f70912292c5d98bab046e30640e18bcf15b211940258bc30cd7185c35d866b0c3219c436c806109262e9421c843d179a2f442a48bd50b5a174c2d58bf70afd2fee5258bbf00a22fec5e1419d88ce0672165c2b1059504de0868136980f04342358c06812f130404b4c19838a08da37ac0bb00f508de0368111046e1bd25fbc21517ed2fee30c86710d22018423482dc833b1b64379819c979700bc03e4b93816a00a25aac3b305bd2c3e30c8b0f09212cf6288800a8ddf2b8403e4061979631d4030466d857601bc1e282ee81c3016459e4061979630643778ba7176619b4525804f00c201bc5b780e117a611d45e483b5082503865e58bfb01c1018652586ef174e2ecc5e5866d08fa0aec03082f105de0eb45aa8b9317a216345e983c501ed2e4e5e58c8101c31bbc5258bcb0cda01845e4830f17720384323458d809e11d42c640e181c205a2377cb9317951b7e10d862901011a0637786de8cdb2efc0308bcb17920c0c6414413967a2cca0aac7070cda099a030cbcb0826018463a8071174e0194525806f16de01245d9868118e20552340cba717662dbc10c8bab02aa11d42388bd3179e14843238bb9006601f430b86bb0c9a30f45ea464788fa31fa0aac219021a04dc340864680c3104c03080f502a92ffe1cc83da82ab2f2c0aa84128c5f0a1413a415580c203c40aa8ba700922dbc5258bbf08ee0acc5e483b305be1a04344415582aa01865df8bff00c62e9c23b8bb300c22dbc10c82b3009218ba5ffca4b177e012407b806d17fe2e9a209cbcb0826320e60c8a4a98ef016423a8b3c981b174c5ea458d8102151c2c68c0d0c9d311e2cf823e983305945d5462f97920ecc16f868d0dc218bc60c4ba98b3e0f325cdc47b16851aa615c82d48c5b0fac1e344178dee18b2209cbcb18ea2ecc5d486a9173611f415d8417082610345c98ba7009e01f430b86bb0c9a020409b8bd316aa16bc1778bd1063a111c5dc4ba99992105c3548c4716de2ea45e98b9b00fa185c35d864d0102320a5d4cb9b08fa0aec209840d078a0bbc18e8bb9088e2f442a485ab042a08dc5d3804f1751311e20b8b9b009a01f430b86bb0c9a320c605c413081a301e10c8136972b0ae402182d28d532efc5cd8051082e10345ef46818dee18445e14417882e1a046054081821a0202340cbab082e12cc24f8153174e043402786a9177e0aec1778b55173601f430986190c2e1be433886bb0d021abc326813708ea2f4c2d78bc9172a2f425aac21b0432311c5e946a99756054c5d3804f082e2fec5e98c070c9e19c43488ccb17910f7e34083970df21aa41ef441799922e4c5d3841717a62e6c5d58b55180f) (q (ReplayFast.packedGroup 6 0xc5c249415980aa2a4c5b3802f00f63054593804b092e340c2358c5f19fe0c6436186130c222dcc6bc867d0dae1b140d885170922144c0f18159030a00245ed4517888205645ed449782c6317a24ac54d03e9117e02182d080f701ec62f42dd88be01146bd41998dae125a03dc07b02a6340a03dc007164e0154549807b03320c5c1828cf104670d3c66d419980aa2a4c025814917b602ce018807c80f701ec0a48bda80f7184c6bc814f0daa3242024c42d083a160a003c00704662c9a003c07b0166340c6838693000e2f6c22084650092124428b8cf10de218aa03dcd070166340c349800717b6012422084650922145c67880551526012c02886e080931a4c0248ab100aa2a4c36b8b7300020154549804915621a4c36b8b7303322c9c3678d070166340c0038bdb088201ec3738cf0846702cc681800717b6110434980491562341c232805515262f840ccc02d00961bd2003ccff000e184455e86930166340c68386f7092a145c67882dd04662c9c0cc8cda892b001c5b986d70d26341c0598d0308ca125216ec0070c222af40598d031a0e145c16e8cf08def001c5b986d70d2602cc6818d0700aa2a4c0288cdb092e145c1198cf0800f1a4c0248ab100aa2a4c3158001800e0002315c69300aa2a4c0248ab1005a01f2119c62b19820c6c119462b96e61b5c68380b31a06119431546f18c221b9e55e82dd8d26341c0598d0308ca0d4416e8cda80f700b423280bf0a2e2c3c03d46cd80aa070c549469380aa2a4c05981c31a0501260598d0300aa2a4c02481c3863233fa06bc0d70239012662f805515261a4c0258b270122013c60a804903851a4e0598d030d9a2f6c22086931a0e119402a8be915251b36349805515261b9c593804b00fa1b9c59386cd18bd1b9e0208c5f033e2c2a366c0551526012c0598d031a0e184433e8149182a06d4362469380aa1904549464d86362e52320c02f16cd02ce0598c5e88df0d5c1f643c383fa1c1a1d1c44f0b6e12d219dc05500f22a4a059cd0700aa2a4c320864d1562054c60a847106760e8c593808f017602ca1d1c05515261b3466d83510de633c219dcd0702a63054238805515261934558802d0c820cec67883a3164e0d4437f43a388e200b405d86e68677341c0a98c1508e2058c648815d17b60154549864d156200b432080bf08de1bc437b807b15ce2c9c66d8613174601ac6a38d790d260cec1e1835719820fb45b381fb023a112468483a307151c1e224811c8dff2f7c66d446f85e20154549864d156200b43208d07017e01ec3098d47067611bc660433b88960cea237c31d19b611bc37bc02d017e2b7a370c6e119b51ab656782488c830154549804f02a6305206bc64101ad19366838153182a11c402a8a93009e05745ed80310dee193409a81b5164e0d4466d8645037d1a7635686108c9b015454980310c9a2dcc03e82f119fe0c3c66080430d39191602a8a930c8a0be40218cc08def01545498cf10de6341c0a98c1508e20154549804f02ba2f6c0188163192233c43788b2701221bdc03e86110cfa04dc5d1806701711be656381188def015454981b10cfd1bce18a8cfe8de311c402780bd0dcf06d403d8ae502691b861a88b268d9b0154549830319fd191602a8a9305e20be43224039807207ec08e413780b2086409b46ab81ca034234cc38107d9181e01d844b0d1a07ec343860702391a361cb82ca80ab015462f46458d3a330221fc4790d31015602a86e0810310fc040405b80b60ecc355868c80ab01545b3816502c2056c6818c9117b611ac34186450d991b6608e8bda80ab1b9c67886d9164e01545b38cff02ca340c180846b19b605840ad8c9117b61a0c31e867d026a06d41a78d068dcf33fc18981651a0514962928d0a8db32d9c0b08c9102ca340c67f815b17b61b9c3418d790da21b3418983010db233c2320cd4b0c811b9e23586e182a230520e1c1c301711b661a88cda8dab1a0c5b346cd82b62f6c22084928d8b11ac09a46c3809e2f2a115c897113a0f4444741cf839e120c6b0405b80b608aa35dc40708261afa35cc1e904111ade0f88afa8d6b060421b46b387d60d82246c0e3005102060408d3709191ac614f827487632ff41d8868d07bb35941ee46af80b2301a1efc3df01011ab655e840e858b34f416246a7807e1a7622882d28d33147c25a4497892e103424a406580ca1a4a19dc33b05911a3e207868f00b91a5e22b82d28c3f0fac1af40b3836a02cc30f81348d2b1a545e082f317751a5618382fb176d122624482ee8d2711f4177468987d20d7a33fc04f16ad19c61828b2e858f1714163466f85022cc22c6c21b0b1919b602c8c0a8cd70ae45c14009821600221f0c5c507c117462e285d08233042c08c411d82160472162c2b1058904ce1238d1c821b043409942df85660b7a09ac10d026917362e285cc85c30acc17045cf8b8a173a040c30d010118ee33f863a8c4f19fc313443d8d8a10f2334c6c50d85198636286988c3319c430c43338d760cca327c6bb0d59189637386968c371b9c31244138dfe104a133c6ff04cd185e37f8694888b1c1c22246018e0e19822fec6e10de1151637c861a801b1bdc00644198d9a10621f2c6b907c913ce35a83e4888b1ac41f2443d8d6e0f92209c6b307c90cce349833284cf19bc133400d8bfa00320ccc0570331) (ReplayFast.packedGroup 6 0xdc437186e789961b9a63fc4370b26050c11d4c758966170a638c7050c1a317e14a82a8987b0e045d2459d822e06422c9c5930b3a10da60ac0a10325303603a80c489fb195c33944f789ee13f421b4c0b850a03fa603c1e1011604840b94c05850607740968179035513fe17183cc89f313e427f8436821b0a6c0864b2784f62c9a1efc30d07bd1c8e2b9872297ab116c1674ba587fe2f525abc44917491bce14f86f293370e244cd402f805e2d5a5e9c2850419124614184908d870c643614333856a0cca09ec1db02792e661438bd28d3f100434f467f87f219fa55bc30f1731174614085d0949734ac55b467188b219c2244c401149501c6038848888230114208413d8542143c09e86e497ff0fcc1b684088e4707a43914bfd8e0a183429c4bfb850e15e41064b1582722c525fbc27905452fa65f4843703da348a5f5c1eb01212fa609e84ff0dc92f86104852917a12f7e3838bdb8bf62cd2155c2ab020902f608380bd01852f562b983a897a715b42ec4bd184e609ac206c121035502460e881d5012210325e7c50d0b2a17a25e6c36701812f262cb85bc978703043108639020d2efe0348b02937726ec4e04ba7974e0d824ddc86313760a3c150892110c602c408386370c36030404e86390d7a09a45d984089773141c21b4bb387de03fa5d5c60f020d26ee1b789ba974f2c34035835c8d8b0a8428185ea8d4f165467446718082069c097444180621104338404f809e1b12191c3230d4d2e96100811c95e715ac2ed469780ce03b2164c44b00760b22342c01f15e50b261648685157500e6225803886370c6c34b4ba39ab2173a06bc4490402035a31fc44b007618fc55d4b918d920a9a5c1c6550cf10ece2cb83c680f70ecc03d4b7b88ee03825bcc2bb06b92dd62f985da96df14140e84b6784aa05a2391c24d04191c8639183d10e410006016800096bb12f4574449388ce124a5abc04d00f12d5615d836496a30a54153460387fa0a1c3014b438272093c0b84b3384aa03da598c3d710f12cbe12d80f6906f20ec1eb8836964f0fd42ff469f8bf21a7a58fc5f9051a100452585dd0aba2b9a587c2a70cef198c33b44c389860fb257dc57307552bc61c083a695cf136c26a843695bf15942bb843695b3109c20d858295af102c06086278c4e1b1a567c3eb07952b3608381959aba101a0c8c19504be064254cc1df15312b1e0558364956b025c1b24ab1995629fc17c8cc6953304e40e94a93827e08fa21ec5c50879292e14685da8d9b100434f41d784f21b3209dc13b02d1074e0eb827103a5266e07283ca92e717dc2cb8b368e0f165c59e4703827208fa21ec43d0b9d1bce2d486f28dff25cc123899a8df313b4632419d827206740e846f7854217ba37ac1770cdd03461c480d08de703ac11e46f1866e026a373c3fb0b9d1b860aa8651031d1b662b6820a8daf16642f646d585ae0d8a367c45d08b2177a366c1770325174626883fb0ba11a7e14685dc87c30fec1f046938bee140c2c2407f88aa01fa346c4dd09ae10da33fc27f0ab21732330c12103d60822322c1e90c830484104462b9a42173221ec43d0e05184669585cc8bff0a942a6cd210b9d15160ac833e8a4f198c31a452588b60b4a28bc1ef070a034224bc6fd0b991246090820a881f0e041e4440d80d200a21cec4cb0b910cee041817285bf0bb407483cc84670dc416341cf8e0619a420141c3932e160a0dfc69f073905663308702821b028405881070bfe02f630d863680f7013c181847700fa2b5c16f40658646019202ac3c303fa1ab2003c05515261904003807b06b6336c02a8a9306a633c417f8c5f021a01ec0a98c15017a001c02a8a9306b606fc66d40bd800e01ec02a80bd1525043603d800700aa2a4c08680bd80a202f2086c07b000e02f402a8a930c8201545498d03060a11a45c8810c823301a40e7410d80aa01f45494001800201f205ec35b19b501ee5b3805515260564648807b182a00bc593804b021a10340e18cf1017a01e430986111af219f409a8c5f03620cec0f18185046604645ed433b8a4a001a119c05515262d9c0178b27009602f403c86130a8a06140cf8ab1011e028a0e1c10d081a2d9c02a8a9302b2324403d8c15005e2c9c025840f18be070c03e867f0c2606c42a28d7903c6061408c849717b504660fd81188387317c5b3840f00aa2a4c0ac8c91005e2c9c3668d030466184c308815d1af219f45ed849103f606c437c410d96ce0154549802f164e012c19d8d03021a070c03e410d80f6305419d8d03021a33c462f8b67081e01545498159192200bc593804b0c2618442a28d790cfa1a0c3628bdb0362078c0c28497833e2ac404780bb01450cee0868cf118be2d9c2078055152600bc59382330c2618446bc867d0a2e06c4248423380aa2a4c0258007067601f405d8ab10c8a08ca248c07b182a01545498b270096001c09a84770465103e003852718bd04365b38055152601ec60a802f164e012c00380bd00f22dcc36b810d0a26317c2908d0308d60c5c248410d98be015454986f302b2324403d8c1500aa2a4c5b3802f164e012c05e80790c2219f43098d79092e340c28b81b1021a2af46a3840f19b633fc3468cc1063a218c0ae82470db1145e0f1815d030a2aec5ed449780aa2a4c5b3802f00f63054593804b017a01e45b986d708d6)))) (q (q (ReplayFast.packedGroup 6 0x5aa113c381160106e669b81a39a7e09ec68940d381a625dc0dc8d4f044e068c46a8d41125209966788bda844f340c2888d03167a263c68182a1034623542c3829917b6002c4ed80df020a18cc31a8c150cc605d41328227050a04c413a81d903d6022c34b80f69a07068c6ad4c158502194c60a89c88347239c0d1851103462cf4150849102f2263c14c879f0f46161c5ef8b3513b617ec2d680df1aea041431a866317260764098822703ca348a5c9c0b7172512460f58d2283470a0c3d18d030a0e14342488121034617ec69a85ec8347022c25985bf02de15c40d14491892235fe11b808b01ed340e1418d031aef35dc2f84d03931e24a405882831a0635f62f78d7784de1902681c587053217ec2cb85b313b6037c08386370c6a196c3318d770262340a6bbc1b704ca089a248c79f0f46022c090816f095610dc0f68549092135d6095820e9ae7303c5ce82191909340e045812102dd06e60698d4f0372340c2068d5b91aa24a46a0c6f51391340e0698d4f12ee340c6a08b349a07340c4f24a1b81620a6c08341b981a61e7c3d1837b0a02279425685f7166e2f3c29e858f0d19034e6a7897701a606e450d8d5b1a06350a6b6c0b11231340e280837b095a17dc2e18d030ae608d4045816f05ba0cba6adc0d312ee353c6034d3584de0822681c099010a0cb2638cb0d001e2c2a5fbc28303360822574c28309ba04b40d74a1b84f60a541bd8501055219d437e89ff853e2de42f881e9050a2f4c69882090aae11742e68d0707de0cd45d380fe91df15f410641b981a6353c4bb81b9180e350a3aac6c90551103625881df15d106e668580d384f6353c4bb840d01a617ec0dc8295055217bc33a826f04d21bf451687550c82078a3aac27b17a608242ab85cb09920484477462f81b203da0dcc1b904f634fc15486730c72022c07b80d9020906e60dc85e70bf6168c516862f03c613a4477462f83d2120413d82831a6209d40be849118e2155c37385cd07de0fe469384370af627fa241cd27086d06e62fd85ed04de28b43a081e311de34d422a8bd281a710346a7897701a606e424185b30c5e078c0458171046e03da317c4830b5a18ae090820e890709ec315862f1a7e0aa433a86fd0be209bc3a0826909051d0614186408c5f0a7c2f8462b92a217961498539098b02c468841b984f6161469f82a90ce619d431c86fd0bde17a413781b889071d0410641b98b2e06e424185af17a5120e50d85c2837325444d78a25016234e2069c40d1a9e25dc06985e10372107625385710b7d06e64bb8d4f081a034c2f285e10c5606e420e84b304f634fc15486750dfa1d042df441d84f634fc20e82a8837313bc0f4823b0262044424184b3037213142df44fd9166330449d44c584f615843a087050c1a14e43aa8437098a18ba0dcc8fd12a20a4c0bb853909fa06e2315c5e111ce12cc13d862b1a7e0aa433a86fd0b7e286e37385570ae617341fc89fe91cf0a0c322465d82fa09d2315c27b12a214e420ec6750dfa107425985be883b155c2b985cd07f2286a069c0d30842108c20e8d0281a709ec2e2862b03c634d40698c61055b132c47340d389de23f44a88295016205dc0dd86590cba196c283850d04ce0ab433c880102022fdc0698217053e26ba315c4b30b8615842e085e709020a0c698827b0aae141c21b87551a4e14e41f7862a881b10345ed48f7918e320447b440d8a2225dc6a7840d04f6002c59e8599052a0aa433986750c721bf46b686e71ab632044cf4d7183d62f4a6b7c27304da1ad25aac2bd16a93426139826d04191d062ab85730e8123be6848c608aab07b42aa47418b96173426683f911dd1cfe39f8741086d20064008805086d239e26688e69adb283c66088fc881b10346b68455025a083a6b6c511081a2cd42fd800b0542138c21684bf167a16b414a84c904f635a469181eb063e0fb41f78d6b8b9e324664887049ad30a0c1ff80ff1acb069c1074d638ae2083a005c5970015356e51286e7140d340e2b88d02881b076c2064d59866a131a206c179050610326abc1eb005135561418d231a6207b421b4d53813a03fa683c5a71a0d353e12a89769a9b0fac1ae4d4b850a07a46a3454f890a16aa1e0c00b07da12142a783c10b55351e15085a70b461ad669886b504e934fe1498d3e9a8723fc6608a109a8317dc4f24d3f8522246269ec2a11ab534ee0f682749a73037c0804d378162254a692c41f083616aa5d9cbb30b9934861ff80fe96f30af45bc4d1d808635ea68bc25913c9342626688fe99d7143c21b497799d625dc4c24d078b4610da67fcb3503c52ba609c808b02e125de4c3896904f62ba467f890b0526341c4c189770bee12b43b4876d09ae137435385c09a0f25a413d8d0899ff342c67f898695d325a413d8d07052a342c4858ae912ef22f40bb8ccb0ca225dc60ac4d11829332e31c8cca95d312b42fb876d0b82163c0f0808b0a7e05cc0b884f5024a2ba2685c5f71669341e4b4827b1306341c4858d098a7219d437e86e712ed341e4b48cff930633fc4bb4d038b8616f425386a699ff09ec37387050c1a0aa4148895f19e3166459e4ceb84b62612674c2911a55336e28184b103be1502665c0b1020d332628181dd0a7d330613d83e10cde1c141318c918c1a0aa2641c65503ad301e2588c069903037c08246e38996) (q (ReplayFast.packedGroup 6 0x76c0d54d998a0e366268bc48b02dd00d60488d17006923de14c80bc806b00d404889e50ada23da6cec56d13c904ae6bd82dd008606a208fc2830256047a6cdc5ef0bda141c6834d998a1a2b7a01ac0911a2e00d46cbc26f0e8122ce1728362893312642e0479d870e16442b0855489af1a346ac8436873b03bc5c041ff81de0f3201ac0911a2e00d40ff80350a2202445f480350f3a22cc1ce88b3006a02443cf87a309ad0e760bc81d5131e0a644f1879f0f4602ac03480b5020e0e743194d578122345a602c00b0bf61bda459c1db00691e760488d17006a1e7428886e48f3b22cc59a8034873b1bf43ce89c90aae0fec1ce48b3806a07742fd809f1165135e0bc82830242135c0d54ad185ee29ca54dc35b079900d60488d170506048435c803515360484568817308fe358403680f6953702443cf87a3006a04840b4808302420a0c54d4ad18242044414180631ac210a454dca9b1b2d239e23d85f0835b181458681ac8f3b0a0c107820d0256355a2e4c2e306b900d604889e504b200d20d1c1a3154103765e78bb90bdd036e583821915a1027e0f48599047500d604881e1006a239c4c74035812224a414d80b102422fa40fb80d30122278c4e083770f421e745f4818503ee083c2ab89c906fa0fec26580530b921bec38086390c36182c08080c10a3a036c06e809f00692a6e0538a9a97d302444f34a9b850602946ab820894a72a6c52980bb15e9135e36d84d717d12c0e0b9816b1593018c58144c58542131236dc4dd1809047e05381a8806b047c01a8ac889a71b6c2694d979a5209cc1044d8b8a0216126a1c29f0b52350a6bec29f1b1935de30f83c88dd71bac2ad4d5584e608426a7c27b0b9935362d485f09a8714042f84d3f8ada347e2fc8488999707640a481d491ef0a1c47b4c0d8ce609725fbc0d909fd2e6626f85f9173125de60680f684bf15cc10741a38176298a048c09104be19440d148f78802083c07f81a70bbd19462f98b348347097c0d1865111ed23fe256832c91ef097c59a825f012222ce2fb82591a85131628785091aa9097e0488259034613140f4825f0c8315b45e9425f92aa0a7c2cc8293047604c40588a1b0c6e18e432d8673036e097c15444c581221314310c56d0be61222262cd3f0122068c4aa8621098a2402310c28504b213f445988f70c42138c25e8d7c8c43068c5098955016223dc5178371136634fc12c8641013a18840604641850a190468f48f784b225dc6a748b38346255405882851426096427e89b31a7e17dc51783710c42030404e86411a3e138c25e862b0b5a35da320c2730c811b762b881458252083a048c1a3050a02440f4824b0412043c0a2829d04ea05fc328840101fe010458a80e701c6202c014465183d20a1414e824b04122f4c22e88111a8e04e411d41d783ae09e432988b2828b068c04881450b3b07a412582850412100407f8041053e09d45fb80930151051612588e7120209e46c5409181222cd432840918dba0a54142840101fe027432882a11a6202442888b3d1a4e23dc33a8653028a332c47f82550b39051615085a5090e051247bc2a904f223fa0a2c295050a19cc33a86390ca623dc13c8d11015607641398255041209d408b817503190246142840101fe029c05282a1092205e41428d31080214446938029172602440ec81a5028a332e2ef818115bd1b760d1865117b61b7459a41818302356232bcd4d079119463288657199528461b88bc28caf0a1420080ff013a34fc4d88a2d12a634dc31080c106e22842262c27909891886310861b0c72195c33c810104ba0aa410c825f036d1676142840101fe027426485d30b39365606c80cc9b270cd428384c69997068c5184651850a068c518840101fe364c36e86cd0992027469f895311fe075c66586509b2728c426f86dd0d99364617183289b1f161c59b4d8d8a0217ba6c5c9551b130a4c2624d878c72286a6c2c5f516691b762fa8a308db71b6c36e84f0834709540d14d83863227e26c0c501174d35d602183a6926b354c0624755816224d20d1c5c71aea07a40d1829d0eaa04e411d8b350b3217ea6bac5c70eaa068c6a1c2a1166a144459e8bdf0bf616b45e9820f04e602de0f58d4303aa074405b814b1ac703b407b4d438292056c0ec80f7016e03b26a0c0e905d20f325e6c36b05860d0a3aac1a30eaa2f325f5c26f04e62faa5e6cb350bee350a459c67505511d560d182a11a4609ec4598295055219d437e87549167076c0d1475582423502262c4c5055106e613d8754834706e40d181e9053e09ec14a82a90ce619d431c86530dfa0a145e982750412155c0ba81170b9a0fbc07f809d031a041c05888b28b3b16741074bb384f634520dcc1a303d20a7c14a828304f60aa433a86fd17a609d4104855703362eca0d1c1b9179a068a69ac0b112a12f3669f827b055219d437e80b112a21b9c49d49ff8aae18aa0dcc501037113f60968d62837306e42c28d3509fa0a540f48bd3050a082422e829f04f6171c2f885a30afa0aa41ff86750cf203fc37e861b013a2f344ff4d3591ce06e22c2c5f70b0906e60dc81a309fb02c427e4d2d9a5a18da0dccd350372353e2fb8b369a83083c5e885570992172a69ac9770371344e1518d038d9204124bbc4af03c204844bb833b160533c611486a692ef12bc0f086638242) (ReplayFast.packedGroup 6 0x18a00dcb350036036c36b8d6d1a6a096c2e084b302a61d541bb837d190a33dc10d8c0e826702c43a840db803604cc277825b0dae036c6d38b07165a17040a98aeb043608c44d740db826613bc12d86d7003a0d6c5e785070342059425480db080212242ae848281b72f3c00e8233086e036c07b41a18036037612d85c081b723f434b401b826613bc12d81e305121b5c2f3858f1a623674119801b1a6a35b40d080dd0952036c0b7808b01de1d541be83771ae5036e12d8151183203da00dc6d703c60a2401a825b0266163c6ce84ef0466006c2f38d31034203742548ab3164a2b6c220816f15d603bc06d444182a208d42208a428037179c698858f003604640d080dd047a12a413a8ae302dd04ce09985e8848309dc68a413384b6078c36b85970b2a04cc0558b5503421b544c1825b163609040b74b1b84b604440a8823506c60d941be833518ea19ac19546d584b608dc07786d502dd06860878125034233c2220c441163504ce2cb8133165e0906041808b04820df404c498382ca03da099c6d703c636742cb858704b600d406c823701de04cc34b8b2b13061b56259837d0da9260e0b78b25033e068428a89828d2f006c34b4ab3931e2ecc4d94a9597d2261a402c3ff074d08ce3e78811100a08cc3d14231931e26cc119899e826726bc4f18a2f04f604ca065c2310195260e54a8ab301762ca20d1c1a3160d04ce4f18983052204ca00dc021003602e2342c685004a02e26dfc0b1121536f627085690bb136ee0b58169011612d2065c0cb047b15440fa41b78b3206dc11e80d9021108960f38299044936e61fe83a49b6f07ec5d846dd81c61b72111c3ff0512088a6cec6cd08020a2c6ce4db5836a2f9a6d9c0ab012136c60d281e29b5f242c1238918846709ec1194da984ee0aa26d3c6cd051a10040f18d9d834a03fa565c27b0b9d24060218b0a91fb16441c383c68cef0ffc34c465b890a2b2a31bc17704fa099a2e5c67101fd02460488360855b166c17583cc8447029c07f41f98dfa172c0c7c65304ce07e40c741b78c6618dc133865b03ca36bc0db4217842e284c48084cf145d085e156821711f9074e0f3829103a619dc1114d95851615742ed4b91848e2e42364c6c903a508ee128823a8267091c0994d77836605526adc0f502d90076011801d0171355e26c84e11a0d17f62cc85f08b1717f42c54d4d962e0ea26a5c4371a0e14342f84d178b522e32640c553071207d258ac9e5162a26c260ac1f10475302e0f382029813076c09c829d0dc93016171832c8a87150c1a9853e88df0ff41c0846f07912fa612389b297a709fc3734bc5821e04440b54af387fa2bca5b5c1ef04792c561238984961f01d408b8d16941f0a7c6a648e78ad6175a370c6c90a4d1b760f78b148b57144469e4133961e04ca293c2991901089606f82250a4e04122b2c56f086d13e6020820881232f141b240358122095401a8c0b0f3e1e8c2b28d9d17a6084c107826f04e607b40f58b93025233ac5f5814982920762229cb1d155202ec53e40198032003c05441bd850e15e41fe85de816f0d0c0ac83e0806b159405b829d03d200d41258091050a1e8c3cf869b037a352c11d41bd83d20a746048143037a34ec21b421789a2283a102c2e70659074e14882a2831306242e5418788a6113c10740b78122279404887a30aca096436e82a1166a1c1c2888b3d0b5a163c2ca8bd3041e35bc05b40ed85c635da01acd570069034e21684250b5500d604880350aca1e8c14e82851ab500d65f4821703a6369c2b28091006a14443d184f8806b00d404888d513c60a040f5827303ca17142b281f7040a034c4e083770a22263c14c8c0503aa07444ed80ab00d2037c08080ed16d618cc31b82670c36061c06042178aca0a146d38c090b8a074c01a809111aa263c4f1869b04120a0414c84cd09ca045c610827502ea30543708633042e04120e9c1d317d113e608a8d94892f121c2d541d38122263c14c803511aa125c6d3856511ce13e4282820f131e0a640e986330dfa0f844e444f983da09cc08a85570f4615c427c81d50156041c31986fd0ba2272224bcbe911ce159401a8091131e0a6424b4da78542159224bc8d505020a14104869b17a6155c3cf87a30ae615844e984f907f2074c24b863283a7041c08280ab0c5e052c0e94d9597a609cc0f581d504262e4a6adc1e9027208ec34d8d4699d7142c6754d518082083a5bac2870ada2dd22b2c2550ac9188e1c483ec8acb188c2b285f311cd19be13c82a88c4719bc6d480910c46278a337c5650cde02446a8466f9b52369c0bb866f01222722508c57317a515962b28d5b1816024450889e2981710046054a1192520a6c058809d142227222b2c0911ab61b3426a84890aee159420080350f461e7c21b828501fe31c427d8d8d166e09bc242820906ca049c0e34d5b8122356a36bc29f0dad1a6e104845d04190dae05084d106d60b0c34d80c48c470a6c058803511aa279c0bb81f701a630544e086230c660ddc0808d950185356e4f380351ab5018e0b5817300c635826d7c131047506360bb818c9b5b166411e4dab895a170a6d4c0911251369e01a809111a93696093803d02dd368e277858491ff0dec47f4da188aa113c29e48e78122279223cc47911cd2b1e30b861b068a03041988ac685570dfc1554d9f82f2))) (q (q (ReplayFast.packedGroup 6 0x6820e5c501050a34842fb836106c60cdc0e580a91a7a08d40d6812117c1072e1ff82851a42010c27c8af104de09cc10a401980d60ffc69382851a42036c12a836b0d320fb41c280190446072c150835680330e145b680191ac50dae1428d2107fe349c16e822303960a8424883579a622e4a0e5c1cb16190bbe1fa83f3139d05c60b8835c85bb0fac48083a682e30d5c1e08ba680d7140403581710a760d8419b83e906c614dc06d828503c2077c11a825501fe369405442158be234ec2a741ad84aa198a0b8c06b050a17d42fb850105ba09540d6817102420bba0b8c39d042a0d9c1bd812b052a030c20481710d7e02c437e81a0835b0a8459e81ad03a905c620486c70c1a0e84337817086a72cc44474215850a0d841f4833701fe085405442dd850a17d42fb82dd02420954177c20f04122f4426e8b5e85bb0b7429a852f0a02144c177417184f622da093c28502e605c4093823506ca0fa40e380fe85df314c6288c4f08ca12dc21d84f10d021b4c24742dd8a0201ac14285f50bee0d841f4833701fe02a412a8214852f09bc2f8421589f235445af8455089e150205ec27b1922353a035c0bd03c201aa0e5c06700be03da035c0bd0bea17dc03582a11a461b6c0908b5f04aa083a0d6c273044101ae05e828500d614bc0d6805f00d2072a035c21500d6178c14785f5073a02ac06d85f70a020b741ae809907d6019c02f80f71a220a5a16ec0bd00d609c41ab8d811a510a5e12280f104ba0f2c1a94215815617d41ce806b051e2b320e5c12116cd01ae05e82850a022de42f8806b0132066e02f8067166501ae00e848500d618140d68d3b0d1902f605e85e305420a3c13780ab050a17d42fb8501073a31c407f81cb033614dc12a820905ba056c566832f01ee085409541cb873a0d9c1bd8acd018604aa0cdc3e907ce0e74055835d00d6066c20f8427085a13ac0e582ef159a04ac1e5821581b20e7406181010c7219cc154866f04f6080c1b788ec839712c42a0419b84aa0852061c295175502f628085f10186077c05e412b93ae0f5c4e140bd8a7602ac06d82850bea17dc280825518e2088407f81ed07d2121c1ae82d701ee01d405e839d0b9204ac14b8835115624bc491892506d62482099c29b1599030e28085f1050a34c405580db0bea17dc246827303d607b40e58255018607445c9839d08422de42be8367041e052c204862f0d7a18e408140c3815617dc2808bbf18e203fc1f484870aca066c03a80bd826602f441b855f116a030c30d86790cde0a4448e40bd8526172c22080bd06ea0dbc46e45cb85263444337419b8bea0e7405585c9033604aa2e4c39d04650a5e14b8acc8b632f8c10c8b7c88e311c407045658a0203dc0b8806705ae14d404c455f86ea0dbc498448786f617242a7835c839714042f88011002e003c05c81d1090e09540938087039605ca246c5010be20a142fa85f709070954110446f8d8e183412e4441966220921cec3f507e60fc45024359852a041c31c8c0c86a7264c14c81070c721af420482c910d20dbc4e342c987a2275a0cdc2991599036e142850103d20a7c13a8d310be2168c2d383531a420ffc69380db059219740cd42c9850a34841ac801905910d66142829f03d209d469080930a020cd454c818281b707a413a80931a62036c125823909f2019c24643538a020a7c2f885f50bee07a4142824b04410b26280829f0be2169c6a1836506c20dec1774233852a2b32118c3eb06c908861068549042b1a6c477419b850a34841ff819b1a4e08442bd8436840709e413d882e839717d42fb8501094a14a421b857d066a355426341b386ea0dbc4f941a1914a22141f0882c827f01040b941338bee1a8c46c886f125a1bd44e6412b92262654429898b0dea230a036c29b00d904662af856481ab0ff4473407f891201fc366407d87fa118c2ed406d8c7218040aa81010366088200dc0350036046409f806d09121b3422a85570802349c1468b35162a01f42f685e904e20a3c283850d03962bfc0998d6d1a6a36fc06a8463086e079c13b82a5132e19d41aa834b0cbe30fc62684e7040606841b8818502560b2461941cb86b2265c031407d88aa100414685490b060e3407f8671039603c407a82151a6e01f206ac0b1125101f655c8ac515a62bd452080c9006e013406a8cd10c2601f4178830f045a2bba10acbbf08de2e6c0b641cb960611ec25a8d7f1b7504fe59a8119003604fc69b8afe827f046414f85ef042a2cd400d835306b6313461f81a10d1e2f9c09f8b0d153a28b405f837114b6022c4f741a185f6315a08cc06d1b3a33fa065c0cb01ed013e0278ae50d8501b659a801b1a6e01b206ec3ff15e1036e0e5822e80db27945d98a3080c70074342843680372cd400d825b184e018c63386d701b62bfc6b68bcf043608745f38b8100da358206dcc670bd204641a9835b17ce313461f821b0d1e0ddc4d7406380c6006c12d8c270b32165c06d8aff1a6a0374259875506ee0df462640dd95fe35b412d8c2701ba2f9c0b882190739037611b8ac901ed036e0558bbf0d2e2acc5f382191701018e01a801b0802122436685690aba018c36b825b01ba068400d849f046204cc06d423195da2bf42f48d270a0e2d7421b8add04361dfa0d0c01d179e036e2f48d271771018e200828d0b3216542d885af0b96) (ReplayFast.packedGroup 6 0x221a05fc5af163101b614a827703ce0a8c0368672808b0de4058804480f30a541d0405b8502133434b404587ea2eaa017c29d01b5000e01685b50b5e16cc17884af005e000c022805b02ae0df4607406580f2046c53d405b8b660bc4257802f06fa02fa022c5b30b5e00b401782f1008a330c619816502ba01e45388bbd194e00c416b805504322e2a022c5b30b5e00b4017804505e20c3c17a806505ae29ec0b2805a80cb16cc2d7802d005e011418781a300ca057c20a41a38b6616bc016802f008a0c3c54b816518c901962d985af005a00bc0228395061e01940fe8249148a05945c040658b6629340b28bb0808b0bc465e8d01008a01e45478cd700660b5c5d08219034601540ae8bd8808b059462b400385e20d9c05f804502be05940ab806505ae0eb41918c57060e330c5de855b1716199410c8059082e000c02a432397ea0c1c609402f8b6a16cc321802f0646304c0a98c56864712a417882fb0a160b5c191450b8a16055c6004323864603da254cc0f02a63132017c64305e200b425485b50b5e16cc324850b007e057c354802f0f8a33d41c6824901de2e72017c5b30c861924285816518ae190c2d986490a16059417d802e8c9316cc2d786430c9a19243338bd902ba315a333c5b30b5e190c32686490cce0c54029815d1899199e19185b30b5e190c3268649149a10560ae8a5a849308641248665082a19f4336464d9a0233d418a8323152d192601685b30c860bc416b864d043212a40fe84490c921aa41c68249082b199c33286e90cfa1052326cb9d17420c541918a448c9300ac02a4643895e18a6178837c8c3b187432446138c520172285c50b0c26335c17f8ce68c270c0c18a8ccc8a172a3c54282fb14f501160228ccd194e0c1c66b431b83f607f45b4405b98ae016c61f41a3861e315a08dcca7061e335a05fc0bf14e22a3c1838a84817f02fc18a830f196102fe65e830b19cd01e603c8a8f05f232f203cc2f5060629c202dc2f5186501160228cbd05e6339a022c2d905f62372017c323187d00b602d82f10d0e16d42d785b3192e322c254802d008a010c01f8b47176a298c28583030c8631e45b982d7017e00bc5c2402d91de298c18a8303190a31e4326831b06a22a8405f8c93160e00b402580790c2635e408d890080b716d42d9869d14c6016c0778b8480b716cc2da86870d3a298c1918c79191616bc64b88fd02ae2fb423b805a817f01d455081a3017e0d446424901976a0574613469d8b6a033434385b50b661a7463c831d05ad23f61cc8b468d3b16cc2da88fd0d3a2fb247ec5b50b66054c613469d8b6a16cc34e805111f91a1e2da85b30d0e309a47ecbcb168d1a1e2d985b518de322c2d78c971202298c55b86870c3200cc47e8153160a2fb2480c5b30b6a23ba47ec5b50b6631bc645830f14c623be0b28c2691cf31e417a8c6e91bb32c417a8ccc8ab731bc6618bbd17162fd410c81fd049110562ad8415026d22ce6398c69061e297a43bcc0105ea2fd2431ca6d03fa297241bca4705ea29221edc3db10ee0da444143db86ea0dbc4f842c5858a0f6a3f7c37306f221ca3e2c05319ea07f46424755978e0bd45de474584ee1334525420d83d2092c106472383da33ac5f5454d84f613342a6866e8acf15b42b346dd8a36182c36046db854217aa36ac50d06b9027e126809e881b093c20646d3851636f2361c2991a711ac612786dc8d570a14391450b806e2d5a0c0c50b03011a8e0188052887b09ec21e469787ea2e8a347ca6906122a1a342c2810b991a061f983f10f8919c60758ba88cc719743db83d10f69097e12c825e8cbb0f541eb87de826702c4099462f8506043c08a82088c0b0654204460187e60fc450145cb92920f444a745c993b20f444f0457d852a19ba26bc43702fa135a2bdc4b109bb29a426e8a868acf0a1c2ef420b84de09a4105456588de102a2afc021002602a2278c10f09e1153e20085de8a630a1469044f9862232a2258c4b119660be466744f1822606aa275c4b114d2137617b8a7489630c141888c9a891b0fcc1f889c4890f0fd41f887ee890b08cc431445781b20f3205cc38901711106149866e885b0fcc1f8887c883f0fd41f889d8878308d40b74385850e2b7c2ef4237846e0f1a10ac10f0429040e307810285bb07a411cc29f047102e60f586aa80230fd41f98886801f004400780b88593265429389e0842b04440b441cb88ae34720e3c29f0b4630520cbc0df027d06566ae810482e308d40b6413f832a041206dcd070be101c60f486b080d70b244ef40198bea17dc280828501b601ac69080710a6214ec09f822303ba065c0cf8d811ab20fac00c8363050a0ffc6938b01074e155c2bd856705a622cc1718437042a04541478209048a05c43d4825d017a19cc3998d870eb505c61fa83f30fb104fe1428d2107fe140409f836107d60cdc6ba80a8827f0a1469083ff0a020b740b8412784f209ec3a240718a02006403580db04aa072c1bd8535024e01c41f5813e835b0fd46a741a18a4e214a09fc3ff050a348458083a70af62e52038c3ff0d320d9403881ac824f036c0358019050a09540e585351a42049c0e3803d027d049e28085f70bea036c035801904aa0a140e585351a420d9c04e83ff06ca0f040938075034210241b5c3f506af0fcc50c41a18d82186c35f86fd018a)) (q (ReplayFast.packedGroup 6 0x174634800501e6096c01d803080bb0ae402b82bb00ca327402e8039000a04d4289852f0a46327c650843b08ca123c36880e11af22fbc5a4814b0d062eda09ac2f106fa0172070c2b900ae0aec0328c9d08d60014077803b170e03845a4406580ae001415d82b902ca30a202ec0570072002400282f10852108415d82b9002e32640b38c6900ba12d41d1815f02ae16cc651815317de32940fe821b0cce0dcc3b6820b0f05017615c80570576001401c8009002e059c634851f1942055c0778bef170e2d2401d847080af002417a83070cb6015c01c8009061a0bd400282f108520aec15c82bf01de30e429a83a307560f2432e405780120c1c18682f50072001417882bb02ca331c29d837c8073001407a80090076015c004800505760ae402e8ca7061a03bc66c8b9716b2057c0ab875510ee07ec01c82190d59017615d82b905ea0c0465f80ef02ae2e2c5a78b7b10ed015e15d82b911cd00ee00483ad05720afc402865c8063002415d880b0ff60f5c20787ea802f0aec15c8017193a0c4c64c401786020bec6554009800a0ae417e8009006205941794009800a00240b3815702ca0bf460e8be3002e18f433e805d01de16c200bc2b9000a00240b28c2d02be2eb40b38c1d00722cfa004c2fd000a0ae401d82f7001204dc5dd40098012061417f82b905fa00ec17b8cb50576005c012818b0152068a004c2fd0572019401d82f71612015c234814d17760544004863d157a0b8417e82b905ee001409a8cbb076e03bc5c44151857200dc5a6414d85fa0bdc00282b9026f056c6164135857204d40a68bf2826b18f433e805708d20ae409a81b5196e178465e403b85720bfc17e8005196633e42218c4f02c2056c0a88c8717ae304401d847706422aec31e867d026e03bc5cf4321802e00940c2818b01522ab2032c0650c5105360a88c2c80cb0bf40a6853b00ca0bdc627414d85fe001415c833d06420e440ad8cbd05fa0bdc5568bd719f2062c0a6439185fe150a190c2ff06410cf60028b6d064307842a142ff85e20bfc1be852f19fa0ae417e82f719790bfe295837c85fb001415d82fd17f2054461b42fd85760bf45e0800501ea31cc61b8165199e03bc5c78b530d5e346c34142fd857600140ad8c3685e731041798c2c82a70aec15c869500a5053619e873c806300c465482f719b900c617e82f31965001617f82b9057600140ae839105720aec002815d084210a417884b5064205341d283a30b6610640a98031000a0aec15c83c318591066018800505760ae42198cd519a62fe42a38af7043611d420c443385f232ec65c8bf308e6151c57b821b0833162c32543c385f230da190c42105720aec002815d08520bc4219414d8062001415d82b918e60be46354065857230b2018c2b9057600140ae82f1085e10a42108303061e106425a846d1166019400183a3194a328c01886a90cba0abc2718321193d00c62a3830f06060aec15c83d507ae16345f7814d176e00c422483c303fa1baa236c2b9057600140ae82f1084210a420c8433896a16ec032441985720aec00282ff02ba0e4629a806482bb12c41818319061e3272002c2ff000a0e9429a839102b90e9615c82bb00c90e4615d82b90d3a0cce17a830114d50abe2b582ae85ff15fc17f415d85760ae426e400585e210a415d82b9000a057427586e9150d057615d82b9000a10a4178815d05ea0c343748a76864310bc2148421086620043e784cb102100160ae842f0852108415d8433000a0eb419082f507aa197440082af0f9e138c40884cb14f10c86178837d05fd0abe15c82bf1b71082e105846c800b1c8454583a50c261f7c0ae839105861fd41f887f70e12108421482f105720aec2758a87096a111c17f836714ea28d4157800306422a3435e86c108e6151c222860b000a12ec25c8518800b1b2c20c868b0666001417046138e420ae415d84eb150e108421482f1096a0aec37f43a5884210a4178872105720aec2758a87096a10bc15f83a507fa138c54486ef0c251c860ae842f08420aec15c82bf05ea1c8432e83a507fa138c3098a788e43108421482f10576057417a830d14ee12d437fc2bf0ddf000c1e3465d8cba1fd41e987e48dd30e8c03246a985760afc1e346138f921fdc26587fe82bb0ae452882b914d20aec532830114d6058c0a9815d149e20dc15c8a5d05e210842148a69057629941808a6b096a019400183a314de218c309469d94ca1a1e1868a7685ff0aec15c82ff14d229d41798a7c85ff0aec15c868705fe0c2c64d468785760ae465482f91989181614c86048cdb12b419346678ede1e1c10581e90475196e2bf82bb057232641868cc702ca30d22bfc57f05760ae432d466586222b42309c21b0c25196e32d8a6505f6299a32dc30705ea29ca2bfc30f0afd011614d804487670aec15f83b28c9b0aec15e837b0b71192615d82b90966022c19546438e5200d43b645cf8c86173c3fb464387a21f9c2e7c3790e4116e6280835c8aff0aec15c831506063262059c5b90afd0206233830d0101013602680b28b6b072c07f455b8af20832285c281099a0fd42e742cb80760b2a254c59b078d105e1b78a14882b01445e543238dfe270a151c2bb0cb509263778c7c8347068c17b83011549068e551830d154d046e1b684cb0d2d036e06d88a309a2220a06dc4cf099a) (ReplayFast.packedGroup 6 0x44404e8db109ba08546268027057a1d2413b83a0804f009c21a85e706960d3c10c83ec842b03bc078821484130fac1aa83c68047044c08a8275054210c42118023041113761da874a89af00541458113022a09d415085f50be60544011c09d084e201a00ac015004607ea263c2791b1112ee399872b04f6046c38e4427884e1cbc259c36f06f21f42213c72f0eae0ed650d80b11a590dd612984ba806300c41e5431b848e08ee13d8ce90b9907f60888115053e08ea016c02d03fa1cba11cc3f5080d00b612d802c83fb00b412d81fc84330f3418f40bd87ea02f20fec7430f5209e440384770fa907ee1468401015203fa016c42b084604440878215005a36ec077808b04721cbc03a87bf0f12201c1ba88f701621d5c150811102262dba016cbc5005a16dc2d984af042a044408780ef041e08fc10d875f0be61ce42188423021e13942638c5d175e07f4610402d978a12cc10a80ef005901566138111021e2e045f38bb11682016410c81fb006e1b7c02a8c670b5e3192016c111005a16bc6138b8118ae2f9c6338b41076a31da016c10f041e16f4087802d00061d8418d8bb0843f0a0408d421b89ae087c10d8b76843f087c2138bdc89af30942138b7e898f1e342668784898b091c12e40d58862108c57980d50516139a25dc0eb188d12e61468d308473044408a8238896316a459e4225848e0892243c4d50bde09a413885dd07d2131a03bc37300ed12062d285e887c7140c2f8439f8af2346206dc0db104620ac265882e841303fc20084e2834f0ccc53241a586820f8c1cf40f981f2217207dc40101fd03e607d89b701f20546200815081f7264407d89ae81f326bc4c8885d01f226dc07dc27b090103e642e89af01f203ec4c88785090e232405389a107e60dbc23b8409018609dc36380b112c2183448d825d048a06942b389b4834b13840d281a7000a0822247c5791ad206f2243c85d132226bc13c8481934211de1f9836f00f111d61f9829508e713442354471889e3522236c5a50b420ae2235c27b1ad511a617183c888c7165c2ae84430bd102d60bc80a5016a1bc2224c38116750cfe0b0833e8887143428382b8884f087410c8be484372dfc10d8b70884b006c3924089811202140144301884a09340f4842708360c0221dc28b1b2a1b4c2ee84d905710b2e24085dd097a0722026c44b009a2b84165443784f6317a219c3f1080d06560ca8404885f010c0e58d7b08b6177a002c0050e4500be002802e8853001426b4385800a0e1203ec00500f904660028118884300146ab4419800a352a1edc00519d50f0e0028d98876f001427b43b3800a366a1d8c00517250e9600284c48737001435a4391800a35ba1b9c0051a0d0d760028d46867b00143534321800a1a32180c00518fd0bfe002859285fb001458f42fb800a2b9a17bc00515bd0afe0028af88577001423141c9800a072215cc005086d00a6002802884db165c2f441538b5a13b458b83a6826f014418183b081c318dc33a405d81fe0e9c1d480430a49005e1bc83a0801309cc1368208800b054c09b80050cf619a4004840a800b017409b8005002e1d6429c80e11031005e09b8005002e2cd407085fa84af0a5409f4153826e001415c815304ad0ae609b805d057e0aec1e480d91a1e18e435e82b901ba0384243800908110bd62b6820e85e70de42b242e186f2102a15ecaff1b6a318a157c3f50d09095e3f583d10ff5094636e840a841709ec37341d5848e09dc364852680af0944381401f87ea09ec03c400986ce007a002c64902a6015c00280170f7a1f0c3da85f3001100961fa827b0b01007e15d801f057a009456a835c836b0f6c1b687ee83470c14533414d84a605320b3c40502c31894360401781c2059c00b41578542055a00bc01705760af4280836502c202ac1b380c2831700646c641838bea35f20b3c3f507e61f720b0c2bb057a16e20afc4df0d3d056e5fe85cc82af140c0ea415385720afc4024151851a03fa0a6c1e9053e36b209bc0050f761924405413584f61842079c27f1a5619fa070c4011a4d027e12b862a8013002402b80050c921eec3e183f10912027c2b682770ec5027e38d837900f100263d180570f660abc3cc83f1001200143c886cd09920a343d3871906f20aec15c84090d82186c305851d09160cac03a893480af015c02ec0091a4d015e02b827b00ba1db404f876f02361d9a04fc05d000a1d8c3b683f504f60aec15c84ad064e0d9c03c405d8c92001415c82bf0f760ecc40283f500ba1ed4032c6bf0dfa19fa02bc27b076601941fa82bf174a027c02b80790cc60aec15c83670cda173a02bc29507ea04fc06f8056813f001432487b680e30dbc1d0406583ee190a02ec663080d015e12c805703d210bc012828500ba01c410481210272060a02ec29f013d015e1d9827b05720afc3c1877d07ea20143bd803b87a2160201cc36f081100c606c8d0e8013002420087b280131e8c15c82bf006200e43cd83d1001100e61d987ac806300c43d180170f4e171c1f7842f08420ae43cb84e3099632d420186bf0dfa2afc1ff879907362d8a018c7a3002e1e9c1b68796802f00143268790801320143cc4005801200c417d80570072005c15c800502ca30aa01cc00900620c0402b8039057200ec314853b185d00ee01c85350c5100c615c80570576))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c11c872687870f0c11c87cc87870f0c11c87f287870f0c11c897310050d2e2f9828d08021b342448af30b6a0fdc1a584270fe50d2e22a82ba837f02cc2fc8bce830713ec136416782ce1c9c3d08295030619cc01a8da90ed5060e1a587810f420a5439382b7056618e4350810514360ee406c87530b0e015c4044167837e0adc15a818302ce054404e8795052a10bc1da874f0876101c21586bd0fa61114130801688770a541a58779056e0acc21884190eca09dc20586bd0d8e18e4350860d020a0ee415380d90b0e0914381442f86f21f4c215843109d61f5a215c2b70566101c35e86a10772161c2fa8b3682cf060c0df836f07e60ac415a8166830706fc15882b50e3e0fcc0c1816782ce05420c1c36d0e5a0d2c0c18712837f10ac21a842f08561c9c3e687a110120f0c4018035069606fc17f878088571cd43ed880f07e60dbc15882b705660ad421d84050d7a1afc350861707720d042c380a10e8e0a2407f83ff08561fb221dc80f07e60dbc15882b502cd10d61fa83fb0f990fde21887e307ee1f32218c3f107e61f1a0dfc7e3037e1daa217c5c5084110ae1f884070d7a18e450d8b3d0eb908e615a82b70b8a0fd420986bf047106fe2e282b1056e0ad41fc8559037d109e15882b7056a28fc35d44258a721d4a211c28d080210bc0a84421856e0ad435d4167813a059c1a043db85f62cda1b9c2b7056a0dca1e1c27b07f60ac415a83710996151437343bb83d2092c37943b79b22114419643b3856e0ad41f2863b02090ec613d8b50870b165c59d437387f6132c21e434b856e0acc06f83bb0d4a18ec29341bf837e13ca019c44b061e00ca182c5570d0909ae37e81ac83df00d444f41ab82f209ac0f781ab09ca010400e42f9860a32fc17c8cd8860b0c441828ca6867b137c2fa86cc802b12a41ff8699066a00520cec29d03390cce4c28a1d0ab228c201cc3f300710c861378d3281fb132c07e411d8dd60472180c47b0b6612d206bc455097e00a200ac01501ad0af600a82bc85ff00541994077802a01da044c01501110bf600a844285f7005423642cb802a0b2a17bc01508750aee00a8462857300541804005802a0012017c015005d0a8e00a83b6847f00541c2407d802a01f208cc0150231086e00a82a283fb005421041c9802a0eca0b6c01507b505ae00a83c2824f00541a54113802a0ec2088c01506e5043e00a833c81ab005419040c9802a0bfa059c01505f901ee00a82fa80b3005417b4055802a19aa01bc015057500b600a81c88053005415c401d8052005606a8435021e05ac089805501e2095400a80b318ca2d045d88b8118ae0e6401b80c8802b015412d80f501e2044c0b580d5005a10ac2118111021e005400e84b505e22d045d88be71702315c52d803700b201ec0938647187d0156088810f01aa05a4077811302d6015406a802d0c5e044c212877082d70354088810f1ab62f12089c0d5005a0a2469880d5021e044c01681a9013a13c4088828f02d603d412d816d0a5217ec1508015084e1c920b5c4c901aa10ac2118111021e05ac0b4852901de36ec2d9823f04361dfc388801503f9109606a810f184e36dc5a041fd8eee12e43c6412781aa00b40c2810f14b62ec431f8c32822b14dc29686cc81fb0fec23540d58976077c25d80d501fa045439981db0f5e049c23b87d8822b045438a81150f4a03f425d81db00b61cea08ac0fd09760a8429581150e5612cc00f4115822a1c2c26684e2822b0de400f40fd884a045421580d5084610d425d82a107361c9401a8769101a1e7c13d85fb0862200407e852b0e7e07f43bf8247052203cc3a287e10aae346401387f089c71c5414a84f68977150c29180d50862108c25d825b0bf6138c2128519013a109a25dc5230a9e150c06a862f09761c943a8879f0efe1da4058824706b112ee2ad856b003e12cc25d456b8f4a1c54022874a8ab71ccc3d7875b0eea090605882408a9f148c144829f1a61150e0f085228a570a24698452381aa148c2a7854301aa148c2a781270ab614ac6c487368ab736243ad452b81aa148c295854f8e661c2c38a84750e39148e06a85228a871cec3a5810d0f2514ae06a8cc1024e36243a64523886210ac21184350e4a20343a8873f0dea1f2a02dc37900b5073e1fa81cf0cfd1466089810f051206ba27bc72509730fd423540d589ee005425c871504b6035438782770e4a0a3c15486730cf618e4334810703fa1c44123851903be1cac5ff871c8a330054386871501aa1c3c13b828f02221c440f385f3147235dc5f644f7802a1cba092c1251b3d12a61c082eb0951035e08c82268193032406b40b789a202da275c56b1a3d13960ee8d2e84930a342a740338066092226ec2951a0619ba26bc36701d90cce2fb858504a6166427a84fb023216f20e9c27703a50c0e18183328167113c059430986121992243c0eb1a2d035614380d483fb16640fe44298bea121a1f1c2a107c51066143855a817f113c05f439184e20e420c7c27d031d074e12381d283af0a4c0eb43b7876e10a21d9c29f08310d2e14f83b2857b11b42f64225870211a210cc5f315e50076145801c842b0a8413a40d5822a043c36c4027852a2e4429340238b0e089200ec4df09e1005600a828b0226045413a840109ae1b3426f802316ea03540a884250d0212cc150801d051e) (q (ReplayFast.packedGroup 6 0x289a209c4010ada09642b38d6502a103ee1938413092e03ec231832702ae2cd42f9844c85bb04e416e449781f6118c0ab834b02ae0c9c24b82791b12253224bc8b105970b2c1da447b818601e40588279116111b647284c712710d2e1468219002503ee0ab8401069611b4150828d02f209d42318327167a144421780fb03b2027414a80ab178511b62f986d305ee36540b685950db50d2e231815708020c9c1a58a0b07e6030c058894c86970d2c0ab446382ae0c9c4ef828d0be608644e883f108121af431c8a1b166a249a230c401069717cc1a5444d91f209e4226445197fe09e435f86c70ca618340c982630cdd064e05084cf032510f627084d9005110ee09e8503054212bc2fb8cc90bd6163c06a442f845e154424b43bf895e0e3e2fb8bcf166e14042c780d50a7d0dce267851a82af10bc0ab832711f628a41df89e082af10bc514843b13c20e3c14a81dd02f2055c05581070c721af41b98326871f10bc193838f14510e8e50d8639074510ee2178327141a28a41f98a2b06f2278406180ab0162253c0ed85aa885f10f4217843b052a11446858a2688a3289407e8a06887710bc21e832708a210ea22bc5f71b551146685827b089b11dc5054443894a077c0438b42887b10bc21e894b0bca0c9a21ec42f064e09ec14a82a90ce618e423b8a1b127110ee217832707ea09ec2098078885f10bc4ef44318542062a217c42f1a1610c221ac3f5081235141f04431864e276c4e3836f13ba132c34b8bff00b609fc35f88d312ce1bf412c89ff157d10be19389db124e271c1fa842986de00863078a1a801b0084006418f8dfa17140c78ac0884b045c230441386f20dbc50443d384fe046a1dfc27908ee28321d9c367068317dc1a0438f929e286c31c838e87471af401c438f8d7a0dce01c8a0c835703540d5434984b213f219bc29307410c9e19b8349064e0cdc200889706972f3c17b4341966e14042c78bcf01aa0a8c251853c866f224c44c833706950cfe2ac80bc866f0cdc1a0833f06972254434827b023621fa19fc29b07ea21a413d887f067e030c08383690c6618e443a86fd0ce606b415388970aae09146d5433f87ea21a443f850104f60a6c2e280ab0a7202f400f84b90b0219d42ab836706721acc2098b01071e2222193c32711320cfc1a4c5f3112d0cfe19f8341966a20f219fc32711321b342648869104e0b2c0eb4327864e224a19bc5f7112d0c9e434882708ea21fa18fc2bf0de10b1e13d82c685d70a7c2d483c2857b09a42f784c305790b5e2b6828704190ade1fe80370bad0ad612c8573095e170a159c55704190ac61c38554847313d42144209866a0fb20b3c5fb00350086010880905d6008410487e302ce08e43f987a1056a0adc16b880f07f2171422286fb07a61ee415882b30cfe353c3b58557073209642e18b4f063a2d62175c02104121f8c3d082b5056e0b5c40783f90b8a111437d85f71596200c26587cc84730bac01082090fc60b5c40785f70f4208e43b5867f0e0a18345ef84248473008411c42eb804225cc00d872685af082400942cb813a054215dc45b0655082601087270f42112c40785c5056e0ad43e6843506e6104c40186331436342c3a94087810e1ac4041801c83f712b41bd8423064d00860b3842f067e00841a041b197aa0d2c0a84021802610f420087ab052a0a34218842300420fac0d882e319e60d4c0fd81b30bd217d46d980c283f70ac415b82b50a020d3c0da8a3d087506c615882b705660ad451d84130c66041c0558231009e115c1d9404f8bc20b2a010c0210846004c21e840107da0cdc19a804f05c62cec044814f85f60cac06bc44f089a0922027c013087a008420083ed066e054421182b1009e2cf41e583c7041203a41a485e9003a17d405381b503c630aa027c013087a008420083ed02a20cd414685a5005a17d420083ed066e0df4211843d05620acc0da8c9905ae0bb400e8b4b014e00f407b8a671856078c0a781b102c62fc40278caa8043108c009843d051a1004158838901ca0fb41e483cb02a20cd417182eb06920d5401682fb06a606cc657855f0bea13841248cad074632ac28a8812802710042f984890d9a2f3c17b855d0ad2035c15d83ed063e008400981fa86831fb41f883d707a21f0440b87fd0b2e25cc40a82e30ce20f343c780d90c0a0db43ed433f885e110c22587db07fe0cfc40a897305fe17dc3fe878f056e0acc29380df0c6a18246c783be867f0db41f982b1056a0cfc5ff84cf0d7e1d1c30b82891aa60d02225c28d04310cfe15882b507e60db419f8bfe888710bc40b8151013a1cc43eb82b1056a0fcc1b7834102c21022217c3f50b8a0adc15a84450d7a10bc2e283f5056a0adc2228673086d10f63fc83d10fd110be2178408887711146b3442f8e2e0dbc3ca44218bf202cc2cd84988697072c12441678696059c40443f78b520fdc5074239806a1c9a0b3c34b0472059c40b87ab085e1fa4210881307b717d436684d509b60f6a210c29507e2108413080170e6110be11387ab0856204c2bc85630aea1dcc17e8a0f0f16091c1798730885717d4366848909aa00dc213c4fb09010fde1aa83ce873f10041cf416782ce0d2c3fc4239847220221e1c5ed0be214042fd434b82ce0d2c1e187b104721e821e1c3c30ffa203c00a87ed07e2108413085808787) (ReplayFast.packedGroup 6 0x34009835300a606d402f840b0d7e1bf428c842304420544052823080bf2cf4006801306a610b40da840b0d7e1bf428c8401084608840a880a5014e07cc047801d05da0f3c1f5861f0daa02ac031805f01ae068c242408f8712188c1e780d106aa0a5a029c00d01b2066c1848bdf027e0a5414d88348027165c4b9802b06fa0144009879d0692096417e8d970be101462cb899b051219c407580528057165c4cd82890055004e2cb899b0512004c015cd41070a113402840138b2e02b40098973001a06d401582d10a56023c63d840b19ca32a435e86bf0c721bf42928d0f043a215c42c82c310a9023e0da83090a7a102435f86c70dfa18342928acb0762132c07c8247109900ae4b981b50b2e02b40098707001a0a240c2802b014e003c07f851b0d12051c06c80ef046a13bc05c8c7b19ca300c5548b1d14fa2bdc047861d014502e60da83090a7a18144298861058e2172056c99b051203c4056404b8bf60df40da8ce6801b003400a800d0b2e0a244cd804b015b0f34029c51b05da12a2025c00d0b2e266c14480e9089a012c59d805187ce03fa025c00d0b2e266c06c801312e60df40da839d009602ac081404b81d2113407783ad00960c7c202404b8056061402584530246011c0298bd5059e0e2c21c8abb0c7a35e437686d100a2119c24985890632151c540405199da2d6c10083990a8e0472025caab150602ec591400d80a2066c006838104460f2417184f6801b01440cd815104e20ac402880b90442054405380a5013a108c0cd833d08020a240c285a90b42169402782fb087a10e406b8249037e117417182ed02560df40d9801d018e0034271861b0cf2097419183d71302091c4d5400d80a6042c122825d0cf2186c06080c500961a8c55d863d015a0032158c051017208840a880a50846066c118827187960f341c482ed089908c60cd833d0802171c14481850b42169402782fb087a10e406b81bf05c60df40da8ce119be337458884b708ca134a0dfc65707920df41c481be83e70e1c1e782ed003a07cc068419b81d20394226815081730144200852301d205ac176819b0171088626c8049049105ae200828902d61434124843d009e0ac205ccab506ca16842d28335087a08fa028c28900a20ffc11180dd044e13dc16680ff014a10145c6840f16320ba4291405185120144110839d08f602e42808d43013204ac0d982bb064611bc204409986f60b8c04c40b981720884144839d00a214040c5801904de09c459b84810b420a8c0968ae904220294053844d1b421014176836706f60f2409582310156030a15dc3d7144617944a3422197be0e7420a82db0442030c00f8079016209dc488422180a217ec5ef839d082a0b6c1448417048a088415d8b61048a0484315874100a62d7c227845b19de32c41868606857709141be834f057508862f482210bdd105e2fd8bdf073a105416d8289082e11c412a8c8488e30df41a782550575105e2fd85e90bde09bc24144158a7e102435e8639143624b2179c379082d014614482f3048a014423d839d082a350c17c823301622474123890e882b0e74099892c85f300640c58b37044309bc110405185f22f7c02882db86f20dbc2a740518bf60eb4673837d05c6335c178808b151e014416d86910c3210545b242f98bf60be417985fb0a7e0914673837d05c60aee315874101162d7c22782ba85f313b42a18d0085e70bcc237839d080d0bce17984ed0a8634042fd81e118a90bce144839d0172151417980190a02062c59b848104de09c414785a1054604b45748211013a11342ab84711b42116c176836706f604d40ed82f913f90bce1798bdf0a9e0dbc2b2454f942e179449e454581720a242a280190a02062c59b848104de09c42d082a3025a2ba4108809d089a11c46d0845b05da0d9c1bd81db05f226ea2a2c5fb04aa322a2a1c96d13da15644eb453f86f20dbc4e5449986da01e217bc4010b36126417b41cf87ae073a295c891110e21ec16183d70a5514f643e83d710e514ae1b48ca88a4b219c438867f108d13de27b80dc8a3314644524523851202e4254451b87ce0f2a28cc84f0cfe223a28acaf1162e089a27bc525044d13ce1e98864894f2ff433f430987ea0fc444841a395620c240d18c98893b12742538028893316442d6813a83b7102c31380c4827710f4124411f82f2076c694813b023e1262278c2ed079904ee12a81db0242020c09d44e5886e19fa271c09d12ed10de382860d086d015e2cf80eb00ad137e1c38b3a85a70e0406e83ff0446089c22d80ff05a602942028468898711dc49f440581d2101225dc37912f112ce23b8940895b09ec00b44a981fe1136052844c89470b8c3384499814a007224bc9cf138a19fc4b2423b848e156411d447b87c616842d280d508db049415144638a06002a202c0e500390d86442836d11410d0e171832a837f02241954099813203a432b4157843a181207dc4bf06c100e601c80fb02ae06fc51342e58da6043a0fdc3f307ae0b0c202816182c20d0a01cc03901f607ec0ab83271b0a0b92038c29507e609e403842e585ca0dbc23642e588da0fcc23d41fb867a055a01cc0fb02ae0c9c4e3836f08c6234c05080390d7e185c4ef84eb01661a7c4e884c906860b0c4df82e503f5118e0af89de889b029c00e40fb82ae03ec193801b0be6))) (q (ReplayFast.packedGroup 6 0x8ec13642db8bee166418641ad84320fd412c82db0bee060c01c832307a20f544998437035a36aa191c295027e036406f814d068d0b6e10c826d803e0b6c1aa4257802e251210cc8ab0432249411d892b00b620d210cc8ab07ea20d402d892b0bee060c01c823d0d7a1afc31c86fd050a149c34282b3122507ee14a834c83a71b5c48f418384b2060c5e4826d09ea04ba0cac36903f505e60bc8195013e01620cac1790446003402c8413125e211421985cb12820a541b7819501b2037c0e9417980b205e461e80390d56086448f85270c7219cc2274219850a08620bcc05902f2144c69f8323084e24ba0bcc17908a225120bcc1790c4222da0bcc3f10c4224bc422846512b1016602c892d04f6130c421405984ae05e44ad8059129a0f44207894682f3095c20c817912b50aae6c782aa82f324b44a6817907e624fa0bcc295027e037c0bc891c88331064497800d108a109e45b8279096510661cf892d128e0fc420386c70c1a003422943479152109c48b425788ce095c4ab895b00720f444a38419127e0d1c48e425788ce256c01c892d127e0fcc12b80df0b3a24721a3c3f306da10e2170c2e1068e15f2233c46712b51146492883b126e1144457446792ae0e7c006892d128e210c45a83f108cb0de413c807888a715f445a444f925e15f445b443981be1812219c3f507e22522213c27907e2160220dc55303e9105e20d8d60882b0dbc25d440f8bea180a0d1c1a31315102e1e88980831b09e40c6440591e60f5c47043b1914a20b41d8888487ef2294416817b1109027e2b9809e83130f3c2778b2082ab079c13e867502aa197c60541558b8a19cc33a81550dfa06220fcc27f0b8a07e21d3c0e316d50d3e1a7808f874e023c18743a7860e0c4c18a8a6a869f1a3c53e42b79a9a0e9a093c333192d01de2708575049100de2fa823900ee00da088c5db0bba11540934041851a10043678040806f08e42fa82b7006e136c088807a80b317d4213805882f308e42fa85d50b4e05e2158c5f3056105f61a7817d1b250f3e14f85fc87930ccc37c42b185421bdc2f6850905610efe3188526876f1b842be411182221ada1d8c4d107c2320c380416b88fe04c2070c293048e079c070816a87330fec1cc40fb8bb6177422a84e7097a03ea187ccab19ba0c3c53f41258516138409241a78af605740d343a994aa30bc1878c4e87330a4c2394363851200621b0c85706f226821afc93d1282142c4564355814620e203bc41b00ed0d3e2b18575039105e62d1811100f605e203bc4fb00ed0c1637e8304866f0db419b434991b6046c46b432d853e062a0fec24909c213640fe86b7039106b62ab81ac864721144218d3f10810c7e05084cf0a3a064458780c4861b12bc2e042f98a9a285217ac51101210bce1b7843485d304e40b742e5866202ac277809085b70db41b7884085a70da41b78820859f0da41b7887a858f13bc1a2833101210afe17182be846f08dc1e442bf89de052a15dc27904f623b200ec2bf00390ae6179836080bb0fac02e42b587d60fda158c5f305c90a5e141866084e309543a0425d83c20efa11ec3d1086508ee2fb82b48463096417a4223801a00e20c1c5f70305087614e82b880db091c0364215852a344a02ec3e900b9084606c82ac841309e42c041f3801a208a02cc5f504720a1c0f9805907ce176426d807b05f615520f9c28700b2176a0f8c3f307e228020e9c91f029a24420bdc29302f5070e3068440837f132c25c41ab81b205320d1c99507c2230a0c2c5f304d905ee26884b882f30a1c2bb85d882d709e4561414b8d7e2b1c360412f8f3a15c40144041825e01040a8403d807a0542081c1030385051e23c8130823b05e408e409b81360fb20a1c14b01ed04c606b84b4825b0d9c07681b4823b050413a810b83e2050c0d5410387fa1a6206ac0ef01d9034650785a9153500fe01f83a6818f283c2d484df05f9030e194832d008612ac6bd40bb86c60d7c2f0862c8173054c1d440ad9882310c1868c2a814f09d404d823d0795019e586806709e1026e6408274803b0074226809a814b0fd41f9894081470de41b7893c811f0c641868a668113286c4954085813a2b5a039c2e30cad018e23e83cc80bf14041f185a10b4a0a8c06a81e1094a1502009c28b07fa0e042d085a5087a082401b85de801b0a24169800d01d60a7c2d4801307861004027c08f09e2025a025c255180d00660bc8214801b004c006828900960cf423d8501009e017c00c818b05f22cdc240826f048a1684151812d042236841b3840b0d8e183412e886e80bf0c240318406809f02641a9404b8096013c02f846907ce148c0428b3280bf0034216801300a7036442f83610c09013e02582e300260a240298469079a0f9c02f84230442013c0a882fb014a035c0df405f801a012c144805308d20e2417183cd047a017c21683670b0e0fac1f3801308121afc37e8525018602ac04885e704ea05ec044809700e604c442f81d3109d025e14484a880bf11a41c382e3079a03b432b85e705fa09d457183b680a7004c006819b0612217c437888f109e08ec452404b802600341a9805300be0df404b85a10b4a012c200816b087a148c11f82ed1a19025e1be8b3d009610040b581510a462e9c17680968097003400983530095017e1be805e80c71afc37e851880bf) (q (ReplayFast.packedGroup 6 0x3c099813f080e037c35f86c70dfa1834220887110a60acc157400b801607dc002800f07a202440298259075a01640a681298ae6097c57d8ba5142208ec6848129070609bc58982fd1ab2043c2f8414d83e623d42f28824801707dc00280590536014c007813f01b205340054149937a115c4ea400b8536002a048c62100a707dc002805300b205240ae80910bca0fda0aec9ed098e22920a4c90511b21794416410d8c62286a029c053037a13240fb800500b214c404e810d07e610a443781d7105904360298531013a06f426481f7000a016447581d71399014e02981f7000a003c1d680590226043411583d100d6179451141138406107c2638308821b07dc0028059080e04cc363818310dd014e0fb8005001e0eb402c8053036608ac263806a80a70a1c0fb8005001e0164029824b021a0fc408981510d72027408b89d7025711045c1818c822707f4086c1f7000a016420381330d8e1834086844110dd04360fb8005001e043402c405380a60fc4479811310b2131c4c64113876e275a029c29b027e101c099805301be1b1c0e18852821b0eb40d981331059014e14d83ad0366002e099813f01be2072002c00b00a609642b9825f042634240948531142235c4002409183e221ba029c15d001615e412a821317f6083c684826f03da07ac094816d0226332a005c43100a60334005810d012200e4095814907ea0fc41db89ac82930a5410483d1025e0edc07c412f84f2153400b88908257014c048810d019a002c01c8295040604ac1e8812f11ea12b4478412b852a04fc06f81a68017002c029410d80a6024420f800b00720334086812b07a217244ea805b10cd04ae20386bd0d7e18e437e85270345043646b881f02f2230a066c2a104b20a140f4821d041a1a6c086409184b210040a8856d046219042b38d511ae2342422c800583da09bc0b6811302920012029c15d025602442ce8255019a18040a583530116014c07b414b84f20a5400b84771429033612a859d080a232c045842301ee036411f8405019a06ca095c8d9043e02442ce806b0256264c12a808b01ee108c24680d9019b18141b38d90812305740a580cd0122167401c820907e20edc42c82e101f1052e06682950122052c101813f01b200e412a80df05ba232a0a5c0cd012210042ce803903fa0a542038233027e1af405580df118a207407c837f002e09842888b3d088a3494069833104360d92066c15d11b202440a8809d0072167406683f113ad033620386bd0c72149c350885301f226341bc837f0a222cf42c383b905b2262c267814a8123024406681458c020822066c0910542033410185fb080e1bdc2f686bf0a121bf417d82710aae09540a242719a9e2412066c091019a08fe1f883f311c5033612a890302a202744168295027e03641bc80cc8123057446c83bb0802054404e848d04aa101c35f8617012203e4429898b0a7e133c56b834505ca0942048c48d080e1afc30b8299159a02ac11f886d139614fc2888091167908fe2468299159a02ac20386bf0c2e08fc432836d099e0d1419882f4847f0a6409f80d90a7e033606681da812302442d28331066a0d14264823e84af0ae4204421f93d227b402d886e84070fd41f888f483fb0fc447941f391a20f444694187893a16fa097c825105a0f441eb8259064e07cc410400b84b21e742cb800b0a1e14240b6812f030e16fa0f9c79d0b2e002c20e816c836706cc47c41f193da0bcc4e641b387a223ca0d3c025119905762188bda811b0fc411e837f0119055e2bd81a702ba0c0c343410d8ac20e6a06ac5a109bd003e01c800f01f604340af800f02ae088c06a83f308520fda06ac3f308520e7c211815118e203541a984070d8e060e30684411059055e086815f001e088c0ab839f0a620aec04e8d890761055e0ab82bb1b1222120abc42302a2027463880d50306055c1f8842d098e238a0c1c35303660ed20abc133041207ca06ac2e306f60354194410d82be2734006886f021a236207dc5f70305003e01c800f01f600340f1800d187a07c412c8597043e0eec1be81b501f2306c0ab8c4a81f7003c0af81fd052630f400680fb073a06b410180db00f212e41b68886843f165c142879d070a10741f383eb05fa03fc638809083fb003c0af800d01f60bbc0d6881f10ca087c43840fb84b215b407d41ad86f2008207dc5f31791003e0af8039001a078c07d84e90bf6318406d80b115fe003c5858531073a07f401040fb850a0034200839f02a2027463880fb053600341da842d08121afc36086170c1606b4436881f10ca133c163837283fb286c1bc86390ce627a42be8902835b0e8413c882c8317010c05480950ced03ee1b381b505c602ec07d415f80b2241c02c81fd031620c412b890d02be244413d81ac84af0164418805906f2007c48881fd08c2062a0fec059120e0164453883104f201640d6c4771211062e02c890e82fb07f42e9817c82f30de421c405980b205e40d68257031509b61e8819684af0fd412c822304ae08ec16d826d122e037c1d9860484db0864111425784460a5413d83f50b020f4404f82571075062e111826d04e208ec2fb818b124909c6111826d106a0fd449583790c0a244c0f4827083170aac147818a85570f44155426d81b2037c0a68912843309ec1fa803a835b01640bc8219035a) (ReplayFast.packedGroup 6 0x14c02c80230076123443782b913ae27a40508409099e065412882bf1385014e02c8023091a00ec20386bf0dfa0f844f68023091a101c35e86390072016401d80050082014c039807080eb0a34200814880e721bc2938429132610344964071800a008c01d8059051a123420386c10c361afc32986bd0c7200e4437896d057227a429380a1085209f42678193132624b412880c102ea0a7c27780ab167a08bc0ec4053884600e4437896d13ae270c03880a100a602341008bba80e3275c16189c280b3008c4e6803b8046001401d88cf11720fcc40f84291156016446d827f1a160d2202cc0230076233c1f9881f08521944455403b804600ec02c8071086a0db41b7897310d901c61f086fb0c720a0401c82f3023621b42938d8b10a501661a5803b07e6008c438836f0852102449786bd0c72096c02c89950a4e01be383803880b30fcc438836f08121b04305861b0d7e194c214892f02720c7c34989ea80af0db40b08bfe8077008c432834b139e016c4e5803b1b16262a01dc865139e016c4e585c5000a259401d8973007100ee0f382990a4e18cc6858072806302cc21080f10559008e011803111d600c401183f3007604a4204836f105900ee0188023031900c601180050062230401d83f300ae016401c807100de10241b782d309462072038c3f3052a091c26282150ce619ec06c86390cd2041c20480ab06ce03b416940598046001401888c10076015c02c83f3004e01bc11e840906de207417f882480df001401888c103f5016614a805880af00144608477103500ee00288c1052a208c47685e507ea22b400b8d0b11d100c6011803104ee015c1f9803b007201bc05984210b36091410a8b5101b219ec1e6866905ce0b4c204406f80ae00c413b8295004601661a683f300dd00ee02b83f3004600ec275805900df2ffc204836f105501660948030807700c413b8057004600ec23b8824807700c413b805707e600ea02bc023006209dc4118d890ca222b2018c023000a22ec40d83f3085219440af4023806201c402b80230afa19d437e83e11149008e02b803100e20fcc13c849900460f6c450405780620a541f98023000a015c2be86730cea19ec31c86fd0cd2343c08383e10812036405584d7059d015e03883f304f2126402c807500e20fcc13c8499052a015c339867b0c7219a4687810708120364055812c80af1104262884100ae03e202cc27900ea2132029c3f306d20b0c1eb80530d7e100a029c61700de0692018c02300620a5402982270aae016405e8a1880b3008c00a8053800a00c4029897b0afa280c33a80db04d62862029c031073a008c14a827900b221f40978d891402118c0294059800a008c0188133052a0cfc2cb8279012a118c02c4133852a09e44be88490a9a36244bc846302bd036e2ac8a18812b0a5413c857d0ce6160431c83d71a1e2fdc4fa854d13e100c6011803101ba062c0a84031812a008c06d8005052a09e411c85f50d9a122426d82a90b060bec339854b0c7200c206dc0950c02052c4424095804609e403a807f830a17cc03f4075816610841228211042900be05480950205008e011802f01b601c423a88a4804700bc1f980db004609e40028039093201c44278279004e217c01b88a0805f036c50580db04f200bc0994059910e36244a0402f80ea036c0118279000a0a5402c850312f6009c4d18a1907ea08241ea89f308d602f4264855703020eac166802e80b30a5402c83f505f101d606d807504f204ce4428d89127d01d66c2800501b600e40a8809d04f225ec01389a3110a15f433986790c72186c68780d9142a0de4062807502d9036e01c80db00e20a54011844b04f200140a6813305fe0514268817b164e057c1238832829b036c011844b1a1604ca0a2c14d10a104ce03883f304f2126423a88a281b700e414a8023089609e409982a90ce618e429380db05fe24546c4885681b709e414a82a90cea1bf4002835f1b1205dc424888701b6063a099c02308960014685829500b20fd42a68979077a0754132836080b309944be81d51349008e01c8059073a008c099820907a208ac6608a2282670e740998a0280b300e402c83f304f2126414680050802008c0a28149847217d42448ad9005a2cda0a2c581022f0f4450f40598046282c0a283d11405008e011803907e609e41a58117026601646c483990291045e08b8d0b07e609e424c8a211982223208bc3f3026503864468d891289008e01c8295000a0d2c1ce81a7026628142e2854d140217dc011893701c2045a011c5f70d261b14011899c834f25f410c89748347107c2e6855913a9063600288be830709dc62f417984ca25620b6c24f01ed05763498264829b009c430414984f20c2401d889080cb019411e413387a20822071c0e30a2d034607580d08257094c07380f6825309dc0fd41178dae2672089c29f048502461ea887880e7233c31b892280b320ec029c8af126e0bcc4a4400f8b52093c381400b86f601ca002c05303ee001402c8091050a002c1f783f507e603fc089809d04be23b408b812b10e208ec1da837913d5002e099800b0122014c12c8005025207dc00783d100b20a6c12c814904f211040978d890ce6223431c82db0a4e21620a4c3d107aa0eb443385c9143606b43198305029104ce00581f7050a024400280590536)))) (q (q (ReplayFast.packedGroup 6 0x7c0068b9904760044430826d112100364528019000a003411180171a7e103c035822b032e217a010c00302be00640028223002e007c01183f5004208ec04486bd0c72286c0d040238006057c00c8005002e00845cc88710746273a010c0ed10dd007e00c832d002d006600c8023002e10ec0068289006e0d8a00cc0230032000c0af801f004201d400b8003003221441fa827b00c90086001815f0046006400f80750075007e01180170006211c177802106ce0d044b64019867a005e00b800500320a84248811e802f008c1118003002e213400c80030052005c4c483f504ca258406f84150c09005e0118223003e0a54001805307ea09ec08d80171091014e0148019000625f45ff86bd0c72099429389628053008c0298019017201dc1b18651167a01c42a880d3027a00a2029c01906c6194414680b90072007c00180db081602e411980ab008b2cf428880ce803f000c00f896f07ea25ac00c884706f2016c20488b90d7a088c31c852704ca257200fc0190006008c158896c80330114001815f0032008c111805300e6007c2f28a1b074618e435e823d004b027c502401f804601cc141805304460114001815f0032004403c888311461714149801f0a7212e401286730c1a0ce431c83e5075e041203cc0110526007c1b68887037202f42938557041a215a00fc01f08121af431c8527020a06ac430407380a60064001815f00e601d62f283a312f901ce149884d10a206fc424405388c201160018019008a014c1b5825680a7057c35e86c70c72183450d85391149011600c8003008a0fcc50a815f00460a2c149805300d602c41ac8245091e1802035c3f31109014e1f9884901b602c41bc8bc3013a3482022c2570006057c35e86390046286c01d86bd0c72088c2938a1b0b3a217a01dc003109d006600180190046057c1778095035a21944388bff0d7a18e401d40198696006417789ed012a000c0af804510dd00ee14482230006057c0228527108e214c12586448033030403540038046014c1fa803b000609dc00c80658bee36341a0828f00c9014e011803b0032014c22580030876088c00c85f704ee07dc01380731b12074a039c2ff028900ee011805300760fd400680390032112c0018277052a009c03985e5002e03e413280a300f101ce00c800300ea0f4c03980f880eb006442b8073811a06d403a403b801a00e402980190896000c13b81f7052a009c01d8d8900e6005c23b80a504ca2692039c17901f100ee14a88a3028a0044132803a80a702e400c800304ee014c01185f71b1a0a3c1a58341073a01961b383a080a700e4001827700320d2c1ce805300ca0a54013807313520994070407384ee005c1e9887c80a700641a5839d000609dc0fb805304ca0a540a28017004e03e2029c39d052a00ec4518d8912b100ee00b8887066e2112001c0b9007201cc01d83ff0032112c0fb802305120bbc07f800300a60252001c0190bee0d046c68b37179e0dec4dd858f00060f54151838f16ca15bc0cf8d0104022f6204ac86d125614fc010403b8a260064039844b03ee008c17780950076014e59e8b3506c609942d68053160100ee01d83d3035a248a04ac4f310e101ce00c834b0046107c0398089817200e411e840910ce0dbc4e240738172107c00c81f70d7a1afc31c86fd092e14941b780731a160d041bd8021012901ce20f807304ca0b2413f83d3034501ce0448bd3007706b44974019807600640608023067a02e401c827700e60fcc0138071134501ce15c80728183008c111833d13d227345ff86bd0c72149c0388992803302e401c803b020e008c19e88a10572045c00c80c080d701ac19e8022820f180401d851304ae1b1c306818300d502162888c0880d702e415c89cd10de01ac01183a3125a00661468019167a144406780ab010a0542073c24f074e11340738a9281730034011403b8046003401d828906c62f6c01bc2a10a0602bc01b8b3c8077041c01d8023001a00e4032827f0512042c1ff8d210172179426140b983ee0194085807503aa0d9c15c885f1b02140414f83c307d602e42f7410b928e1794447410790de24b4076c3a3139900ee01189ed04ee003401c88a5004e26e41ab829f1b12256c1b18295002e28cc28880b5007602ba06dc3f307e225d2067c0370641032624f825301921702060c2cb12ad02be0ee86e4812b248449781cf124902361298599079e141c28681190d6e061a03ac3f500e709dc03c407185160ff40be811080b3132c12385fe8077050401d405782be242a029c0cf083501361ff851480770774085403784e610ba019c1f50735008e011803b11b201641f9804d05e610a4011803b00a600dc019892d1b0a27b2026c023007621ba019c38d07e621bc15c89e90142102426786bf0d82015c329861b0322030406280af006500de02c83f300a60e3401d8023000a21bc4b682f3080e27b435e804d13d200dc2158038806f18e443782f313da149c01b8992809b0fcc20386c10c161afc329827d06de0284267819300ae064428e81db04c60c44026813e80a700ec0118053139a1234002886f06de10a41798409125a27b435f86530c2e3614146840112da09f44e6836f014201ac24689e90542133c0c9834502ea0cc4258809a80a7008c01d805900a621bc1b7843513d9014e01d800500ea) (q (ReplayFast.packedGroup 6 0x2c54011801d09ee0b442fa800306fa003c0f180ad06ee28b2015c5f500a2011401e8005007200ac27b81b08057001401c804502a203bc01e8009051a00ac0f182a1001e014e2af80a90126029a028c08b0089013e58a80eb01ed01162fa8044808f00240208172808b0024020828d02e6078c150816f038a070406585f080770ccc611401d800627e2006c16902d605ca004c009001a0014037400d800a00e4004859700190046001884b107e21ac44f84a71115003614480050072007400480671a4202ac1a5897301a2011406c80ff00220f9c1e3835b0be20a3c01d800312d2279c0068631020101160028039003a0a24033851b01fd00ee00183591b5e17940224037800628bc50983710a3900ae0018c1f1672305c1ef8c1c803b00ac01b800500720024144859700a2013c01d80f101de03942268d2101fe0f9c1f483c7003a25cc5ef82350246011c1c5816e8023000c425883f10d6004444f404f800a00e4004859705bd01160018a94802f000c4258017113d00ae00280390056002201dc3cb0a360e2404b4037800a00e4004840103360bdc027401387f204d2004c01300120a240028039166a2f7c59e805f0b4a1684297846c802700240028039167a004c2d285a1027604942c1402780060f22004c0030046002401380050072350c01b8020801300240118021000600de58a803701620d6201bc00312a50026002803903361004243833d141e0b542d4829f04420ad428683ed0c460e1c21e813b039211740048273012e044c6a082ed00d20df405d403585c6053c1e64019844a13da004c28901ce06ba002c003001200d40018009000a0064066885b01be21ac01b84dd105100de0018009006a000c004800510d60a5400c80cd10b6037c01b888100760424055825909fa0a841d28d5e8077000c31986fd041610ec44d4037806e014c00440378012188400c40278006059a00cc04b0011003624b867f17a62752004c0050012342c006400980060024002800d0032257c4b480030522149c31c86510ce6081c4c34019801a00143288264801b000c4c28009800a00240068019006e00ec022843b000609fc013899f1982231a022c295000609fc01389af01fa267a01dc037001a0024001885b04fe009a01bc00500321a4c00280090b8e0992014c27f02aa0a9200cc00300320034004827f0075006600c80450009006600180290011003600280211a16000c006802110d6002413f80050032000c46a89e30b8e272427480a10dce0dc437180b70e02122c1608655167a060401b85ad084a043a006c0210012001421d8003000a09fc4f1800d1392000c4c783bf0dcd00362e3800c80af13440508aae808b140c15081df0272093c0ce81c703a2169c0bf8443072100de05084cf032100260048005006e0114001827702ba009c4d940458ca2001201bc0030ca2279a004c009006e008400182770077009c4d84037800628c40208021000a2cf413b828d05420eb468a80ab008a0d7413a80d702fe093c04382e8801300240028003162a0d8c14483ad008a02ac1ac8020801b00341324009810a0016001800500ae000c002803b006e00d400180050076016c01b806510b6037c0048003105213744354009800621ac440800304b20a1429386330dfa082c44d8121052e0784257800903520cec22640658c42014a02dc0030076001401b82850d56083416b855700a600d4001886b111609ec1fc815a80a7000c0f740378006212c4b48a1b0c7219cc29c8003130e25a42f9803700a5015e02b8035107d0166001803480a7000c45e84c7109500ee002803b0097000c01a889c8077000c4c240378006212c4c3833d0035005e33f888a8023000c149827f1136220442d83fb00b1001600880050076005c01b800305fe075448c40118006001400b82950022254407e893a800b00dc01d8017002209fc6c4800303aa216c00288290732220201dc0030022005c01d84e5128500ee00b803b002209fc6c4403b8006005c008888b094e20fa01bc011002e008c001827f1b12254a014c5c70bf6009600d889c8047000c44e4017802e00440108003004621aa002c2891a42038c002844c8047000c494829b016209fc2e2825d11aa05dc011826703ca079c4c78253053e06da011c003053618cc32c86c30376368c4c740218006279200bc0031252000c00f801b0022171c058829b0042278c2fd801711aa05dc26681f90c6619643618022802f0a24690809d002d008e0c4898e8043004400f800313a6043433f401f800621aa008c0030042007c008895512a6347c34f85f90166115426a81d501922462010c003002209dc01080110482007c00885f5051a100400181d50222216a00fc003003e2554008801f04ee000c010cd89113d007e00f8003107e006c2f98952803f004400182771b12007c0ea885a803f09dc6c4828d0802044400185f311390066001801b10d5005e00189c913c624a41b883b48023000c4f3834b13c9003614480b50a0a077414e811d015d0016041812a8007006400b84310006057c010800d0bca007c010800d04f60fd4001815f05260064002801700ca0014111885f01be04fc0258090801b000c0af800d0032001411180170746286c31c86bd047a00445cc8024802328642078a02801b000c0af8021052600640028223002e) (ReplayFast.packedGroup 5 0x32ca009c31709f1003e0008151001a09240e5828d080203d400280390686035c127800f0bc60bec26084bf0135003e0008005007203c427f400d95b217d400080f101ea003409881b10ba6001401c80090082093c00785e1003a0df4001808f113a28b41bb8b10801f0f3459e81e302e100360248ad9000a00e400680550069003600284ff00710006001800d000a00e400082eb1629000600080050072003c00983ff070200fc27b401380060034199800313ca28c450e82950025003e04580018006001401c804f0002003401280050056003c0018005007200bc11383331846148429684a50bd208a417d400f8006001401c800d00020094015800f09da02fc224402b800600ac6458a631b06323a017c4ed07fe0e0406e81cd08b60af402e402b8006144c645802b09da049a015c003191e0bc41c683d90c9e0662007c227024d0006001800d000a00e42fd8001001e147c29b802b044e00ea015c4ed017e03740e685f104d20172007c001000a00e400685fb0012003c00180f701d6089c1998c8914c232345a28319138225c44fb89fb13320e4c18d400f81ee03ac27683ff070203740e68153082218b41f183c0800300342fd80050072000429485350a3e336c04c4001800a002400685fb01ee00e400180eb01d20bc4289800f09da0ccc5a28a6100022a7c0158411008605cc0b78d7b03be105a015cc8d19120cac63683c501023252007c0dd009a104403083e302de0b9c6b040018006322400083dd0c29003600180050072003424486cd08aa003c58a80eb01ee00f4045802a801f003c0a8803d001a1224366845500121004002802f007100960018024801f00340078033008a045461340458912001401c86cd02a208b406e8ad901ee0394075849501d20024020828d008e05bc0e08d60805b00b4567810280670034366800f09aa0a342008005007200cc24d807b005a137a019c00d0d9a003c26a828d000a00e40238533040a0cbc03e8422801f000c012800d8006001401c800f01ae003458a8033087e283a019c0d7018d00362fa800c805713dc2c183870a920f2a006c00f01ae00240028039001a078c0b282a1028e11e4150828d01ee03ac022400d800a00e400780d700120104146800d011600ac192831d094205a40288139054203dc0a880e5018600cc2b1822680a30c740b482370702108a006c0d702620c0423e81ff001900ae0028039001e035c0048041051a022c01582a108f205a409c80f7008b039406a80328057001401c808b01ba305c0018a37183a03dc59c80d901d60e5c4d3897f13a601b44a1400f800600240028039008a00f407780510056))) (q (q (ReplayFast.packedGroup 4 0x89c0b18026801f000c005800101ea0914006800f002613b41998d05152e340418c802112e227dc4fd829501e5004e006800101e2001401c83ff07020adc1e5400f800203d40028039180a002c1bd8024801b000407880050072054400680dd00860062006c00b09121b3422a8001051a1004078800500722b64024802c8017000c00080f501e209140048005007200342fd800b002e13b4199800f0a6a147c29b8a0f0026296462a83151891005e1ff82270702054c5c6400f8006002c006800101ea091400484ed0666093c0078013002e007454883131501007618c831519d9005e5458cfb062e338a009c0031382237c4b889fb13320a54014400f8bf614bc29d800f08be000c19984ed003a0a540098c5b14b20c6462a400f80060ccc276800f003a230414a82a70cea1bf400b801302ae0d4452983a90632296200ec00311aa21ac4f380571391003e04e800306ce0ccc01088c1052a0a9c33a86790dfa186c00b800f0027000c46f897113f600a44cc400b800a00e400080f1001a17ec280800a801f0ea40628319062230b2006c00102a20a340788009000a00e400680dd090e2e3402185e300a500362fa800101e2001401c800f001a035c098830100c50036007800102a2003412481cb0bea03d41be801d069e023c009830f0616) (ReplayFast.packedGroup 3 0x2c004800f11aa25a44e989c113ce27242ac80a109a217440ac8bcc801f001c0058005007200040048973000623041be84e9042e1c1c0f182950552311462886790c16003c62c831311be27ec66089ee801f000c00d848b0b6e0e2c01b8c5d186211ac2238307072a0fec1624007801600040048005000e00e2006c89f11160fe4008800310d6227c14a80091052153444d8d0b0001001e00382e3011623fa003c00309d2085c0018597000e1c1c17184ff03c603bc61d8c51026e295a005c005007200040188009000a00e403f8001800a00e4000800b001e0034009800500720004078800f001a13b405f8b8c8027)) (q (ReplayFast.packedGroup 2 0x9341428005001e1ae2000c0050006001c01180110002002400f80fb00160032000c0070c420002002c005064d0046148801e801b001c02c800c801703f4005400180960002007c25901d6050c1ba40038006216a006c0031135002e00188808013000c44f40078002001401c80150006002c0068003000e) (ReplayFast.packedGroup 0 0xe016401180070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23725 : (runProg 6 (evenMask 217) (s23725,get4 s23725 0) p23725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h47 h60 h64 h74 h76 h78 h80 h84 h102 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s23725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4694 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1327,(R Z5798 u102 102),Z1327,Z1327⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7604 u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3319⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R (R (R Z4871 u72 72) u102 102) u112 112),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u29 Z1509 29),Z6860,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2612 113),Z7708,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z5501 u112 112),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1826,Z7118,Z1826,Z1826⟩,⟨(R u127 (R u103 Z2821 103) 127),(R (R Z7831 u64 64) u108 108),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩,Z3877⟩,⟨⟨(R u93 Z1083 93),(R Z5635 u60 60),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2110 109),(R (R Z7342 u24 24) u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2995,(R Z4495 u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4803 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1381,Z5848,Z1381,Z1381⟩,⟨(R u113 Z2509 113),(R Z7638 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3392⟩,⟨⟨Z263,(R (R Z4898 u60 60) u72 72),Z263,Z263⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6991 u64 64),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u84 Z2664 84),Z7737,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3716⟩,⟨⟨(R u84 Z920 84),(R Z5532 u96 96),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1850,Z7148,Z1850,Z1850⟩,Z2873,(R Z4024 u72 72)⟩,⟨⟨Z1134,(R Z5676 u102 102),Z1134,Z1134⟩,⟨Z2170,(R (R Z7382 u64 64) u108 108),Z2170,Z2170⟩,(R u127 Z3037 127),(R (R Z4535 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4822 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1411,(R Z6736 u24 24),Z1411,Z1411⟩,⟨(R u49 Z2526 49),(R (R Z7660 u24 24) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3493⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5441,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1712,Z7054,Z1712,Z1712⟩,⟨(R u113 Z2714 113),Z7761,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3761⟩,⟨⟨Z979,(R Z5557 u102 102),Z979,Z979⟩,⟨Z1946,(R (R (R Z7237 u24 24) u64 64) u74 74),Z1946,Z1946⟩,Z2889,(R Z4352 u112 112)⟩,⟨⟨Z1179,(R (R Z5712 u96 96) u112 112),Z1179,Z1179⟩,⟨Z2229,(R Z7532 u108 108),Z2229,Z2229⟩,(R Z3103 u108 108),Z4583⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4847 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1472 29),Z6836,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2574,(R (R Z7681 u24 24) u64 64),Z2574,Z2574⟩,Z3572⟩,⟨⟨(R Z536 u12 12),(R Z5470 u60 60),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1791 u39 39),Z7098,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2778,(R Z7799 u108 108),Z2778,Z2778⟩,Z3823⟩,⟨⟨(R u84 Z1032 84),Z5594,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z7271 u64 64) u74 74),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z2976,Z4430⟩,⟨⟨(R u84 Z1240 84),(R Z5741 u96 96),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u45 Z2299 45),(R Z7570 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 Z3242 127),(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4699 u60 60) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1354 u74 74),(R Z5803 u102 102),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7608,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3333⟩,⟨⟨(R u76 Z182 76),(R Z4883 u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z6864 u108 108),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2617 113),(R Z7715 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3642⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z5512 u102 102),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1830,(R Z7130 u108 108),Z1830,Z1830⟩,⟨(R u127 Z2828 127),Z7846,(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z3950⟩,⟨⟨Z1102,Z5648,Z1102,Z1102⟩,⟨(R u109 Z2122 109),(R Z7355 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3020 u60 60) u63 63),(R Z4502 u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4808 u72 72) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1394,(R Z5855 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2513 113),(R Z7643 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3413⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5419,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7009 u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u84 Z2669 84),(R Z7741 u108 108),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3726⟩,⟨⟨(R u84 Z924 84),(R (R Z5537 u96 96) u112 112),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1866 u108 108),(R Z7166 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2877,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z1142,Z5689,Z1142,Z1142⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z7503 u24 24),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,(R u127 Z3044 127),(R (R Z4542 u60 60) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z4829 u72 72) u102 102),Z88,Z88⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z6797,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u49 Z2531 49),(R Z7664 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3501⟩,⟨⟨(R u1 Z408 1),Z5450,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1735,Z7059,Z1735,Z1735⟩,⟨Z2734,Z7772,Z2734,Z2734⟩,Z3765⟩,⟨⟨(R u84 Z1016 84),Z5570,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u103 Z2004 103),(R Z7248 u74 74),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u113 Z2921 113),Z4370⟩,⟨⟨Z1184,(R (R (R Z5720 u96 96) u102 102) u112 112),Z1184,Z1184⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7539 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R Z3179 u64 64),(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4853 u72 72) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1484 93),(R Z6841 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2578 49),Z7688,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3585⟩,⟨⟨(R u76 Z547 76),(R Z5477 u102 102),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1800,Z7103,Z1800,Z1800⟩,⟨(R Z2784 u102 102),Z7803,(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3843⟩,⟨⟨(R u84 Z1036 84),(R (R Z5603 u96 96) u112 112),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z2041,(R (R Z7291 u64 64) u74 74),Z2041,Z2041⟩,Z2983,(R Z4450 u112 112)⟩,⟨⟨(R u93 Z1281 93),(R (R Z5747 u60 60) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2315 109),Z7579,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z4663 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4704 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1358 u74 74),(R (R (R Z5808 u60 60) u102 102) u112 112),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u49 Z2493 49),(R Z7612 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3351⟩,⟨⟨(R u65 Z221 65),(R Z4887 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1554 29),Z6871,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2651 u20 20),Z7725,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5519,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,(R Z7138 u108 108),Z1834,Z1834⟩,(R u127 (R u103 Z2833 103) 127),(R Z4002 u72 72)⟩,⟨⟨(R Z1118 u24 24),(R Z5659 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2144,Z7364,Z2144,Z2144⟩,Z3028,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4813 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1402,(R (R Z5866 u60 60) u112 112),Z1402,Z1402⟩,⟨(R u113 Z2517 113),(R Z7647 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3460⟩,⟨⟨(R u15 Z308 15),Z5425,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7029,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2673 84),(R Z7747 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3733⟩,⟨⟨Z936,(R Z5542 u102 102),Z936,Z936⟩,⟨Z1871,(R Z7206 u74 74),Z1871,Z1871⟩,Z2881,(R (R Z4039 u60 60) u72 72)⟩,⟨⟨Z1148,(R (R Z5699 u60 60) u112 112),Z1148,Z1148⟩,⟨Z2197,(R (R Z7511 u24 24) u64 64),Z2197,Z2197⟩,Z3082,(R Z4547 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4836 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1448 84),(R Z6819 u24 24),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u113 Z2551 113),(R (R Z7668 u24 24) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3527⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z5457 u96 96),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R Z1760 u102 102),(R Z7067 u64 64),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2754,(R Z7778 u108 108),Z2754,Z2754⟩,Z3794⟩,⟨⟨(R u84 Z1021 84),(R Z5577 u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u103 Z2010 103),(R Z7257 u74 74),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u113 Z2934 113),(R Z4402 u112 112)⟩,⟨⟨Z1196,(R Z5732 u96 96),Z1196,Z1196⟩,⟨Z2243,Z7543,Z2243,Z2243⟩,Z3183,(R Z4606 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4857 u72 72) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1490 93),(R Z6847 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2588 49),Z7697,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5490,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1818,(R Z7109 u24 24),Z1818,Z1818⟩,⟨(R (R Z2808 u39 39) u63 63),Z7810,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩,Z3855⟩,⟨⟨(R u84 Z1040 84),(R Z5612 u112 112),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z2046,(R Z7320 u24 24),Z2046,Z2046⟩,Z2987,(R Z4458 u60 60)⟩,⟨⟨(R u93 Z1293 93),(R Z5757 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2330 45),Z7589,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z4674 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4724 u60 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1368,(R (R Z5814 u60 60) u102 102),Z1368,Z1368⟩,⟨(R u49 Z2505 49),(R Z7634 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3359⟩,⟨⟨(R u65 Z233 65),(R Z4892 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6951,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2659,Z7733,Z2659,Z2659⟩,Z3677⟩,⟨⟨(R Z904 u20 20),(R Z5527 u112 112),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1838,Z7143,Z1838,Z1838⟩,(R Z2861 u64 64),(R (R Z4008 u72 72) u96 96)⟩,⟨⟨Z1125,(R Z5667 u112 112),Z1125,Z1125⟩,⟨Z2152,Z7371,Z2152,Z2152⟩,(R u127 Z3032 127),(R Z4528 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4817 u72 72) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1407,(R Z6531 u64 64),Z1407,Z1407⟩,⟨Z2522,(R Z7654 u24 24),Z2522,Z2522⟩,Z3465⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z5432 u96 96),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7041 u24 24) u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2687 49),(R Z7751 u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3741⟩,⟨⟨(R u84 Z967 84),(R Z5553 u102 102),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1927,(R (R Z7227 u24 24) u74 74),Z1927,Z1927⟩,Z2885,Z4322⟩,⟨⟨(R Z1170 u24 24),(R Z5705 u60 60),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2210 u47 47),Z7523,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3093,(R Z4571 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4842 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u76 Z1455 76),(R Z6826 u24 24),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u113 Z2555 113),(R Z7673 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3538⟩,⟨⟨Z512,(R (R Z5461 u60 60) u96 96),Z512,Z512⟩,⟨Z1765,Z7087,Z1765,Z1765⟩,⟨Z2769,(R Z7786 u64 64),Z2769,Z2769⟩,Z3800⟩,⟨⟨(R u84 Z1026 84),Z5582,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u103 Z2019 103),(R (R Z7264 u64 64) u74 74),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2965,(R Z4412 u60 60)⟩,⟨⟨Z1200,(R Z5736 u96 96),Z1200,Z1200⟩,⟨(R Z2264 u12 12),(R (R Z7551 u64 64) u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R Z3206 u125 125),(R Z4614 u102 102)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4865 u60 60) u72 72),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u29 Z1502 29),Z6851,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2602 113),(R Z7704 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3617⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z5496 u60 60),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1822,(R Z7113 u24 24),Z1822,Z1822⟩,⟨Z2817,(R Z7818 u108 108),Z2817,Z2817⟩,Z3868⟩,⟨⟨(R u93 Z1070 93),(R Z5621 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2050,(R Z7334 u24 24),Z2050,Z2050⟩,Z2991,(R Z4479 u102 102)⟩,⟨⟨Z1316,(R (R Z5780 u60 60) u112 112),Z1316,Z1316⟩,⟨(R u45 Z2335 45),(R Z7598 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3301,(R Z4683 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4695 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1329,(R (R Z5799 u60 60) u102 102),Z1329,Z1329⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7605 u108 108),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3320⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z4872 u72 72) u102 102),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u93 Z1531 93),Z6861,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2614 113),Z7709,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3637⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R Z5503 u60 60),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1827,Z7119,Z1827,Z1827⟩,⟨(R u127 Z2822 127),Z7835,(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z3878⟩,⟨⟨Z1091,(R Z5643 u112 112),Z1091,Z1091⟩,⟨(R u109 Z2115 109),Z7345,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2996,(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4804 u72 72) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1382,(R Z5850 u60 60),Z1382,Z1382⟩,⟨(R u113 Z2510 113),(R Z7640 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3393⟩,⟨⟨(R Z268 u14 14),(R Z4899 u72 72),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6992,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2665,Z7738,Z2665,Z2665⟩,Z3719⟩,⟨⟨(R u84 Z921 84),(R (R Z5533 u96 96) u102 102),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1854,Z7150,Z1854,Z1854⟩,Z2874,(R Z4028 u72 72)⟩,⟨⟨Z1136,(R (R Z5677 u60 60) u102 102),Z1136,Z1136⟩,⟨Z2179,Z7390,Z2179,Z2179⟩,(R u127 Z3038 127),(R (R Z4536 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4823 u60 60) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1412,(R Z6747 u64 64),Z1412,Z1412⟩,⟨(R u49 Z2528 49),(R Z7661 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3495⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5443 u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1723,Z7055,Z1723,Z1723⟩,⟨(R u113 Z2719 113),(R Z7767 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3762⟩,⟨⟨Z980,(R Z5567 u112 112),Z980,Z980⟩,⟨Z1947,(R Z7240 u74 74),Z1947,Z1947⟩,Z2892,(R Z4358 u60 60)⟩,⟨⟨Z1180,(R (R Z5714 u60 60) u96 96),Z1180,Z1180⟩,⟨Z2230,Z7533,Z2230,Z2230⟩,(R Z3104 u108 108),Z4584⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4849 u72 72) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1474 29),(R Z6838 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2575,(R (R Z7684 u24 24) u64 64),Z2575,Z2575⟩,Z3575⟩,⟨⟨(R u76 Z541 76),(R Z5474 u102 102),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u103 Z1796 103),Z7099,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2781 u102 102),(R Z7800 u108 108),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3827⟩,⟨⟨(R u84 Z1033 84),Z5596,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z7273 u74 74) u108 108),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2978,Z4432⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R (R Z5743 u96 96) u112 112),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u45 Z2306 45),(R (R Z7571 u24 24) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u127 Z3244 127),(R Z4655 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4700 u60 60) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1355,(R (R Z5804 u60 60) u102 102),Z1355,Z1355⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7609,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3335⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z4884 u72 72) u112 112),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1535 93),(R Z6866 u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2628,(R (R Z7717 u64 64) u108 108),Z2628,Z2628⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5516 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1831,Z7131,Z1831,Z1831⟩,⟨(R u103 Z2829 103),(R Z7848 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z3990 u72 72)⟩,⟨⟨Z1114,(R (R Z5654 u96 96) u102 102),Z1114,Z1114⟩,⟨Z2133,(R Z7361 u64 64),Z2133,Z2133⟩,(R (R Z3021 u60 60) u63 63),(R Z4503 u60 60)⟩⟩,⟨⟨⟨Z35,(R Z4809 u72 72),Z35,Z35⟩,⟨Z1395,Z5858,Z1395,Z1395⟩,⟨(R u113 Z2514 113),(R Z7644 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3417⟩,⟨⟨Z300,(R Z5420 u96 96),Z300,Z300⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z7014,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u84 Z2670 84),Z7742,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3729⟩,⟨⟨Z926,(R Z5538 u96 96),Z926,Z926⟩,⟨(R Z1868 u108 108),(R Z7169 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2878,(R Z4034 u72 72)⟩,⟨⟨Z1143,(R Z5690 u60 60),Z1143,Z1143⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z7504 u24 24),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,Z3049,(R (R Z4543 u60 60) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4833 u72 72) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u76 Z1442 76),Z6798,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2532 49),(R Z7665 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3503⟩,⟨⟨(R u65 Z446 65),(R Z5451 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1736,Z7060,Z1736,Z1736⟩,⟨Z2748,Z7774,Z2748,Z2748⟩,Z3767⟩,⟨⟨(R u84 Z1018 84),(R Z5572 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u103 Z2006 103),(R Z7249 u74 74),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u113 Z2927 113),(R Z4378 u96 96)⟩,⟨⟨Z1186,(R (R Z5721 u96 96) u102 102),Z1186,Z1186⟩,⟨(R (R Z2238 u108 108) u111 111),Z7540,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R Z3180 u64 64),(R (R Z4602 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1485 93),Z6842,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2579 49),(R Z7690 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3586⟩,⟨⟨(R u76 Z548 76),(R (R Z5478 u60 60) u102 102),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u103 Z1808 103),(R Z7106 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2785 u102 102),Z7804,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3847⟩,⟨⟨(R u84 Z1037 84),(R Z5604 u96 96),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z2043,(R Z7308 u24 24),Z2043,Z2043⟩,Z2984,(R Z4451 u112 112)⟩,⟨⟨(R u93 Z1286 93),(R Z5748 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2322 109),Z7580,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 (R Z3259 u125 125) 127),(R Z4664 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4711 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1359 u74 74),(R (R Z5809 u102 102) u112 112),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u49 Z2494 49),(R (R Z7617 u64 64) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3352⟩,⟨⟨(R u65 Z226 65),(R (R Z4889 u72 72) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1555 29),Z6876,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7726 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5521 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1835,Z7139,Z1835,Z1835⟩,Z2840,(R Z4003 u72 72)⟩,⟨⟨(R Z1119 u24 24),(R (R Z5660 u60 60) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2149,Z7365,Z2149,Z2149⟩,Z3029,(R (R Z4518 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4814 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1403,(R Z5869 u60 60),Z1403,Z1403⟩,⟨(R u113 Z2518 113),(R (R Z7651 u24 24) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3462⟩,⟨⟨(R Z323 u39 39),(R Z5426 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7030 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2674 84),(R Z7748 u108 108),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3735⟩,⟨⟨(R Z957 u20 20),Z5544,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1894 u39 39),(R Z7207 u74 74),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2882,(R Z4042 u72 72)⟩,⟨⟨Z1160,(R Z5700 u112 112),Z1160,Z1160⟩,⟨Z2198,Z7514,Z2198,Z2198⟩,Z3083,(R Z4548 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4838 u72 72) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u76 Z1449 76),(R (R Z6822 u24 24) u108 108),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u113 Z2552 113),(R (R Z7669 u24 24) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3528⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z5458 u96 96),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R Z1761 u102 102),(R Z7083 u24 24),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2756,(R Z7779 u108 108),Z2756,Z2756⟩,Z3795⟩,⟨⟨(R u84 Z1022 84),(R (R Z5578 u60 60) u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u103 Z2013 103),(R (R Z7258 u74 74) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u113 Z2939 113),(R Z4403 u112 112)⟩,⟨⟨Z1197,(R (R Z5733 u96 96) u112 112),Z1197,Z1197⟩,⟨Z2244,Z7544,Z2244,Z2244⟩,Z3195,(R Z4607 u102 102)⟩⟩,⟨⟨⟨Z139,(R (R Z4859 u72 72) u102 102),Z139,Z139⟩,⟨(R u93 Z1493 93),Z6848,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2589 49),(R Z7698 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3614⟩,⟨⟨(R u76 Z599 76),(R Z5491 u60 60),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1819,(R Z7110 u24 24),Z1819,Z1819⟩,⟨(R Z2809 u63 63),Z7813,(R Z2809 u63 63),(R Z2809 u63 63)⟩,Z3857⟩,⟨⟨(R u84 Z1041 84),(R Z5614 u60 60),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z2047,Z7323,Z2047,Z2047⟩,Z2988,(R Z4459 u60 60)⟩,⟨⟨(R u93 Z1299 93),(R (R Z5758 u60 60) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2331 45),(R Z7590 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u127 Z3291 127),(R Z4675 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4800 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1369,(R Z5843 u112 112),Z1369,Z1369⟩,⟨(R u113 Z2506 113),(R Z7635 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3373⟩,⟨⟨(R Z244 u77 77),(R (R Z4894 u72 72) u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z6975 u24 24) u108 108),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2660,(R Z7734 u108 108),Z2660,Z2660⟩,Z3679⟩,⟨⟨(R Z906 u20 20),Z5528,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1845,(R Z7144 u64 64),Z1845,Z1845⟩,(R (R Z2864 u24 24) u64 64),(R Z4012 u72 72)⟩,⟨⟨Z1127,(R Z5669 u60 60),Z1127,Z1127⟩,⟨Z2156,Z7373,Z2156,Z2156⟩,Z3033,(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4819 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1408,Z6535,Z1408,Z1408⟩,⟨(R u49 Z2523 49),(R Z7655 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3467⟩,⟨⟨Z354,(R Z5434 u102 102),Z354,Z354⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7043 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2693 49),(R Z7752 u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3756⟩,⟨⟨(R u84 Z968 84),(R (R Z5554 u102 102) u112 112),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1937,(R (R Z7229 u24 24) u74 74),Z1937,Z1937⟩,Z2886,(R Z4326 u96 96)⟩,⟨⟨(R Z1172 u24 24),(R (R Z5708 u96 96) u102 102),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2211 u47 47),(R Z7524 u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3096,(R Z4572 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4844 u72 72) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z6828 u24 24) u64 64),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u113 Z2556 113),(R Z7675 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3540⟩,⟨⟨(R u15 Z524 15),(R Z5462 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1787 u39 39),(R Z7094 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2771,Z7789,Z2771,Z2771⟩,Z3810⟩,⟨⟨(R u84 Z1027 84),(R Z5584 u60 60),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 Z2022 103),(R Z7266 u74 74),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2970 u60 60),Z4414⟩,⟨⟨(R u84 Z1228 84),(R (R Z5738 u96 96) u112 112),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R Z2266 u12 12) u60 60),Z7559,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R Z3207 u125 125),(R Z4615 u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4866 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1504 29),(R Z6855 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2603 113),(R Z7705 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3618⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z5497,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1823,(R Z7114 u24 24),Z1823,Z1823⟩,⟨(R u127 Z2818 127),(R Z7820 u108 108),(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z3873⟩,⟨⟨(R u93 Z1076 93),(R (R Z5622 u60 60) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2062 103),(R Z7335 u24 24),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2992,Z4488⟩,⟨⟨Z1321,(R Z5781 u112 112),Z1321,Z1321⟩,⟨(R u45 Z2337 45),Z7599,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3316 u96 96) u112 112),(R Z4684 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4696 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1342,(R Z5800 u102 102),Z1342,Z1342⟩,⟨(R (R Z2457 u16 16) u47 47),Z7606,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3324⟩,⟨⟨(R u76 Z176 76),(R (R (R Z4873 u60 60) u72 72) u102 102),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z6862 u64 64),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2615 113),(R Z7711 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3639⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z5506 u60 60),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1828,Z7120,Z1828,Z1828⟩,⟨(R u103 Z2823 103),(R Z7841 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3879⟩,⟨⟨Z1095,(R (R Z5644 u60 60) u112 112),Z1095,Z1095⟩,⟨(R u109 Z2116 109),(R Z7352 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2998,Z4498⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4806 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1383,(R Z5853 u112 112),Z1383,Z1383⟩,⟨(R u113 Z2511 113),(R Z7641 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3395⟩,⟨⟨(R u78 Z281 78),(R (R Z4901 u60 60) u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6994 u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u84 Z2667 84),Z7739,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3724⟩,⟨⟨(R u84 Z922 84),(R Z5535 u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1856,(R Z7162 u64 64),Z1856,Z1856⟩,Z2875,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z1137,(R Z5678 u102 102),Z1137,Z1137⟩,⟨(R Z2183 u108 108),Z7492,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3042 127),(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4824 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1413,(R Z6778 u64 64),Z1413,Z1413⟩,⟨(R u49 Z2529 49),(R Z7662 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3496⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5447,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1733,(R Z7056 u24 24),Z1733,Z1733⟩,⟨(R u113 Z2720 113),(R Z7769 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3763⟩,⟨⟨Z981,Z5568,Z981,Z981⟩,⟨Z1948,(R Z7245 u74 74),Z1948,Z1948⟩,Z2893,Z4362⟩,⟨⟨Z1181,(R (R Z5718 u96 96) u102 102),Z1181,Z1181⟩,⟨Z2235,Z7535,Z2235,Z2235⟩,(R u45 (R u29 Z3115 29) 45),(R Z4594 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1477 29),Z6839,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2576 49),(R (R Z7686 u24 24) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3581⟩,⟨⟨(R u76 Z542 76),(R Z5475 u102 102),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u103 Z1797 103),(R Z7100 u108 108),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2782,(R Z7801 u108 108),Z2782,Z2782⟩,Z3829⟩,⟨⟨(R u84 Z1034 84),(R (R Z5599 u96 96) u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R (R Z7277 u64 64) u74 74) u108 108),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2979,(R Z4435 u102 102)⟩,⟨⟨Z1254,(R (R (R Z5744 u60 60) u96 96) u112 112),Z1254,Z1254⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z7576 u24 24),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,(R u127 Z3246 127),(R Z4656 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4702 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1356 u74 74),(R Z5805 u102 102),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u49 Z2490 49),Z7610,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3339⟩,⟨⟨Z194,(R Z4885 u72 72),Z194,Z194⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z6867 u108 108),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R Z2649 u60 60),Z7720,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5517,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1832,Z7133,Z1832,Z1832⟩,(R u127 (R u103 Z2830 103) 127),(R Z3994 u72 72)⟩,⟨⟨(R Z1116 u24 24),(R Z5656 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2136,Z7362,Z2136,Z2136⟩,(R Z3023 u60 60),Z4506⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4810 u60 60) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1400,(R (R Z5863 u60 60) u112 112),Z1400,Z1400⟩,⟨(R u113 Z2515 113),(R (R Z7645 u24 24) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3422⟩,⟨⟨(R u15 Z302 15),(R Z5422 u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z7016 u108 108),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2671,Z7743,Z2671,Z2671⟩,Z3730⟩,⟨⟨Z927,(R (R Z5539 u60 60) u96 96),Z927,Z927⟩,⟨(R Z1869 u108 108),(R Z7172 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2879,(R Z4035 u72 72)⟩,⟨⟨Z1145,Z5691,Z1145,Z1145⟩,⟨Z2189,(R (R Z7505 u24 24) u108 108),Z2189,Z2189⟩,Z3079,(R (R Z4544 u60 60) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4834 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1443,(R Z6805 u64 64),Z1443,Z1443⟩,⟨(R u113 Z2549 113),(R (R Z7666 u24 24) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3505⟩,⟨⟨(R u65 Z447 65),Z5452,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1752,Z7062,Z1752,Z1752⟩,⟨Z2749,(R Z7775 u64 64),Z2749,Z2749⟩,Z3773⟩,⟨⟨(R u84 Z1019 84),(R Z5574 u60 60),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z2007 103),(R (R Z7250 u74 74) u108 108),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u113 Z2928 113),(R Z4386 u102 102)⟩,⟨⟨Z1191,(R (R (R Z5722 u60 60) u96 96) u102 102),Z1191,Z1191⟩,⟨(R (R Z2240 u108 108) u111 111),Z7541,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R Z3181 u64 64),(R (R Z4603 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4855 u72 72) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1486 93),Z6845,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2586 49),Z7694,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3589⟩,⟨⟨(R Z564 u79 79),(R Z5479 u102 102),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u103 Z1809 103),(R Z7107 u24 24),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2786 u102 102),Z7805,(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3850⟩,⟨⟨(R u84 Z1038 84),(R (R Z5605 u60 60) u96 96),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2044,Z7311,Z2044,Z2044⟩,Z2985,(R Z4452 u112 112)⟩,⟨⟨(R u93 Z1287 93),(R (R Z5750 u60 60) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z7587 u64 64),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127),Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1360,(R (R Z5811 u60 60) u102 102),Z1360,Z1360⟩,⟨(R u49 Z2496 49),Z7625,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3355⟩,⟨⟨(R u65 Z227 65),(R Z4890 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z6877 u64 64),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7730,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5523 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1836,Z7140,Z1836,Z1836⟩,Z2841,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R Z1121 u24 24),(R Z5661 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2150,Z7366,Z2150,Z2150⟩,(R u127 Z3030 127),(R (R Z4519 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4815 u72 72) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1404,(R Z6003 u108 108),Z1404,Z1404⟩,⟨(R u113 Z2519 113),(R Z7652 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3463⟩,⟨⟨(R u103 Z342 103),(R Z5428 u60 60),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7037 u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2675,(R Z7749 u108 108),Z2675,Z2675⟩,Z3737⟩,⟨⟨(R Z959 u20 20),(R Z5546 u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7218 u74 74),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2883,(R Z4043 u72 72)⟩,⟨⟨Z1167,(R Z5702 u60 60),Z1167,Z1167⟩,⟨Z2199,(R Z7521 u64 64),Z2199,Z2199⟩,Z3087,Z4564⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4839 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z6823 u24 24),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u113 Z2553 113),(R (R Z7670 u24 24) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3531⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z5459 u96 96) u112 112),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1762,Z7085,Z1762,Z1762⟩,⟨Z2762,(R Z7780 u108 108),Z2762,Z2762⟩,Z3797⟩,⟨⟨(R u84 Z1024 84),(R Z5579 u112 112),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u103 Z2015 103),(R Z7259 u74 74),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z2942 u125 125),(R Z4404 u112 112)⟩,⟨⟨Z1198,(R Z5734 u96 96),Z1198,Z1198⟩,⟨Z2247,(R Z7545 u64 64),Z2247,Z2247⟩,Z3202,(R (R Z4610 u60 60) u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4862 u72 72),Z141,Z141⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z6849 u108 108),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u49 Z2590 49),Z7699,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3615⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5492,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1820,(R (R Z7111 u24 24) u108 108),Z1820,Z1820⟩,⟨(R u127 Z2815 127),(R Z7816 u64 64),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3861⟩,⟨⟨Z1042,(R Z5618 u102 102),Z1042,Z1042⟩,⟨Z2048,Z7324,Z2048,Z2048⟩,Z2989,Z4462⟩,⟨⟨Z1304,(R Z5759 u102 102),Z1304,Z1304⟩,⟨(R u45 Z2332 45),(R Z7596 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u127 Z3292 127),(R Z4676 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4801 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1370,(R (R Z5844 u60 60) u112 112),Z1370,Z1370⟩,⟨(R u113 Z2507 113),(R (R Z7636 u24 24) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3375⟩,⟨⟨Z247,(R (R (R Z4895 u60 60) u72 72) u112 112),Z247,Z247⟩,⟨(R u93 Z1590 93),(R (R Z6981 u24 24) u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2662,Z7735,Z2662,Z2662⟩,Z3708⟩,⟨⟨(R Z907 u20 20),(R Z5529 u60 60),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1847,(R Z7145 u108 108),Z1847,Z1847⟩,(R (R Z2866 u24 24) u64 64),(R (R Z4014 u72 72) u102 102)⟩,⟨⟨Z1132,(R Z5673 u102 102),Z1132,Z1132⟩,⟨Z2157,(R Z7376 u64 64),Z2157,Z2157⟩,Z3034,(R (R Z4533 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4820 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1409,Z6539,Z1409,Z1409⟩,⟨(R u49 Z2524 49),(R Z7656 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩,⟨⟨Z360,(R Z5438 u112 112),Z360,Z360⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7044 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2708 113),(R (R Z7753 u64 64) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3758⟩,⟨⟨(R u84 Z969 84),(R Z5555 u102 102),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1943,(R (R Z7230 u24 24) u74 74),Z1943,Z1943⟩,Z2887,(R Z4336 u102 102)⟩,⟨⟨Z1175,(R Z5710 u96 96),Z1175,Z1175⟩,⟨(R Z2212 u47 47),(R Z7530 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3101 u108 108),Z4576⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4845 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1468 29),Z6829,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2557 113),(R Z7679 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3542⟩,⟨⟨(R u15 Z529 15),(R Z5464 u102 102),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1788 u39 39),(R Z7095 u24 24),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2773,(R Z7797 u108 108),Z2773,Z2773⟩,Z3818⟩,⟨⟨(R u84 Z1028 84),(R Z5587 u96 96),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z7267 u74 74),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2973,Z4415⟩,⟨⟨Z1231,(R Z5739 u96 96),Z1231,Z1231⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z7567 u24 24),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R Z3208 u125 125),(R Z4616 u102 102)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4869 u72 72) u102 102),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u29 Z1505 29),(R Z6856 u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2604 113),Z7706,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3619⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z5499 u112 112),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1824,(R Z7116 u24 24),Z1824,Z1824⟩,⟨(R u103 Z2819 103),(R (R Z7822 u64 64) u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3874⟩,⟨⟨(R u93 Z1077 93),(R Z5623 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R Z7336 u24 24) u108 108),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,Z2993,Z4492⟩,⟨⟨Z1322,(R Z5786 u60 60),Z1322,Z1322⟩,⟨(R u109 Z2361 109),Z7601,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3317,Z4687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4698 u60 60) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1351,(R (R Z5802 u102 102) u112 112),Z1351,Z1351⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7607,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3328⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4874 u72 72) u102 102),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u93 Z1533 93),(R Z6863 u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2616 113),(R Z7712 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3641⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R Z5510 u96 96),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1829,(R Z7127 u64 64),Z1829,Z1829⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7844,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩,Z3881⟩,⟨⟨Z1101,(R Z5645 u112 112),Z1101,Z1101⟩,⟨(R u109 Z2121 109),Z7353,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2999,Z4500⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4807 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1386,(R (R Z5854 u60 60) u112 112),Z1386,Z1386⟩,⟨(R u113 Z2512 113),(R (R Z7642 u24 24) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3399⟩,⟨⟨(R u78 Z290 78),Z5418,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7002 u108 108),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2668,(R Z7740 u64 64),Z2668,Z2668⟩,Z3725⟩,⟨⟨(R u84 Z923 84),(R Z5536 u96 96),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1865 u108 108),Z7165,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2876,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z1140,(R Z5688 u112 112),Z1140,Z1140⟩,⟨(R (R Z2184 u74 74) u108 108),Z7493,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,(R u127 Z3043 127),(R Z4540 u96 96)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4827 u72 72) u96 96),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1414,Z6796,Z1414,Z1414⟩,⟨(R u49 Z2530 49),(R Z7663 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3498⟩,⟨⟨Z406,(R Z5449 u112 112),Z406,Z406⟩,⟨Z1734,Z7057,Z1734,Z1734⟩,⟨(R Z2731 u125 125),Z7770,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3764⟩,⟨⟨Z988,(R Z5569 u60 60),Z988,Z988⟩,⟨Z1950,(R (R Z7247 u64 64) u74 74),Z1950,Z1950⟩,(R u49 Z2895 49),Z4363⟩,⟨⟨Z1182,(R (R Z5719 u96 96) u102 102),Z1182,Z1182⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7538 u64 64),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3158,(R Z4595 u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4852 u72 72) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6840,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2577 49),(R (R Z7687 u24 24) u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3582⟩,⟨⟨(R u76 Z546 76),(R (R Z5476 u102 102) u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1799,Z7101,Z1799,Z1799⟩,⟨(R Z2783 u102 102),(R (R Z7802 u64 64) u108 108),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3830⟩,⟨⟨(R u84 Z1035 84),(R Z5602 u96 96),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2030,(R Z7285 u74 74),Z2030,Z2030⟩,Z2982,(R Z4436 u102 102)⟩,⟨⟨(R u29 Z1255 29),(R (R Z5745 u96 96) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2314 109),(R (R Z7577 u24 24) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u127 Z3255 127),Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4703 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1357 u74 74),(R (R Z5807 u102 102) u112 112),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u49 Z2492 49),(R Z7611 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3341⟩,⟨⟨(R u1 Z195 1),(R (R Z4886 u60 60) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1553,(R (R Z6868 u64 64) u108 108),Z1553,Z1553⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7722 u64 64),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5518 u60 60),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,Z7137,Z1833,Z1833⟩,(R u127 Z2831 127),(R Z3998 u72 72)⟩,⟨⟨(R Z1117 u24 24),(R (R Z5658 u96 96) u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2139,(R Z7363 u108 108),Z2139,Z2139⟩,(R u127 Z3026 127),Z4507⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4811 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1401,(R Z5864 u112 112),Z1401,Z1401⟩,⟨(R u113 Z2516 113),(R Z7646 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3427⟩,⟨⟨(R u15 Z305 15),Z5424,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1659,Z7028,Z1659,Z1659⟩,⟨(R u84 Z2672 84),Z7744,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3732⟩,⟨⟨Z934,(R Z5540 u96 96),Z934,Z934⟩,⟨(R Z1870 u108 108),(R Z7180 u74 74),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2880,(R (R Z4038 u60 60) u72 72)⟩,⟨⟨Z1146,(R Z5698 u112 112),Z1146,Z1146⟩,⟨Z2193,(R Z7507 u24 24),Z2193,Z2193⟩,Z3080,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4835 u60 60) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z6808,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u113 Z2550 113),(R (R Z7667 u24 24) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3506⟩,⟨⟨(R u65 Z452 65),(R (R Z5455 u96 96) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1759 u102 102),Z7064,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2750,(R Z7776 u108 108),Z2750,Z2750⟩,Z3793⟩,⟨⟨(R u84 Z1020 84),Z5575,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u103 Z2009 103),(R (R Z7256 u64 64) u74 74),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u113 Z2933 113),(R Z4387 u102 102)⟩,⟨⟨Z1193,(R (R Z5723 u96 96) u102 102),Z1193,Z1193⟩,⟨(R Z2241 u111 111),Z7542,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3182 u64 64),(R (R Z4604 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4856 u60 60) u72 72) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1489 93),Z6846,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2587 49),(R Z7696 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5489 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1815,(R Z7108 u24 24),Z1815,Z1815⟩,⟨Z2787,(R Z7807 u64 64),Z2787,Z2787⟩,Z3854⟩,⟨⟨(R u84 Z1039 84),(R Z5606 u96 96),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2045,Z7312,Z2045,Z2045⟩,Z2986,Z4456⟩,⟨⟨(R u93 Z1292 93),(R (R Z5756 u102 102) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2329,Z7588,Z2329,Z2329⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4723 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1363,(R Z5812 u102 102),Z1363,Z1363⟩,⟨(R u49 Z2497 49),(R Z7633 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3357⟩,⟨⟨(R u65 Z232 65),(R (R Z4891 u60 60) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1564 29),(R Z6882 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7731 u64 64),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3675⟩,⟨⟨Z883,Z5525,Z883,Z883⟩,⟨Z1837,Z7141,Z1837,Z1837⟩,Z2846,(R (R Z4007 u72 72) u96 96)⟩,⟨⟨Z1124,Z5665,Z1124,Z1124⟩,⟨Z2151,(R Z7369 u64 64),Z2151,Z2151⟩,(R u127 Z3031 127),(R (R Z4520 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4816 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1406,(R Z6451 u24 24),Z1406,Z1406⟩,⟨(R u113 Z2521 113),(R (R Z7653 u24 24) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3464⟩,⟨⟨(R u103 Z345 103),Z5429,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7040 u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2682 49),(R Z7750 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3739⟩,⟨⟨(R Z960 u20 20),(R Z5552 u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7219 u74 74),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2884,Z4314⟩,⟨⟨(R Z1169 u24 24),Z5703,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2209,Z7522,Z2209,Z2209⟩,Z3089,Z4568⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4840 u72 72) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1454 84),(R Z6824 u24 24),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u113 Z2554 113),(R (R (R Z7672 u24 24) u64 64) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3536⟩,⟨⟨(R Z483 u12 12),(R Z5460 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1763 u102 102),Z7086,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2764,(R (R Z7781 u64 64) u108 108),Z2764,Z2764⟩,Z3799⟩,⟨⟨(R u84 Z1025 84),(R Z5581 u60 60),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z2016 103),(R Z7261 u74 74),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2946,(R Z4410 u60 60)⟩,⟨⟨Z1199,(R (R Z5735 u60 60) u96 96),Z1199,Z1199⟩,⟨Z2253,(R Z7546 u108 108),Z2253,Z2253⟩,(R Z3205 u125 125),(R (R Z4611 u60 60) u102 102)⟩⟩,⟨⟨⟨Z148,(R Z4864 u72 72),Z148,Z148⟩,⟨(R u29 Z1501 29),Z6850,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2591 49),Z7701,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3616⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z5494 u112 112),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1821,(R Z7112 u24 24),Z1821,Z1821⟩,⟨(R u103 Z2816 103),(R Z7817 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3866⟩,⟨⟨(R u29 Z1044 29),(R (R Z5620 u102 102) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2049,(R Z7332 u24 24),Z2049,Z2049⟩,Z2990,(R Z4470 u96 96)⟩,⟨⟨Z1307,(R Z5769 u112 112),Z1307,Z1307⟩,⟨(R u45 Z2334 45),Z7597,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u127 Z3295 127),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4802 u72 72) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1380,(R Z5847 u60 60),Z1380,Z1380⟩,⟨(R u113 Z2508 113),(R Z7637 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3385⟩,⟨⟨Z251,(R (R Z4896 u72 72) u112 112),Z251,Z251⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6989,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u84 Z2663 84),Z7736,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3710⟩,⟨⟨Z908,Z5530,Z908,Z908⟩,⟨Z1848,Z7146,Z1848,Z1848⟩,Z2871,(R (R Z4015 u72 72) u102 102)⟩,⟨⟨Z1133,(R (R Z5675 u102 102) u112 112),Z1133,Z1133⟩,⟨Z2158,(R Z7377 u108 108),Z2158,Z2158⟩,Z3035,(R (R Z4534 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4821 u72 72) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1410,(R Z6567 u64 64),Z1410,Z1410⟩,⟨(R u49 Z2525 49),(R (R Z7659 u24 24) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3489⟩,⟨⟨Z366,(R Z5440 u60 60),Z366,Z366⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7045 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2713 113),(R Z7758 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3759⟩,⟨⟨(R u84 Z970 84),(R (R Z5556 u60 60) u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1945,(R (R (R Z7231 u24 24) u74 74) u108 108),Z1945,Z1945⟩,Z2888,(R Z4350 u112 112)⟩,⟨⟨Z1177,(R Z5711 u96 96),Z1177,Z1177⟩,⟨(R Z2215 u47 47),Z7531,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R Z3102 u108 108),(R Z4578 u60 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4846 u60 60) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1470 29),Z6830,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2558 113),(R Z7680 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3564⟩,⟨⟨(R u15 Z531 15),(R Z5468 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1789,Z7097,Z1789,Z1789⟩,⟨Z2775,(R Z7798 u108 108),Z2775,Z2775⟩,Z3821⟩,⟨⟨(R u84 Z1031 84),(R Z5593 u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z7268 u74 74),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,Z2975,Z4422⟩,⟨⟨(R u84 Z1234 84),(R (R Z5740 u60 60) u96 96),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z7569 u24 24),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R Z3209 u125 125),Z4652⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4870 u72 72) u102 102),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u29 Z1507 29),Z6857,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2605 113),Z7707,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),(R (R Z5500 u60 60) u112 112),(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨Z1825,(R (R Z7117 u24 24) u64 64),Z1825,Z1825⟩,⟨Z2820,(R Z7825 u108 108),Z2820,Z2820⟩,Z3875⟩,⟨⟨(R u93 Z1082 93),(R Z5633 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2084 45),(R Z7341 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2994,(R Z4494 u112 112)⟩,⟨⟨Z1323,(R (R Z5797 u102 102) u112 112),Z1323,Z1323⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7602,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3318,Z4688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23725 ok23725)
