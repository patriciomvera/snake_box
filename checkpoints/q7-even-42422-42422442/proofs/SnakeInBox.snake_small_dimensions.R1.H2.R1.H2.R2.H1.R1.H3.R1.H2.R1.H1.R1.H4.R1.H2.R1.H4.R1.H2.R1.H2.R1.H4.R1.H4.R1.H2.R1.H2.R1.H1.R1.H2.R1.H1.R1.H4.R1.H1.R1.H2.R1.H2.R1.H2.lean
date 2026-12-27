import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s18306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871619387416) (lf 57349) (lf 57349)) (node (lf 11068532865973856010252) (lf 1130511267736879112) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 1108003719927611542) (lf 3309863)) (node (node (lf 110511187370119) (lf 7822338307344378200092) (lf 110511187370119) (lf 110511187370119)) (node (lf 1515673) (lf 1130538761970434152) (lf 1515673) (lf 1515673)) (lf 14967038111) (lf 107212852920336)) (node (node (lf 117108525703317) (lf 900818886352863276) (lf 117108525703317) (lf 117108525703317)) (node (lf 117111478853765) (lf 1153052356020912142) (lf 117111478853765) (lf 117111478853765)) (lf 128108541542600) (lf 13086605356)) (node (node (lf 1286173) (lf 123157382692916) (lf 1286173) (lf 1286173)) (node (lf 121510062301381) (lf 17181868148) (lf 121510062301381) (lf 121510062301381)) (lf 974953) (lf 918817891967762448))) (node (node (node (lf 1597579) (lf 109961363914776) (lf 1597579) (lf 1597579)) (node (lf 31339638579237) (lf 10403102742) (lf 31339638579237) (lf 31339638579237)) (lf 778315) (lf 3195205)) (node (node (lf 24740957921293) (lf 900806791724892190) (lf 24740957921293) (lf 24740957921293)) (node (lf 2056371) (lf 108860778528776) (lf 2056371) (lf 2056371)) (lf 1990885) (lf 7516741648)) (node (node (lf 47830836387863) (lf 963882476215304236) (lf 47830836387863) (lf 47830836387863)) (node (lf 8486466154191170060422) (lf 1153030366324899862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130307833233612) (lf 12214362166)) (node (node (lf 855771350710796430) (lf 1008906379606097974) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 62128917192777) (lf 9076897063737167347768) (lf 62128917192777) (lf 62128917192777)) (lf 141304224719085) (lf 10603446288))) (node (node (node (lf 11074117765) (lf 1008889886931681304) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424759956) (lf 16846323828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1663131) (lf 3318163)) (node (node (lf 9597698182) (lf 8264961087021922041886) (lf 9597698182) (lf 9597698182)) (node (lf 1564735) (lf 8781541966586139164680) (lf 1564735) (lf 1564735)) (lf 7852564549) (lf 878288799225069596)) (node (node (lf 100615985488007) (lf 963869282075574318) (lf 100615985488007) (lf 100615985488007)) (node (lf 5436416009) (lf 134152767569976) (lf 5436416009) (lf 5436416009)) (lf 16443662547) (lf 954875284275494988)) (node (node (lf 1026919682161262724) (lf 9298167929425630068808) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7852433477) (lf 8707908146763358076998) (lf 7852433477) (lf 7852433477)) (lf 3482023) (lf 918833285130780688))) (node (node (node (lf 13355786375) (lf 85769423519772) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925158) (lf 1130538757541249062) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101304989) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 7896161313535881281566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2105529) (lf 8707691942095406694412) (lf 2105529) (lf 2105529)) (lf 7986798663) (lf 1134996726765027356)) (node (node (lf 31337759285257) (lf 1008922871206674478) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663051) (lf 127557308317776) (lf 1663051) (lf 1663051)) (lf 1103514964915290292) (lf 16913031292)) (node (node (lf 15637717129) (lf 123159664394326) (lf 15637717129) (lf 15637717129)) (node (lf 9003002017000365523092) (lf 1153056760509939822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440925) (lf 15033171984)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83565971079192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142112669538808283150) (lf 1130531058946473992) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 794711) (lf 3506477)) (node (node (lf 13490004101) (lf 116558702215196) (lf 13490004101) (lf 13490004101)) (node (lf 516139) (lf 1130538762775740532) (lf 516139) (lf 516139)) (lf 141302345490641) (lf 13086588944)) (node (node (lf 99516339626117) (lf 98963563118636) (lf 99516339626117) (lf 99516339626117)) (node (lf 7822338331541218279556) (lf 130851816718356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15772246187) (lf 100066497314862)) (node (node (lf 10478164998020038606860) (lf 9298113875234985246772) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 121509793800333) (lf 8707908129171172032550) (lf 121509793800333) (lf 121509793800333)) (lf 7852597305) (lf 85764859985936))) (node (node (node (lf 1409359877) (lf 112160387203096) (lf 1409359877) (lf 1409359877)) (node (lf 93091568025198314593337364) (lf 16845684774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810643) (lf 3375437)) (node (node (lf 112710479093899) (lf 963857187447603230) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094074925) (lf 134149546344456) (lf 4094074925) (lf 4094074925)) (lf 1990887) (lf 702645109250031640)) (node (node (lf 87421443301523) (lf 14227767340) (lf 87421443301523) (lf 87421443301523)) (node (lf 57729259987013) (lf 17181212708) (lf 57729259987013) (lf 57729259987013)) (lf 16040935654) (lf 918844280247222307)) (node (node (lf 303139) (lf 918844282663174216) (lf 303139) (lf 303139)) (node (lf 123709085556937) (lf 8560181070686570725444) (lf 123709085556937) (lf 123709085556937)) (lf 9335178535360133824700) (lf 3087368208))) (node (node (node (lf 13221798021) (lf 6641539521041959993372) (lf 13221798021) (lf 13221798021)) (node (lf 31339772796967) (lf 2097307) (lf 31339772796967) (lf 31339772796967)) (lf 6510321741) (lf 3514795)) (node (node (lf 44531361898509) (lf 7896107270340352737310) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228243487) (lf 1153035862943596552) (lf 4228243487) (lf 4228243487)) (lf 16443580645) (lf 900805692213452828)) (node (node (lf 6715326495144419672198) (lf 918844280247222318) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 110514274869385) (lf 114362363281476) (lf 110514274869385) (lf 110514274869385)) (lf 16309182643) (lf 1135019264605519939)) (node (node (lf 12282290311) (lf 13691125836) (lf 12282290311) (lf 12282290311)) (node (lf 102762974726246480931749908) (lf 1153056757825585222) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3211529) (lf 12214255632))) (node (node (node (lf 11208417415) (lf 85769423536156) (lf 11208417415) (lf 11208417415)) (node (lf 31339772813337) (lf 1130537659237564472) (lf 31339772813337) (lf 31339772813337)) (lf 16980353229) (lf 3473789)) (node (node (lf 46732801155093) (lf 8265105202209998159902) (lf 46732801155093) (lf 46732801155093)) (node (lf 614467) (lf 101164599672846) (lf 614467) (lf 614467)) (lf 16577798375) (lf 89620801241118)) (node (node (lf 84122774184073) (lf 117655261069358) (lf 84122774184073) (lf 84122774184073)) (node (lf 1053954476615417994) (lf 135253889826896) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 974903) (lf 116555749425219)) (node (node (lf 15637880969) (lf 138553498501216) (lf 15637880969) (lf 15637880969)) (lf 5839052823) (lf 3359007) (lf 116555749425168)))) (node (node (node (node (lf 1335429) (lf 83570400264216) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 140747891343368) (lf 3691421747) (lf 3691421747)) (lf 794709) (lf 3506479)) (node (node (lf 9597722763) (lf 954848890426392604) (lf 9597722763) (lf 9597722763)) (node (lf 1548467) (lf 81372987424776) (lf 1548467) (lf 1548467)) (lf 140752589668572) (lf 1335312)) (node (node (lf 6641530511650192507012) (lf 918844280247222316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1630279) (lf 9002839851673342902292) (lf 1630279) (lf 1630279)) (lf 68727060930637) (lf 123156241842222)) (node (node (lf 990895282651873420) (lf 7896107283534492270646) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8707854109071898132620) (lf 9002947957855609290808) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056435) (lf 10469212176))) (node (node (node (lf 2483134469) (lf 117657945423896) (lf 2483134469) (lf 2483134469)) (node (lf 134702322573461) (lf 13288824902) (lf 134702322573461) (lf 134702322573461)) (lf 1827027) (lf 3375445)) (node (node (lf 112159649513604) (lf 10603577374) (lf 112159649513604) (lf 112159649513604)) (node (lf 8389107757) (lf 7305793433487435923464) (lf 8389107757) (lf 8389107757)) (lf 1925315) (lf 10201096216)) (node (node (lf 100615985504407) (lf 16912449580) (lf 100615985504407) (lf 100615985504407)) (node (lf 4899528713) (lf 135251071254566) (lf 4899528713) (lf 4899528713)) (lf 62129856946281) (lf 954873077803057219)) (node (node (lf 1351843) (lf 13422690376) (lf 1351843) (lf 1351843)) (node (lf 5839167571) (lf 1153030369411907652) (lf 5839167571) (lf 5839167571)) (lf 210014103650366) (lf 360464))) (node (node (node (lf 2617319431) (lf 8264852999531353325596) (lf 2617319431) (lf 2617319431)) (node (lf 65424633258007) (lf 1130511269615927332) (lf 65424633258007) (lf 65424633258007)) (lf 8389369941) (lf 3375473)) (node (node (lf 1225023080250851340) (lf 112160789856286) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1564831) (lf 9003074032256896827400) (lf 1564831) (lf 1564831)) (lf 15906676933) (lf 10469531676)) (node (node (lf 7896026205551489900678) (lf 963882476215304238) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 114912455598217) (lf 135253084520516) (lf 114912455598217) (lf 114912455598217)) (lf 7852433461) (lf 14362894422)) (node (node (lf 1515687) (lf 8265105227498765598796) (lf 1515687) (lf 1515687)) (node (lf 134705007206597) (lf 1153049061915164752) (lf 134705007206597) (lf 134705007206597)) (lf 3457297) (lf 1008916274136809488))) (node (node (node (lf 40133852274697) (lf 9297969746852769595420) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639157) (lf 1044942876092203076) (lf 12416639157) (lf 12416639157)) (lf 6510338135) (lf 3383707)) (node (node (lf 86321931657363) (lf 1134993975838375966) (lf 86321931657363) (lf 86321931657363)) (node (lf 1663171) (lf 130851414065166) (lf 1663171) (lf 1663171)) (lf 16040911047) (lf 10603749406)) (node (node (lf 101165338640520) (lf 109963242962996) (lf 101165338640520) (lf 101165338640520)) (node (lf 59928820162573) (lf 135255500439656) (lf 59928820162573) (lf 59928820162573)) (lf 135805189939383) (lf 123156241973344)) (node (node (lf 128654337392778) (lf 1135023662652325972) (lf 128654337392778) (lf 128654337392778)) (lf 118211661586583) (lf 3522847) (lf 138546787516432)))) (node (node (node (node (lf 1335431) (lf 1008889885857529880) (lf 1335431) (lf 1335431)) (node (lf 12282388627) (lf 10403037198) (lf 12282388627) (lf 12282388627)) (lf 794697) (lf 3359035)) (node (node (lf 13624270987) (lf 1008892085954936860) (lf 13624270987) (lf 13624270987)) (node (lf 1564843) (lf 8707538817509052563464) (lf 1564843) (lf 1564843)) (lf 843877) (lf 116561319460880)) (node (node (lf 7822230220957683957892) (lf 1008916274136809516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 118210990497927) (lf 108861718052886) (lf 118210990497927) (lf 118210990497927)) (lf 139104127639757) (lf 954862082686738484)) (node (node (lf 10551960965571011592206) (lf 8265096208204882935862) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535388905489) (lf 1153049060304551992) (lf 44535388905489) (lf 44535388905489)) (lf 1711436585663037500) (lf 86864371630096))) (node (node (node (lf 9463472261) (lf 7896161310237346398232) (lf 9463472261) (lf 9463472261)) (node (lf 134702859460757) (lf 16846258284) (lf 134702859460757) (lf 134702859460757)) (lf 1728715) (lf 3440987)) (node (node (lf 25840603766799) (lf 7379508364282998194206) (lf 25840603766799) (lf 25840603766799)) (node (lf 2072765) (lf 8781532959386884407304) (lf 2072765) (lf 2072765)) (lf 8929278100447367282850) (lf 83570400452632)) (node (node (lf 118209782161559) (lf 123152819290156) (lf 118209782161559) (lf 118209782161559)) (node (lf 7047028805) (lf 114361557975096) (lf 7047028805) (lf 7047028805)) (lf 1657386792662138960) (lf 1135017070347386952)) (node (node (lf 1351717) (lf 9298113886230101524552) (lf 1351717) (lf 1351717)) (node (lf 16309215443) (lf 9076843027138708570180) (lf 16309215443) (lf 16309215443)) (lf 3195139) (lf 138546786959376))) (node (node (node (lf 2617434119) (lf 900805692213264412) (lf 2617434119) (lf 2617434119)) (node (lf 100617327796375) (lf 1130537657895387172) (lf 100617327796375) (lf 100617327796375)) (lf 8389369885) (lf 3539315)) (node (node (lf 12013707411) (lf 116558836432926) (lf 12013707411) (lf 12013707411)) (node (lf 2105535) (lf 114358605185036) (lf 2105535) (lf 2105535)) (lf 15369543845) (lf 963877533110681628)) (node (node (lf 31337759301653) (lf 15033172014) (lf 31337759301653) (lf 31337759301653)) (node (lf 936859236700815496) (lf 129755660517446) (lf 936859236700815496) (lf 936859236700815496)) (lf 134705544077493) (lf 917571)) (node (node (lf 15637733513) (lf 9298167931624653324364) (lf 15637733513) (lf 15637733513)) (node (lf 1098999269653364932) (lf 1153055660595642472) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227927) (lf 112157702848528))) (node (node (node (lf 9740205143286557491204) (lf 109961632350236) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416639129) (lf 1130531063107223622) (lf 12416639129) (lf 12416639129)) (lf 6376054815) (lf 3506559)) (node (node (lf 117108525670547) (lf 116553870065708) (lf 117108525670547) (lf 117108525670547)) (node (lf 97926681115941660810297348) (lf 9002839848374808018958) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1908841) (lf 1008913529518686238)) (node (node (lf 1286299) (lf 9298059832039456702516) (lf 1286299) (lf 1286299)) (node (lf 100344827939109294114947084) (lf 17181802604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 135805122822326) (lf 83565836697616)) (node (node (lf 11068532865973856059428) (lf 10402988040) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 135804116066455) (lf 3162407) (lf 85772107743256))))) (node (node (node (node (node (lf 548871) (lf 7895918115857467949080) (lf 548871) (lf 548871)) (node (lf 61026049810447) (lf 891797947497889800) (lf 61026049810447) (lf 61026049810447)) (lf 1108007568553853078) (lf 3375405)) (node (node (lf 13490004103) (lf 7896125283639350624284) (lf 13490004103) (lf 13490004103)) (node (lf 499755) (lf 140753058881640) (lf 499755) (lf 499755)) (lf 1843297) (lf 89620801110032)) (node (node (lf 99516071190661) (lf 918833285130780716) (lf 99516071190661) (lf 99516071190661)) (node (lf 125908377247941) (lf 82473304375316) (lf 125908377247941) (lf 125908377247941)) (lf 16040960235) (lf 98966985670700)) (node (node (lf 10478020865789331144716) (lf 12080513076) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 130306155323589) (lf 17181884534) (lf 130306155323589) (lf 130306155323589)) (lf 7986815033) (lf 10200743952))) (node (node (node (lf 1597587) (lf 7822320290746845429784) (lf 1597587) (lf 1597587)) (node (lf 33538930286629) (lf 16845553686) (lf 33538930286629) (lf 33538930286629)) (lf 778267) (lf 3293509)) (node (node (lf 42333143965709) (lf 918821190502809630) (lf 42333143965709) (lf 42333143965709)) (node (lf 2056347) (lf 114358336749576) (lf 2056347) (lf 2056347)) (lf 1876163) (lf 13087146000)) (node (node (lf 47832447000599) (lf 1008918473160097836) (lf 47832447000599) (lf 47832447000599)) (node (lf 1035945575395639430) (lf 8707908120375079010326) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 138554371817676) (lf 954863182198366262)) (node (node (lf 999886538786652302) (lf 9298167919530025418806) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 53331750363153) (lf 1153055657374416952) (lf 53331750363153) (lf 53331750363153)) (lf 141304224719069) (lf 954849988058529808))) (node (node (node (lf 13221601413) (lf 9298167903037351002136) (lf 13221601413) (lf 13221601413)) (node (lf 9002839869819446395028) (lf 16509747227) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9224371956932425629850) (lf 3375457)) (node (node (lf 10604372106) (lf 7527172388865490616350) (lf 10604372106) (lf 10604372106)) (node (lf 4228309039) (lf 1153030365385375752) (lf 4228309039) (lf 4228309039)) (lf 7852564517) (lf 89620667007004)) (node (node (lf 118208171532423) (lf 12214255662) (lf 118208171532423) (lf 118208171532423)) (node (lf 7047028745) (lf 135252279214136) (lf 7047028745) (lf 7047028745)) (lf 16443662515) (lf 963882476215304259)) (node (node (lf 1368103) (lf 1135017065582559304) (lf 1368103) (lf 1368103)) (node (lf 5704818709) (lf 9076843028238220197958) (lf 5704818709) (lf 5704818709)) (lf 3514795) (lf 12080021520))) (node (node (node (lf 10134610055) (lf 900805692213280796) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651925142) (lf 1130531062167699512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832804045) (lf 3375485)) (node (node (lf 1220629) (lf 8265096195010743402526) (lf 1220629) (lf 1220629)) (node (lf 140750240579768) (lf 1153049057351761932) (lf 140750240579768) (lf 140750240579768)) (lf 7986798631) (lf 1134992876326379548)) (node (node (lf 1677893641) (lf 116555749425198) (lf 1677893641) (lf 1677893641)) (node (lf 15772262603) (lf 129756331606096) (lf 15772262603) (lf 15772262603)) (lf 1135041811574325428) (lf 963886874261880899)) (node (node (lf 1515657) (lf 14362214486) (lf 1515657) (lf 1515657)) (node (lf 1098999269653250196) (lf 1153056760912593012) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3473693) (lf 917520)))) (node (node (node (node (lf 1106053) (lf 900803493190008856) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852390) (lf 1130533257969762312) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 712777) (lf 3359023)) (node (node (lf 13490135177) (lf 117658213859356) (lf 13490135177) (lf 13490135177)) (node (lf 417835) (lf 8707493781512778776584) (lf 417835) (lf 417835)) (lf 141302345474257) (lf 13086605328)) (node (node (lf 117108525670533) (lf 1135006070465789996) (lf 117108525670533) (lf 117108525670533)) (node (lf 8412634141899923931268) (lf 134150351650836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9224444023324234301610) (lf 1335342)) (node (node (lf 121506572181645) (lf 963869283820683316) (lf 121506572181645) (lf 121506572181645)) (node (lf 130305886822541) (lf 1153049059096592422) (lf 130305886822541) (lf 130305886822541)) (lf 958521) (lf 85764994203664))) (node (node (node (lf 2483101701) (lf 8265060162915189489688) (lf 2483101701) (lf 2483101701)) (node (lf 101716973740181) (lf 16845832248) (lf 101716973740181) (lf 101716973740181)) (lf 1810635) (lf 3391821)) (node (node (lf 112710479093893) (lf 1008893184392396830) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094074909) (lf 135249057988616) (lf 4094074909) (lf 4094074909)) (lf 1892547) (lf 711652308504789016)) (node (node (lf 100615582834835) (lf 14362001452) (lf 100615582834835) (lf 100615582834835)) (node (lf 40136939708425) (lf 108862791794726) (lf 40136939708425) (lf 40136939708425)) (lf 16040935654) (lf 918844280247222339)) (node (node (lf 319523) (lf 9298077857433082495048) (lf 319523) (lf 319523)) (node (lf 14027423944) (lf 8707755023276515573828) (lf 14027423944) (lf 14027423944)) (lf 210014640652382) (lf 98959536521232))) (node (node (node (lf 1105927) (lf 7526983236581629083676) (lf 1105927) (lf 1105927)) (node (lf 65424767508519) (lf 2097403) (lf 65424767508519) (lf 65424767508519)) (lf 8389402717) (lf 3539297)) (node (node (lf 44531361898505) (lf 8265042151815214858270) (lf 44531361898505) (lf 44531361898505)) (node (lf 516143) (lf 8707908112678497615880) (lf 516143) (lf 516143)) (lf 15638241477) (lf 900827138327379996)) (node (node (lf 7895918115861830975622) (lf 13422362670) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 128107132035271) (lf 127556503011396) (lf 128107132035271) (lf 128107132035271)) (lf 2007157) (lf 14227767363)) (node (node (lf 15503646887) (lf 138552156323916) (lf 15503646887) (lf 15503646887)) (node (lf 134704470319301) (lf 8707908152260916215888) (lf 134704470319301) (lf 134704470319301)) (lf 3293449) (lf 918844280247222288))) (node (node (node (lf 13355901063) (lf 7379508363183486566428) (lf 13355901063) (lf 13355901063)) (node (lf 3825655861) (lf 1130538758749208632) (lf 3825655861) (lf 3825655861)) (lf 14832738461) (lf 3506557)) (node (node (lf 29139004465157) (lf 963857189192777758) (lf 29139004465157) (lf 29139004465157)) (node (lf 680003) (lf 114358739402766) (lf 680003) (lf 680003)) (lf 15638257863) (lf 810734798842003486)) (node (node (lf 828746454143238280) (lf 123152819290158) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1679437) (lf 17181573200) (lf 1679437) (lf 1679437)) (lf 7986667575) (lf 116561319690324)) (node (node (lf 1044936279761125512) (lf 16912449648) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 7986667543) (lf 3408159) (lf 1135023662652096528)))) (node (node (node (node (lf 1597573) (lf 918817891967942680) (lf 1597573) (lf 1597573)) (node (lf 12282405043) (lf 10403020812) (lf 12282405043) (lf 12282405043)) (lf 696393) (lf 3391797)) (node (node (lf 11476770955) (lf 9298113862040845713436) (lf 11476770955) (lf 11476770955)) (node (lf 1548459) (lf 8707529810309797806088) (lf 1548459) (lf 1548459)) (lf 1153045214564942032) (lf 548880)) (node (node (lf 7822122132367603810436) (lf 13422362668) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12027736542807803314182) (lf 8707908119275567382548) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 68727060930605) (lf 10939662382)) (node (node (lf 8117414155484147122316) (lf 117659958689846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8707854107422429315212) (lf 9076734934150581715000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056427) (lf 954848888546885648))) (node (node (node (lf 4630618117) (lf 123155503644696) (lf 4630618117) (lf 4630618117)) (node (lf 103916265447573) (lf 16845946950) (lf 103916265447573) (lf 103916265447573)) (lf 1827019) (lf 3424599)) (node (node (lf 112160656171146) (lf 954849988058660894) (lf 112160656171146) (lf 112160656171146)) (node (lf 8389107741) (lf 7674728314962298044424) (lf 8389107741) (lf 8389107741)) (lf 1925283) (lf 13087473688)) (node (node (lf 118208171548823) (lf 1008922871206674476) (lf 118208171548823) (lf 118208171548823)) (node (lf 57729259986953) (lf 17181229094) (lf 57729259986953) (lf 57729259986953)) (lf 62129856946257) (lf 963880277192015939)) (node (node (lf 1368227) (lf 138551887888456) (lf 1368227) (lf 1368227)) (node (lf 14430150867) (lf 8560226106682844512324) (lf 14430150867) (lf 14430150867)) (lf 17249050849) (lf 116553870049296))) (node (node (node (lf 4764803079) (lf 711654510547943452) (lf 4764803079) (lf 4764803079)) (node (lf 65424633159703) (lf 891802896575283236) (lf 65424633159703) (lf 65424633159703)) (lf 6241820701) (lf 3408241)) (node (node (lf 1225023080250834952) (lf 7822338308443889827870) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12819292319) (lf 1153056753664835592) (lf 12819292319) (lf 12819292319)) (lf 15906676901) (lf 13087506460)) (node (node (lf 7896026205551422750854) (lf 112157702848558) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 128106595131529) (lf 17181474884) (lf 128106595131529) (lf 128106595131529)) (lf 68727329169461) (lf 15033172035)) (node (node (lf 1368201) (lf 963882477960216652) (lf 1368201) (lf 1368201)) (node (lf 121510330671253) (lf 8781713156148537688168) (lf 121510330671253) (lf 121510330671253)) (lf 3490065) (lf 1135017065582231568))) (node (node (node (lf 9739988966106397196292) (lf 7822239228152575868956) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101717107974297) (lf 1130531062973005892) (lf 101717107974297) (lf 101717107974297)) (lf 794719) (lf 3408255)) (node (node (lf 99516071190675) (lf 100059182383148) (lf 99516071190675) (lf 99516071190675)) (node (lf 1728707) (lf 135249460641806) (lf 1728707) (lf 1728707)) (lf 16577781959) (lf 13087522846)) (node (node (lf 101165338624136) (lf 7822320306140008218676) (lf 101165338624136) (lf 101165338624136)) (node (lf 59928551661581) (lf 17181769832) (lf 59928551661581) (lf 59928551661581)) (lf 135805928259798) (lf 123158389456992)) (node (node (lf 59926403964965) (lf 1008923971792142422) (lf 59926403964965) (lf 59926403964965)) (lf 135804116164759) (lf 3178789) (lf 702645107706527768)))) (node (node (node (node (lf 1597575) (lf 7379508360984463310872) (lf 1597575) (lf 1597575)) (node (lf 16308953267) (lf 16845488142) (lf 16308953267) (lf 16308953267)) (lf 794649) (lf 3391803)) (node (node (lf 13624500363) (lf 9298167905236374257692) (lf 13624500363) (lf 13624500363)) (node (lf 2056383) (lf 1153003977105915912) (lf 2056383) (lf 2056383)) (lf 106994141370981130044981282) (lf 117653516083216)) (node (node (lf 7822230220957885309060) (lf 109958679560236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1035945575462789314) (lf 130851950936086) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 139104127590605) (lf 963869282075697204)) (node (node (lf 10551960982613777399830) (lf 9298113876334496874550) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 62128917192781) (lf 8781713129760258621496) (lf 62128917192781) (lf 62128917192781)) (lf 1711436585662906428) (lf 86864505847824))) (node (node (node (lf 10000343173) (lf 8265096191712208519192) (lf 10000343173) (lf 10000343173)) (node (lf 134702322458773) (lf 15973179502) (lf 134702322458773) (lf 134702322458773)) (lf 2056403) (lf 3473755)) (node (node (lf 9961448974183116652550) (lf 7822230222052832739358) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12685058205) (lf 1153029265873731592) (lf 12685058205) (lf 12685058205)) (lf 7047258149) (lf 1134990677303123992)) (node (node (lf 100615985488019) (lf 1135030259721961516) (lf 100615985488019) (lf 100615985488019)) (node (lf 4899512329) (lf 127555697705016) (lf 4899512329) (lf 4899512329)) (lf 1657386792527921232) (lf 13690830915)) (node (node (lf 10773348923200854310916) (lf 8265105225299742343240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430134419) (lf 1153049061109858372) (lf 14430134419) (lf 14430134419)) (lf 3219847) (lf 376848))) (node (node (node (lf 4765048839) (lf 918820090991181852) (lf 4765048839) (lf 4765048839)) (node (lf 135801968418967) (lf 1130538757407031332) (lf 135801968418967) (lf 135801968418967)) (lf 15101305045) (lf 3252619)) (node (node (lf 14161191059) (lf 117658348077086) (lf 14161191059) (lf 14161191059)) (node (lf 1548473) (lf 129751768203276) (lf 1548473) (lf 1548473)) (lf 9003074085041038983332) (lf 89620667564060)) (node (node (lf 1677910037) (lf 917550) (lf 1677910037) (lf 1677910037)) (node (lf 1044945627757707400) (lf 130855172161606) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1135041812513980628) (lf 1597552)) (node (node (lf 1515685) (lf 123159530176596) (lf 1515685) (lf 1515685)) (node (lf 990909030104334484) (lf 1153056760107286632) (lf 990909030104334484) (lf 990909030104334484)) (lf 3277079) (lf 1135019264605519888))) (node (node (node (lf 9740205143287027277830) (lf 7822320292945868685340) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1515701) (lf 1130537660177088582) (lf 1515701) (lf 1515701)) (lf 778271) (lf 3539327)) (node (node (lf 117110136283283) (lf 117653515911212) (lf 117110136283283) (lf 117110136283283)) (node (lf 117111747322053) (lf 1153035863346249742) (lf 117111747322053) (lf 117111747322053)) (lf 7584161865) (lf 89620801781790)) (node (node (lf 1302683) (lf 918833287546896436) (lf 1302683) (lf 1302683)) (node (lf 114912724082885) (lf 135255903092846) (lf 114912724082885) (lf 114912724082885)) (lf 7986913385) (lf 83565970915344)) (node (node (lf 11068532857727317475340) (lf 16845438984) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1108007568553951430) (lf 3211559) (lf 702645112269930520))))) (node (node (node (node (node (lf 548875) (lf 8264852997332330070040) (lf 548875) (lf 548875)) (node (lf 34637770711055) (lf 1130512367248523272) (lf 34637770711055) (lf 34637770711055)) (lf 712789) (lf 3391789)) (node (node (lf 10268778629) (lf 918820093407363100) (lf 10268778629) (lf 10268778629)) (node (lf 499739) (lf 1130534364192292972) (lf 499739) (lf 499739)) (lf 6510321745) (lf 86865915133968)) (node (node (lf 117108257235077) (lf 12080021548) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111747289221) (lf 1153003977911222292) (lf 117111747289221) (lf 117111747289221)) (lf 15906726091) (lf 112163272884268)) (node (node (lf 10478164980977407000588) (lf 7896161325630509187124) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912724033677) (lf 1153049058962374692) (lf 114912724033677) (lf 114912724033677)) (lf 974905) (lf 954846689523597328))) (node (node (node (lf 7158066364012550996100) (lf 7896107267041817853976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638464533) (lf 16845668388) (lf 31339638464533) (lf 31339638464533)) (lf 12765570287955020955674) (lf 3162439)) (node (node (lf 42334217707533) (lf 10603560990) (lf 42334217707533) (lf 42334217707533)) (node (lf 9224227824150015983770) (lf 127552476479496) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1876131) (lf 138546787147792)) (node (node (lf 47832447049751) (lf 112157702848556) (lf 47832447049751) (lf 47832447049751)) (node (lf 1646665) (lf 114360215797796) (lf 1646665) (lf 1646665)) (lf 138554371768524) (lf 963870381587324982)) (node (node (lf 999903581552459926) (lf 112163608428616) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 62127843385361) (lf 1153056756886061112) (lf 62127843385361) (lf 62127843385361)) (lf 9445872513900345000124) (lf 86868935032848))) (node (node (node (lf 11074183301) (lf 1134990677303492632) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424645268) (lf 16510050422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810525) (lf 3408225)) (node (node (lf 10604372102) (lf 109961766567966) (lf 10604372102) (lf 10604372102)) (node (lf 4228309023) (lf 8560226073697495678984) (lf 4228309023) (lf 4228309023)) (lf 6778560549) (lf 89620667023388)) (node (node (lf 118209782210711) (lf 963870381587218478) (lf 118209782210711) (lf 118209782210711)) (node (lf 114912455614661) (lf 17181376568) (lf 114912455614661) (lf 114912455614661)) (lf 16577880275) (lf 1008918473160097859)) (node (node (lf 10847144907794593103878) (lf 116561923440716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7852433429) (lf 1153049061244076102) (lf 7852433429) (lf 7852433429)) (lf 3547567) (lf 954862082686615568))) (node (node (node (lf 11208351879) (lf 10469359644) (lf 11208351879) (lf 11208351879)) (node (lf 9076626847213796245654) (lf 1130533261190987832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16980353237) (lf 3391869)) (node (node (lf 29139004497941) (lf 954849989938020382) (lf 29139004497941) (lf 29139004497941)) (node (lf 565315) (lf 9076870017950147264524) (lf 565315) (lf 565315)) (lf 6912794663) (lf 1135014318951071772)) (node (node (lf 3825410069) (lf 1135023662652096558) (lf 3825410069) (lf 3825410069)) (node (lf 13758980235) (lf 130855843250256) (lf 13758980235) (lf 13758980235)) (lf 2023543) (lf 1008922871206674499)) (node (node (lf 1908921) (lf 138552827412566) (lf 1908921) (lf 1908921)) (lf 1761367) (lf 3490077) (lf 16912449552)))) (node (node (node (node (lf 1138821) (lf 918817891967926296) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594852366) (lf 1130537656016338952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 5839069209) (lf 3408175)) (node (node (lf 900803497552822404) (lf 123155772080156) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11584834534455200006170) (lf 78074452492296) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1153045214564942032) (lf 109955995164688)) (node (node (lf 117110136348821) (lf 963870381587218476) (lf 117110136348821) (lf 117110136348821)) (node (lf 8412670170696942895236) (lf 135249863294996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1941613) (lf 548910)) (node (node (lf 846763051944411276) (lf 1135006070466281524) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8707854109071898132676) (lf 8560226100085774745656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 860217) (lf 810733698323546128))) (node (node (node (lf 4630585349) (lf 918817894384107544) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025331) (lf 13154607172) (lf 134702591025331) (lf 134702591025331)) (lf 2056413) (lf 3457357)) (node (node (lf 85771370446980) (lf 86868935147550) (lf 85771370446980) (lf 85771370446980)) (node (lf 8389107765) (lf 17180983304) (lf 8389107765) (lf 8389107765)) (lf 1892515) (lf 900803493190197272)) (node (node (lf 118207768879251) (lf 15033172012) (lf 118207768879251) (lf 118207768879251)) (node (lf 5436416071) (lf 114360350015526) (lf 5436416071) (lf 5436416071)) (lf 1958122) (lf 13422362691)) (node (node (lf 352291) (lf 117661166649416) (lf 352291) (lf 352291)) (node (lf 15034097868) (lf 8781541999571487998020) (lf 15034097868) (lf 15034097868)) (lf 210014640652350) (lf 109955994976272))) (node (node (node (lf 1006706695) (lf 86871887822876) (lf 1006706695) (lf 1006706695)) (node (lf 30239992635415) (lf 1130494776941264932) (lf 30239992635415) (lf 30239992635415)) (lf 6510321693) (lf 3162467)) (node (node (lf 44531361882121) (lf 900806794409476126) (lf 44531361882121) (lf 44531361882121)) (node (lf 516127) (lf 1153049057083326472) (lf 516127) (lf 516127)) (lf 15638241445) (lf 918820090991370268)) (node (node (lf 7896026205551489900690) (lf 109958679560238) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 114912455614601) (lf 129755526299716) (lf 114912455614601) (lf 114912455614601)) (lf 8389566549) (lf 14228676692)) (node (node (lf 1035927981061849222) (lf 7896161338824648720460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117112149942421) (lf 9003056057440805912656) (lf 117112149942421) (lf 117112149942421)) (lf 3244303) (lf 13422362640))) (node (node (node (lf 13356032135) (lf 7527082315773431414812) (lf 13356032135) (lf 13356032135)) (node (lf 3825655833) (lf 891820488761327684) (lf 3825655833) (lf 3825655833)) (lf 16980353181) (lf 3539325)) (node (node (lf 46732801187861) (lf 1008893185466564638) (lf 46732801187861) (lf 46732801187861)) (node (lf 1614019) (lf 127552879132686) (lf 1614019) (lf 1614019)) (lf 15638257831) (lf 900806791725080606)) (node (node (lf 84122707067016) (lf 1135030259721961518) (lf 84122707067016) (lf 84122707067016)) (node (lf 59928820162629) (lf 129757942218856) (lf 59928820162629) (lf 59928820162629)) (lf 7986667575) (lf 117655261069379)) (node (node (lf 3154485291) (lf 963886876006727764) (lf 3154485291) (lf 3154485291)) (lf 103367511432038389123694614) (lf 3473695) (lf 123152819290128)))) (node (node (node (node (lf 1138823) (lf 10200924184) (lf 1138823) (lf 1138823)) (node (lf 12148170899) (lf 16845471756) (lf 12148170899) (lf 12148170899)) (lf 5704851481) (lf 3424565)) (node (node (lf 13624254603) (lf 8265105201110486532124) (lf 13624254603) (lf 13624254603)) (node (lf 2056381) (lf 1153002877594271752) (lf 2056381) (lf 2056381)) (lf 140752589668560) (lf 1597456)) (node (node (lf 7822230220957885309074) (lf 954873077803057196) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 98531217821732469624815622) (lf 91269531746326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129722466349) (lf 918841538447507508)) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (node (lf 1712209) (lf 9003056044246666379320) (lf 1712209) (lf 1712209)) (lf 2072701) (lf 85769423388688))) (node (node (node (lf 4630683653) (lf 10201464856) (lf 4630683653) (lf 4630683653)) (node (lf 134702591025301) (lf 16846225512) (lf 134702591025301) (lf 134702591025301)) (lf 2056415) (lf 3359067)) (node (node (lf 112160656171140) (lf 963857187447619614) (lf 112160656171140) (lf 112160656171140)) (node (lf 1548469) (lf 8560172030501967134728) (lf 1548469) (lf 1548469)) (lf 1990851) (lf 954846689523949592)) (node (node (lf 100615582834823) (lf 1008923970718318636) (lf 100615582834823) (lf 100615582834823)) (node (lf 5436416069) (lf 107764488110136) (lf 5436416069) (lf 5436416069)) (lf 1657386792662171752) (lf 109958679560227)) (node (node (lf 1400995) (lf 7896161336625625464904) (lf 1400995) (lf 1400995)) (node (lf 16309199059) (lf 1153035866970128452) (lf 16309199059) (lf 16309199059)) (lf 17249042656) (lf 123151745122320))) (node (node (node (lf 1543626759) (lf 9297870667660967264284) (lf 1543626759) (lf 1543626759)) (node (lf 93696104730989123407855638) (lf 1130512369127571492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8389369933) (lf 3457393)) (node (node (lf 1543675923) (lf 918821192918990878) (lf 1543675923) (lf 1543675923)) (node (lf 1564857) (lf 8707529812508821061644) (lf 1564857) (lf 1564857)) (lf 16443547845) (lf 954870333855924252)) (node (node (lf 1253401) (lf 14227767342) (lf 1253401) (lf 1253401)) (node (lf 128107132035209) (lf 114362497499206) (lf 128107132035209) (lf 128107132035209)) (lf 139104664576181) (lf 15033983072)) (node (node (lf 1908903) (lf 9298122895628379537484) (lf 1908903) (lf 1908903)) (node (lf 134705007206549) (lf 9003074085033454960744) (lf 134705007206549) (lf 134705007206549)) (lf 3277077) (lf 13690830864))) (node (node (node (lf 79791760533807327459983364) (lf 8264961085922410414108) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1515703) (lf 1130533261996294212) (lf 1515703) (lf 1515703)) (lf 6510338079) (lf 3441023)) (node (node (lf 117108257235091) (lf 109955994992684) (lf 117108257235091) (lf 117108257235091)) (node (lf 1613893) (lf 17181032462) (lf 1613893) (lf 1613893)) (lf 16577781927) (lf 954849988058832926)) (node (node (lf 237595) (lf 7896107282434980642868) (lf 237595) (lf 237595)) (node (lf 100344827939109294114947140) (lf 134156257230956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 135805928259766) (lf 138546787516483)) (node (node (lf 59926403915789) (lf 1135024762163953750) (lf 59926403915789) (lf 59926403915789)) (lf 135804653068487) (lf 3195173) (lf 7379400274593406222360)))) (node (node (node (node (lf 1204363) (lf 98966247473176) (lf 1204363) (lf 1204363)) (node (lf 8929043885775664726162) (lf 1130493675953225742) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 598041) (lf 3522875)) (node (node (lf 7453250302387237781643) (lf 1134992876326748188) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466539) (lf 101164197019656) (lf 1466539) (lf 1466539)) (lf 1892581) (lf 123158389325840)) (node (node (lf 1237015) (lf 1135017065582231596) (lf 1237015) (lf 1237015)) (node (lf 963880284776317062) (lf 135249997512726) (lf 963880284776317062) (lf 963880284776317062)) (lf 1135037413930598604) (lf 1008913530995081268)) (node (node (lf 10551960982613777399822) (lf 8265105215404137693238) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 53331750395921) (lf 9003074058645175894072) (lf 53331750395921) (lf 53331750395921)) (lf 1711436585126035516) (lf 900806791724777488))) (node (node (node (lf 13221568645) (lf 954846691403137048) (lf 13221568645) (lf 13221568645)) (node (lf 6936804533563976614036) (lf 16846274670) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1728667) (lf 3490139)) (node (node (lf 86871016292486) (lf 9297969747952281223198) (lf 86871016292486) (lf 86871016292486)) (node (lf 16980091061) (lf 7674737322161552801800) (lf 16980091061) (lf 16980091061)) (lf 7315693637) (lf 734173611149213724)) (node (node (lf 118208171532435) (lf 138546787516460) (lf 118208171532435) (lf 118208171532435)) (node (lf 57729259970569) (lf 129754720993336) (lf 57729259970569) (lf 57729259970569)) (lf 13651122103080490516530) (lf 13691805772)) (node (node (lf 10773348927598900822020) (lf 963880278936961096) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8929188018558074372242) (lf 8560226107782356140102) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3227907) (lf 116553870065680))) (node (node (node (lf 9597689991) (lf 10469343260) (lf 9597689991) (lf 9597689991)) (node (lf 135801968320663) (lf 1130512369261789222) (lf 135801968320663) (lf 135801968320663)) (lf 15101305037) (lf 3449251)) (node (node (lf 12013723795) (lf 123155906297886) (lf 12013723795) (lf 12013723795)) (node (lf 17248526521) (lf 135249326424076) (lf 17248526521) (lf 17248526521)) (lf 7047274535) (lf 85769423708188)) (node (node (lf 1677910025) (lf 16912449582) (lf 1677910025) (lf 1677910025)) (node (lf 1044949476249747592) (lf 135253218738246) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1135041812513980596) (lf 16912769148)) (node (node (lf 1351817) (lf 14227996756) (lf 1351817) (lf 1351817)) (node (lf 1098999269653364884) (lf 9003083094431732973676) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3375389) (lf 14227767312))) (node (node (node (lf 9740205143287027277828) (lf 900805694897848348) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12416622745) (lf 1130533264412213352) (lf 12416622745) (lf 12416622745)) (lf 15101321431) (lf 83567380201488)) (node (node (lf 86321931657349) (lf 123151745138732) (lf 86321931657349) (lf 86321931657349)) (node (lf 112713432342661) (lf 9003056021156922195982) (lf 112713432342661) (lf 112713432342661)) (lf 15638257865) (lf 1134993975838007326)) (node (node (lf 1269907) (lf 9298077846437966217268) (lf 1269907) (lf 1269907)) (node (lf 114912724082829) (lf 17181818990) (lf 114912724082829) (lf 114912724082829)) (lf 974965) (lf 810731499300257808)) (node (node (lf 11068532865973856059404) (lf 1130494775062216712) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 999917328870719638) (lf 3227943) (lf 7379409281792660979736))))) (node (node (node (node (node (lf 548883) (lf 711652311524687896) (lf 548883) (lf 548883)) (node (lf 61026049777679) (lf 1044920334828765192) (lf 61026049777679) (lf 61026049777679)) (lf 5839167513) (lf 3457325)) (node (node (lf 110511187370117) (lf 9298077833243826683932) (lf 110511187370117) (lf 110511187370117)) (node (lf 516147) (lf 1130538762373087342) (lf 516147) (lf 516147)) (lf 1585320401457348688) (lf 107212987154448)) (node (node (lf 117110136316053) (lf 954862082686615596) (lf 117110136316053) (lf 117110136316053)) (node (lf 8412670172896167502018) (lf 101165002326036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906726059) (lf 13087146028)) (node (node (lf 10478164998020038606868) (lf 954862084565925940) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 130306155323533) (lf 8781713118765142343716) (lf 130306155323533) (lf 130306155323533)) (lf 958569) (lf 711654505045000208))) (node (node (node (lf 872488965) (lf 9298059816646293913624) (lf 872488965) (lf 872488965)) (node (lf 64325255864357) (lf 11141341222) (lf 64325255864357) (lf 64325255864357)) (lf 1827037) (lf 3293511)) (node (node (lf 42334217805837) (lf 954849988058644510) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548349) (lf 129751499767816) (lf 1548349) (lf 1548349)) (lf 1925351) (lf 138551552344080)) (node (node (lf 84023517546404981246148614) (lf 1135019264605519916) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4899528773) (lf 135250937036836) (lf 4899528773) (lf 4899528773)) (lf 7584210991) (lf 963877534855512118)) (node (node (lf 999903581552459918) (lf 7822338331533634011208) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 62128917192721) (lf 7674737355146901635140) (lf 62128917192721) (lf 62128917192721)) (lf 9445872513899808129212) (lf 1134993975837704208))) (node (node (node (lf 13221666949) (lf 711654505984540700) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 16846340214) (lf 1499191) (lf 1499191)) (lf 6510321749) (lf 3473761)) (node (node (lf 9346855575561) (lf 7822320294045380313118) (lf 9346855575561) (lf 9346855575561)) (node (lf 516151) (lf 8707800026287440527368) (lf 516151) (lf 516151)) (lf 15906709733) (lf 107212853067804)) (node (node (lf 118209782145159) (lf 1008906378532012078) (lf 118209782145159) (lf 118209782145159)) (node (lf 128106595147973) (lf 108864805060676) (lf 128106595147973) (lf 128106595147973)) (lf 16577880243) (lf 112163273179212)) (node (node (lf 10847144912192639614982) (lf 123158993305676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327135043605) (lf 8781713137456840015942) (lf 64327135043605) (lf 64327135043605)) (lf 3178761) (lf 1135006070465789968))) (node (node (node (lf 13355835527) (lf 1008892084880785436) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651826838) (lf 1130534360702631992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832803997) (lf 3416479)) (node (node (lf 46731190542357) (lf 9298113863140357341214) (lf 46731190542357) (lf 46731190542357)) (node (lf 581699) (lf 82472901722126) (lf 581699) (lf 581699)) (lf 16040927463) (lf 89620801224734)) (node (node (lf 3825410057) (lf 1008923970718318638) (lf 3825410057) (lf 3825410057)) (node (lf 15772246155) (lf 134154378182736) (lf 15772246155) (lf 15772246155)) (lf 974935) (lf 1008922877850550356)) (node (node (lf 1908873) (lf 15033303136) (lf 1908873) (lf 1908873)) (lf 7986667591) (lf 3522845) (lf 1008922871206674448)))) (node (node (node (node (lf 1204357) (lf 10200907800) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 1130538755527983112) (lf 1466419) (lf 1466419)) (lf 712729) (lf 3457327)) (node (node (lf 1006739467) (lf 10469900316) (lf 1006739467) (lf 1006739467)) (node (lf 1564861) (lf 8707502788712033533960) (lf 1564861) (lf 1564861)) (lf 123709958095056) (lf 112155286855696)) (node (node (lf 117110136283269) (lf 1008906378532012076) (lf 117110136283269) (lf 117110136283269)) (node (lf 8412670172895966150788) (lf 17181081620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 59930564993069) (lf 1597486)) (node (node (lf 990895282651873428) (lf 109963377180726) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8117504253868195217548) (lf 8707800052675719594040) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2072827) (lf 900805692213133328))) (node (node (node (lf 1409392645) (lf 116558433779736) (lf 1409392645) (lf 1409392645)) (node (lf 99517816152213) (lf 16845930564) (lf 99517816152213) (lf 99517816152213)) (lf 1810587) (lf 3490125)) (node (node (lf 918820095354028164) (lf 1134993975837818910) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4094009373) (lf 8707610875103090622472) (lf 4094009373) (lf 4094009373)) (lf 1990891) (lf 918817891968114712)) (node (node (lf 87421443301511) (lf 917548) (lf 87421443301511) (lf 87421443301511)) (node (lf 7047028807) (lf 127554489745446) (lf 7047028807) (lf 7047028807)) (lf 1958118) (lf 13423370312)) (node (node (lf 417827) (lf 123158724870216) (lf 417827) (lf 417827)) (node (lf 15034097864) (lf 9076689904751377694788) (lf 15034097864) (lf 15034097864)) (lf 210014640521278) (lf 112155286667280))) (node (node (node (lf 1543577607) (lf 7822131141761518780444) (lf 1543577607) (lf 1543577607)) (node (lf 65424633258023) (lf 1130504672546062372) (lf 65424633258023) (lf 65424633258023)) (lf 6241820749) (lf 3285391)) (node (node (lf 1224988445433233416) (lf 9298059819944828796958) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1564855) (lf 8781713103371979554824) (lf 1564855) (lf 1564855)) (lf 16443613413) (lf 918841536836894748)) (node (node (lf 7896026202252887867526) (lf 13690830894) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 128107132035269) (lf 134153572876356) (lf 128107132035269) (lf 128107132035269)) (lf 8389566517) (lf 14362001475)) (node (node (lf 1368229) (lf 9298113888429124780108) (lf 1368229) (lf 1368229)) (node (lf 134704470319253) (lf 9076843033735778336848) (lf 134704470319253) (lf 134704470319253)) (lf 3408145) (lf 954873077803057168))) (node (node (node (lf 1122313) (lf 7822230220953321111580) (lf 1122313) (lf 1122313)) (node (lf 3825639449) (lf 1130512371275055172) (lf 3825639449) (lf 3825639449)) (lf 1826911) (lf 3359103)) (node (node (lf 83418980840614172431630340) (lf 9298167906335885885470) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1630403) (lf 129751902421006) (lf 1630403) (lf 1630403)) (lf 16577847527) (lf 918821190502998046)) (node (node (lf 101165338640532) (lf 7527172400960118521908) (lf 101165338640532) (lf 101165338640532)) (node (lf 44535388872717) (lf 134155988795496) (lf 44535388872717) (lf 44535388872717)) (lf 135805995245751) (lf 1135024762163740739)) (node (node (lf 15771984011) (lf 1008922872280514644) (lf 15771984011) (lf 15771984011)) (lf 135804116164807) (lf 3490079) (lf 1135030259721961488)))) (node (node (node (node (lf 1204359) (lf 963853888912736280) (lf 1204359) (lf 1204359)) (node (lf 16308936883) (lf 1130533258238197772) (lf 16308936883) (lf 16308936883)) (lf 696345) (lf 3424567)) (node (node (lf 11476787339) (lf 963856089681149980) (lf 11476787339) (lf 11476787339)) (node (lf 1564851) (lf 82472499068936) (lf 1564851) (lf 1564851)) (lf 140752589652176) (lf 116553870237712)) (node (node (lf 7822230218758660702340) (lf 963880277192015916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 127008023060679) (lf 101165136543766) (lf 127008023060679) (lf 127008023060679)) (lf 68726792233005) (lf 12080144436)) (node (node (lf 10551816850382935736334) (lf 12214730806) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 62127843418185) (lf 9076843020541638803512) (lf 62127843418185) (lf 62127843418185)) (lf 1711436585663037532) (lf 1134992876326060048))) (node (node (node (lf 4630814725) (lf 138548666662936) (lf 4630814725) (lf 4630814725)) (node (lf 103915996881045) (lf 15838961772) (lf 103915996881045) (lf 103915996881045)) (lf 1826971) (lf 3391835)) (node (node (lf 1171471) (lf 1008893184392413214) (lf 1171471) (lf 1171471)) (node (lf 1548445) (lf 8707745983091911983112) (lf 1548445) (lf 1548445)) (lf 1990819) (lf 963853888912908312)) (node (node (lf 118207768879239) (lf 117655261069356) (lf 118207768879239) (lf 118207768879239)) (node (lf 44535120437257) (lf 108863999754296) (lf 44535120437257) (lf 44535120437257)) (lf 1657386792662171728) (lf 1135017065582231619)) (node (node (lf 1466531) (lf 954873079682203720) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 8707908145663846449220) (lf 14295916691) (lf 14295916691)) (lf 3187075) (lf 7516553232))) (node (node (node (lf 2617368583) (lf 85764994334748) (lf 2617368583) (lf 2617368583)) (node (lf 135802102669463) (lf 1130534359360454692) (lf 135802102669463) (lf 135802102669463)) (lf 6241755165) (lf 3482023)) (node (node (lf 10134659219) (lf 9298077834343338311710) (lf 10134659219) (lf 10134659219)) (node (lf 17248542905) (lf 107761535320076) (lf 17248542905) (lf 17248542905)) (lf 16443547813) (lf 963856087936163868)) (node (node (lf 13745439023113) (lf 14362001454) (lf 13745439023113) (lf 13745439023113)) (node (lf 1044949476249747652) (lf 127556637229126) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139104664330421) (lf 1335408)) (node (node (lf 15637880999) (lf 1008918474234003532) (lf 15637880999) (lf 15637880999)) (node (lf 134704470204565) (lf 9076897090125446414440) (lf 134704470204565) (lf 134704470204565)) (lf 3211543) (lf 1008918473160097808))) (node (node (node (lf 9740205138888510980100) (lf 7527172387765978988572) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416639129) (lf 1044943975603830854) (lf 12416639129) (lf 12416639129)) (lf 778327) (lf 3473791)) (node (node (lf 99516339626131) (lf 376876) (lf 99516339626131) (lf 99516339626131)) (node (lf 97926681079912863791333380) (lf 8560117990604973473806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15503777959) (lf 1008895937332641822)) (node (node (lf 253979) (lf 900818889037381684) (lf 253979) (lf 253979)) (node (lf 100344237589254090412032012) (lf 135255768875116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 135805928128694) (lf 702645106632753168)) (node (node (lf 11068316684945203691532) (lf 1135030259722092640) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 135804653068439) (lf 3309861) (lf 7526974227183351070744)))) (node (node (node (node (lf 1335435) (lf 819738702581776408) (lf 1335435) (lf 1335435)) (node (lf 1482805) (lf 16845537300) (lf 1482805) (lf 1482805)) (lf 778333) (lf 3547567)) (node (node (lf 1155085) (lf 810734797835304990) (lf 1155085) (lf 1155085)) (node (lf 1466523) (lf 107761266884616) (lf 1466523) (lf 1466523)) (lf 1925349) (lf 10939662352)) (node (node (lf 30238650343447) (lf 13690830892) (lf 30238650343447) (lf 30238650343447)) (node (lf 1035937878814244998) (lf 17181098006) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 138554371817700) (lf 900819991971561526)) (node (node (lf 122606218043535) (lf 963870383332311094) (lf 122606218043535) (lf 122606218043535)) (node (lf 62127843418129) (lf 1153052358839484472) (lf 62127843418129) (lf 62127843418129)) (lf 14020088509751603462204) (lf 918821190502694928))) (node (node (node (lf 10000375941) (lf 963853890657894424) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759972) (lf 16375832692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2056395) (lf 3539291)) (node (node (lf 86871016292486) (lf 7896026205547059920926) (lf 86871016292486) (lf 86871016292486)) (node (lf 16980091037) (lf 8560181037701221892104) (lf 16980091037) (lf 16980091037)) (lf 7315693605) (lf 711654507528044572)) (node (node (lf 118209782145171) (lf 12080021550) (lf 118209782145171) (lf 118209782145171)) (node (lf 7047094345) (lf 130854232637496) (lf 7047094345) (lf 7047094345)) (lf 16577896691) (lf 954875276826345539)) (node (node (lf 12148056197) (lf 9298122893429356281928) (lf 12148056197) (lf 12148056197)) (node (lf 1744981) (lf 1153035867104346182) (lf 1744981) (lf 1744981)) (lf 3260675) (lf 900818886352863248))) (node (node (node (lf 10134560903) (lf 1008892084880769052) (lf 10134560903) (lf 10134560903)) (node (lf 7010591510958326464662) (lf 1130537658029604902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16980386013) (lf 3187075)) (node (node (lf 14161207443) (lf 10604118046) (lf 14161207443) (lf 14161207443)) (node (lf 2105533) (lf 17181016076) (lf 2105533) (lf 2105533)) (lf 7449927719) (lf 107212853608476)) (node (node (lf 3825410071) (lf 963886874261880878) (lf 3825410071) (lf 3825410071)) (node (lf 1044949476249731208) (lf 17181491270) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1135041812513849524) (lf 16912449603)) (node (node (lf 1908901) (lf 138552693194836) (lf 1908901) (lf 1908901)) (node (lf 1098995421161226388) (lf 1153052362329145452) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3391773) (lf 14362001424))) (node (node (node (lf 10268778631) (lf 112160655638556) (lf 10268778631) (lf 10268778631)) (node (lf 12416622745) (lf 1130537662458789992) (lf 12416622745) (lf 12416622745)) (lf 15101321375) (lf 85766403489808)) (node (node (lf 99516339658901) (lf 7516569644) (lf 99516339658901) (lf 99516339658901)) (node (lf 125908377215173) (lf 9003083042754686468110) (lf 125908377215173) (lf 125908377215173)) (lf 15638241481) (lf 3087368227)) (node (node (lf 1269899) (lf 117659824472116) (lf 1269899) (lf 1269899)) (node (lf 112713566560397) (lf 135256305746036) (lf 112713566560397) (lf 112713566560397)) (lf 7986913337) (lf 900803493189845008)) (node (node (lf 90673421238057828838834188) (lf 1130504670667014152) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1108007568553951382) (lf 3260711) (lf 7526983234382605828120))))))
set_option maxRecDepth 524288 in
private def p18306 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x73615e82a480d301a40d9825d039918ce21286330cba18e2659c4f50ae5141628284428b43168428e4cb18c4201e2657c0d502b6049a1f7c3f507dd32b6177806b07f20c8218fc2ef00c20c7a655c2cf04c518663388619051931ee2758c7a9953131c03d43e38a7e15d21efc3df08520f8a03ec05b00f90c36176830c8467139402d82e704da103c32084c1062908ae119822b054901f627084c1035601f2313c0d5024d1306260862687130e241bf844298f7132c65443ef87de110a281c1ab00a201f62718c7a80f7140c290400180f6000403e4ca9868e140232fc5d30bd5188632f8620994f00b420143d587aa168c2ad4ca58356138c12981c6994714fc2b94641835613940e344e185ce13841f3831489831904300440385ca13041e082f88803100421884028bd301b42f4465b87660ffa2fcc2ed0bf1172e03c82678c82172a132c265052e099a2fec5fd0b9b196c2e64ca1801e002c0a44c9f8016052a64ec4dd00b2071a18dc2ef0635193e2ff85db8c9e176a122c067063d090e12282910485326e22d8c9988fa123a64bc10108ce0f72583c3a90abd05460b38163160d05360a880170299158e06b81108abf116c24745258ac612842af45238a4a127c2914c9588aa029458a851703fa324e33486078cae181a648c3cd0885323e04880ac991b14fc2ae4c838a7e13542ae4afd896e009257bcafd15ed2be606b814a95ef2bdc2c38af895fb16342c58afc979b0e9c1cf89c6972308c40884605990618125c6cb91179a162c5c641bb835200c40fa81ba972316342c38b909917035c08b4c89821a0902643c0910181321604880bc8af3024405845778aee12a42bc4c838cce19ca60cc17b1832110a0e6c4f50399125e176845b08ba0c3a24ac497084e125233dc67b0c3b0a3430f861c84ab095433a86178cba185a640c5750ae609741fe425784ae0ff20c8c179032131fe23f848e98fb05fc0bc80ae98f7092c0e34c79803212e2189c4e505ce0c4a5d0c5870b1a2e82278c4f10a5131de173805b062931d610982a498e714bc2e347c798e61f1c2a687c498e7153c2a887ea8cc301dc2fac5f50cbf19842e446258c4a197c2e34c71802e007405f42f785ca0bda637c65f0c4931b60d481ba98d70ab42cc4c6989ce1402633c5910a82110a622c5570b4902d606b8112816702cc00680b498070b4c6014b2f88c60bec1c74b2b82ee0b1408f819a8b57159c2d54b158562145c2ce41a582f606922d3c175078a061a234c4690b4d046e2c785a50b4e14fc26784b8822b0454007811a8b77011c18445b9801216ec2dc4aed812a0df4058432380d60c8a573c4870b6228865f4864286470bbc1fc84f30645031626583068097013c02880530096031458c8b2b03aa2d5c51084f516ba160c0e88b36944307545ab81b303a2073459b825d0b062d72062c04f00a2013402582ef15da28845738b1509ee03141918c4509020b4c0d24aed819a01445768b2d03aa07445b0858d16712bb6028804d00962cbc0e88c6703aa2bb42c68ae898cf311427b82ef018a051419143d187960f442214c6584360a92631c46307212f3e109826097272f3c5c6858117252f3e2c68585179d2cbe0258c57165e0bbc632832309e6318a632c04b18ae2cbc1fc8c638b022cc2630c3b30885317e1a38c5498bb0e0c1d54c5b89b2012418546238c82188a62cc6610be9315e1a58c5589d6192a04ec17f01390c76177831c8c970bbc18f45e985de31522e2c5f1090e1714325410b821617a262ac4f7063d314e06e814898a3035c0a44c4f8752123a085c6710c8503e608580f9004903d607a810500493136257855c831f119c0c74c4b88c60f6a624c2ef064530e661c8486988f0bbc27b8322986f05e461b4c45836613dc0e6461582f218522eac64f0ba9310e29f855a9883163c2d34c3f8cc2188261ec5d30c8930ee3338604987319943224c3382f230ca61bc46b0c2b0adc0c845e18c2a19742f04c3388da30ca61ac17b02fe02fa618c3a917eb12241ca82d9136216cc3e6894b0a4e0b2c4d98c31122607b42898bf498670afc0c84c31816e02e40d388c4985f153c156859a985b195429b4c2b89d21402614c56916f5309e24e85749677161c2c58b3a96df2dbc59d858516e12dbe2c6858116852d065a0858d16dd309625484af0a5119be2f2866a89df13bc2ba46558cde19c432845c18b821952608c2af1821308e5f48662984319cc33285df8556177a60fc0ab032130760da81b70549306e1b284428bbf11642a7859a81a317042e880d08ba7199c2ef45c38b86174a60cc0df0349184e3338612982f0bc41798442982b08441144bef97de14ea609c51303f9304622c85130b39303e0ba8459030d303615d80ff17cd302e1088254981309e40b84c0788b2166a602c10702e5300e0bd81310349193626485008bf3135418645f38be614be32f85f88a5b14b4253852e8187030c00a80c48b6f149c2b485ac893716dc326849a980309e403f8bff826a05c25fec5b1041a2fee33b860f8cae183a5fcc52717ef11ec2d84bf58a6e0834328860b8ce2182a5f9c0d70049069e0bd81a697e30ecc1ee4bef8ca61996333866497db19c42f44beb8cf217be32485ee97d319c433745e58b8617922e7c0d10bbe199c2e7418f82f204040c74be782f2063a5f2c08b02e5) (ReplayFast.packedGroup 6 0x31a201cc039015d17563308c6c89bf081c26f85d49b3b11ec0ce4d9b88b20acc2ce40ef88f634e45f58b2a80130024077431582ba0fa418a4a7194e20ce46cd4a7194da0cbc5384d9b864e29da6c9c4d1007a0d446c947cb82fa05fc176803d00491eb63e5878f014e1eb2626cc4d0a3d08ee022823a9b2f13446cb4d99808e158a6cbc38300f536562688d9295fb05f40bf84b515f9364e1c1830a90b3014c313c16700f1000600081ba82af1eb442c80a3122100062fb82670001013e02781570c4d187e23282bd0c3d364605381889b1f134426783d8828730cc01f8d6a827b04f40a180249b1b11cc0ba844d0b7d362e1d983da847708ec6bb4d8985da0bc41c6414585a612040a281a49b0f12a424e85609b0b0d7c1ac84eb1891360e2268d7a9b030b4c09881a08347120409981a29aff120409981a49afb0b4c0a081a0850711346bd8c3d090d080626a8b3b061a02ac0c941fb84020a0c0fd4d7b855e02840c44d79857e16926a6c46d1a9935ae2368d6a9aef135c0e04d6d88da35b26b0c2bb1ac1350623c8d409aeb15941304d73826e05c26b8c6651a1935be2308c0c9adb03fc6b5c2bf17cd11a615f8c33070e11a26b4c54f0aa226e26aec45f1ab9359e0f686569acb0ae42d98ce49a0b34142ce4c41857231026b1c2b504fa0b8a5fbc2cd17ed2fe61648bf89ac303fc0c64d5f873630b2695c0e31a55336e2678cdb0a4135762d98c409ab711542ce4d59813e11140c84d57841a35562f786109aa7308c6874d5188b633e2635c54f18d5353e26b84d30b5107f60f681fc9a9b0afc6204b1588aa2c526a5c2bf031d351e61d86131a8d352623e84929a8f07f414582289a8b133c03d4d3388ee34ca315c66d1a1910866168537084218ac3294d4388e633f26a0c2cd1a6534fe22e848e9a7b149c2d84d3b89a20c3269cc47b19f934de31783749a6b13541854d338ace16ba698c28100fe05c2697c0ff048134b61d983fc9a57152c1204d298ace15a44c84d27820e0902692c527185933be2508cee9a470eac24a4d218a9a153c4b94d1f88a230ba68ec06b18a130b661685b08c5718ac1bc4d1b88fe300a68cc2cd0b5e2fac0ce4d1789e60c6a68ac0e5030d344e3398665185d344628483689a1f11442a6859a9a1b15346034d0b821a2f9a44ec51711393426611859a9a0f27ac28b892e9a0b308c67e4d038c3619e2680c461188933fe2b685ae99fb0b1c2b485ae99f710c41ec4cf988fa124267accf506ed33de22d849099eb18b42f14cf389e60c7a317c62f0cd533c61b4844299df12bc28e4ced8aca098a675c4610c2933a6230819099cf01ac18e4ce5859e09dc17146258ba217b218ac0510662139403c8625062932c60b48af88cbb10a41e7865c831700fc08c81790316110a5f9c06317e518c627281c4839b15842ad821303990f2631a86310791012e06c821c800301e40258000880700b40b38cb10805336e257856089b3136466d4ce38bea06a2670c481034d150e2a1821c99bf010c184404989b201241874cdd895e127c2b04cdb80920c3231ec4cb069e18f259dc047167518f6021863c8c6f18b431b4ccb8996332a62fc06d18bd33561138cd499b301ac62a4cd7898a0bda666c4eb1999335626181a88b7713142dd4cd38426098a668c4df0389333e26f80510196081c03b8c73038933361a5824499970d1c1854035806a08940d44cc9884e0ffa663c10717e13316218848e9987316413581a8998303fc15d846b17cd32fe2838cb8997b084c11e43d787ae0c3a65dc4a70a3932e604981b4996f11ac6224cb58c6a177264ac45b07b5038607d80e08b7b16f405d4c8189960c2a622c2b717cd307e16881a0982713a465145bd8b9a16f25c8c3db08720e3a5a0c5f1084916e604785b896770f5c2fc4a5380c20c72338ca5314aa110a2ddc36f05ed130626085ba898f131c280466785a617f623f81a68bab02ec2fe81c480131754004432189ee0c822d3c44d0b4d197660b865c8cb313d46404233883a08ca32bc2b1192919261588c128c7f2cec5a0463d85da32d231dc0d91721187e2c78c448b5711dc2d5418782ea061a0cbc177032d06760bb819c837b11ac60f41a9835206f20c4c1750311060e0ba8182830b05d40c2419b82ee066a0ccc17703310c561738314838b06ac0e245f18c3e17c22f3c61f0bcd186e324861a8c5f1924317462d8cae18b22e8c6570ba116fe33385be851b199c146462b8cce18aa31ac6710c6914f632c853c884b18fc21246378c76109231ac6350849186e31e84248b7f18dc212428d8c360a32004c5bf001116f62de80088c8312bc28f45bb80b61902122c2ef048906ee25f81ba8627016c18944698b1e11a20f8c2ed0b75031617680c481c305f407041b5836a07c21b4c2f106d106360bc818c832705e40c941c183620702184c2ed06110c3e176830e8a17164c28545a58b1e1692190c2ef064108760db821c877b0bcc1de41a382f6068a0d0c17b034116a62c785a8980f0acc603430b85da0c2a183c2ed060d32b62798cac98b70bb462d4cb5870a0c2a14cc29d05320982657c3b307f532760948024992308c4152464f80b206ac657864f1939319e0888c47803a02b2573c47315cd1976633844301be0ef231cc06d188d0f4e06d844285f30f4c648425d85ca0be20e3c1ab038d)) (q (ReplayFast.packedGroup 6 0x2840f68daf0bba178c30381f7037208fc42fc20f05961862428ce3d030507ee0718de6821307ec2ab81091c5d18ae1b680368c230b2c293820c834f0b440d3438d88c60e32306c2131345168e073862a8a6f032429b41fb911a24b42a5885f13d1042615a81090aae21441688dab05c6168c433887503da23f416581fb1c4a22541068bfb0b5507ee05082af03da2264293820d0c1a184430785d3187617bc33b81fb133122664f98df11132381a47ec0b71b0215dc29689e7132a149c614487592c210144b348679266101449a48518212065c43381ed0aae0b2c47e8213059e21d44288df511da17742938be90c16082c2d681c31ae923f6165887510a237d44768e2d118121d643a8e370bba38046f84867832e155c43389609157084c655486790ce16c42ee8bed116e0b3471a41979156065c47e4109856a04241688e049133179433c48759c0222620cbce011271042615a854b1bc20b2c6e1819704260b3c08481ed121e217c43a88ee921f0b2c42888759bd632740e18d5490bf37646d741099276217c0848cec832f37842a582cb1baa370c4878e3f032e378c4284197856207b40cb8c9d0cc617bc33c88749c7f383c4774e3d9bae07da124c5eb0bda0a343078248921f33b42f78679121d37862a58de08b3f179c2cf4de192da219c6ec8de09bc737646f14d559aaa082244dc93b0142226a71dc43b085a0f6a6eac9a31baa230471cc5dd059638de5f68c9c9c6b370c6ce4e339082105c4f74421873e0b2c29384209c63114c07381869c1b06e47064e2f9066105c4ed4beb97d62062716c5dd17d216de16185b69c5712ac25885289c530b441714e279b2a27e26f5c47b059a084c1308e190aca04746f54e259132149c4334e2381460612710c2b30845387e2b38d18981f0acc6074e1d928e22dc07788189bd30b3423d8de917ed386e599824b168926762b3899c9c33084c12f4e17873e0de267ec2b308b233f2701c09f1c052a560ad8a948b3f19b42cf4e15834a018c0d34e138cc62fa466b4e1180be0522707c5691a312a3605c8a8c9c1b038c11e4e0b89d215d2315c2b3181e179c3154c8780ba321a4d0c9a1128d2fae4208beb100938261de84429343268470088c09c0f0b2c6994e058b6a0b8a117c22f0549380e2f286309c030b245f54dff80be053a5f5c527193a2fac5fb4db588ce36d26fec47b165537ee22a83710b3937e60a78da1842a035c11e4d578a4e355a676c8ab193a23f20fdc2131b4207ec64e85271bea16b409882d319d937de2b28cfe9beb22ac2d888e29333062420f84530b5e15a44cc4df3820e090a4e8c39f13a1065e05c81969be324e42d889ee83f70af447e80a10b62060c4b080e30aae16a4121850d03f537be2ab8db69bdb040c11e4dc589f614ea487cdc5121d37ae67f8de997d6066a6f3c1b9048533f62ce866f0c6121d62a5859b180e107c67e8874832f05dc5f6860b032e18626e2cd391155327623d8dc4849f093c105412f825e32726f2c8ed0c9222aa0fcc51303da07e20b5c0e300de05aa068c0d10bd9378e4558daf10a1378647e8daf10cd37566ea890e992f0ecc64b4ddf859206726eec459056637640c34ddb837208f26ecc66f180d375e30385e29bab36bc43a4dd3990a002c2bc4dd185f6362a084cd2b0bd503de07b8109004936ee2318dba99130aec6444dcf86ca370260cc1c3179d14c65be8b730a622de214ec29d052608fa3b9c1a51832053a3b8c7710ee612e2491c513124536c610a8024849b118c17d8db107b1065e104824d032d373615884591b5e19bc2ce4dcb8bd6153422886650b3d0d8e1b18365036937265f38191007e02c26e3c2170549371605c819c9b87256405c88dc9b8306940d38063018136fe021830e9b7b00740a74b6b88d62dac1c381909b770bec1c64db9812e06d26dbc2fb07bd36d6086819281f3119c07c4db385a60a92685c2bb1a152fbe288839f17de356a6d8c4390719356e2888d5a9b5f11646bd4da7982211643378d7a9a4b144c5bc41fb837207ea42cc2cb1a49197601f81c089bf10e432e405780ae137a313c0510c4d00c61988858800300c4000420189aa080269ec2cb1a79198626586609a3311ec68c4d2f857634ba68ac2ab1a2916ee01885ba9b470abc6c84cff88f6369a66bc2c719fd18c61598da2806f00dc66b405b80b618c2653c33b194d32c602f8cb09a17119c6854dad85a217f25d0c581174106f60bc81bc9b3f0adc0c744d389a6367a2a1c2310a850f5e26a83d69abb0ae46ae4d7988da35e2190c06d06410ffe1668bed17d20ffa6d5c2d11afd0ffe23d8da70336159408e83fe9b23115c6c84da988fe124207ccbe70322024407c4da7859a16ba695c2b308b2174c33281871a56301a6d0c2bd020e155c1204cff88ee33fa100c30708d608022d8c4531af5108e22b8da0849f2fa42d885ad0846093c30c4009811e00bc0044da588f204840cd4da388b206226d0c0a30311092612482089b3f01040e0454381b2150a1ebc04707ad097601b84c504b9365650980c7143131e6005864a98db018c0a94a31945a0c9c5184c69806e131463645cb803631e20b0c34f1b2900d601a81610b9617da01ac4c500691df6634877d01ce1e32634c0ed01d21dda61ccc390b391f0609c816e8f571eac05387c08be717cc6364661868e) (ReplayFast.packedGroup 6 0xc9c19d8a049c0b16447054df5893a15ca6f8c58d0b0229aa6f7c4d9075201226c7c2b91b1d37b626a8bf09bd7044c6b181188fe337ac3f885170fb137ae28a85130fb52b9e2938ae698730ac42898c388b4f174c33285a7180d379e23f82d103490fd61fa8d1680bb01740464c7789ca31da1c9c4630725379622d83d8944311d42438a2119fd378e21c842b07b122ae23e8d2c802f005c4554de1856a36c41714d8f8b6616925f8c45b17e114166c7851d0b2614126efcc0f1bb3197c0cd41238422048a693c21304e6349a6ebc4eb0635375622687908cf707b433d8d3c9b9f0aac0c34dcb88ae388a6e3c1071bdd00c601580309b87116c6d44d478552351a61cc44b18711b9611f8b3b04791b5636a854d0dc936fe26a830e9b7b19bc58a4db58172377a66bc3d70539142e00a800b0159042e085848687170e2c66b41ef83de142a6d9c43908560f726d8c297051e08fa6d7c01d001e02c256cc37315b1036e06d81129b3b11b42d44d91812e0a92070c3b701c1065e0bd819681ef03dc5f344cd8992133411f4d7589960c3210bc44d0892111c4404215842a0a8410b8e089aaf0f6c1ee85590615355613f810717c93516051884681c308540704d2f8896113422488869a27112c2268447112533b61eb823e89a313441834cd789a236fa41cc41b1071042e085819a997f0294050884a907310242088838826704cc1fe4cab80c6019470c4c9d983a36c41524c89895212742ad4c858822234a638c0151b7931b600b800b0231319e25a84a30ac118160fe86051a7926760538515133914d629a867698c335e46a28d4c88a715442294c4d9a7a308c6ad49f798461672114c54b0451172e26b855c806b00b401a421d8516087425c454798e231b2277cc7109dd037612d80dc84830034120421d8b96008405e40dd81ba151c10e49d99c26304249dc2cb193916662898598927310cc6e7428d83da0aa414645998a9e1662114c0e30451214616688511a651836167827505c508262f585ed051a183c107860d0411248e296825516f9201640289d9127614544fb4805900a14444914805900a24e261dc463072630ec1c848ef89aa1582229c2ab11de114a145c01f003202f2106c28b041e08341044c4b803a005c0604c3b85f60eba614c49f0ab917862f08d14928f0acc4a34c19807e04422a4c549077608725fdc21b04c12fae1a6808c973f35fc2bb4b2b895a12cc2944af9803a003c05749e9855a356a4ebc4530cde347a477c0ed11dd09564ac852713cd048e091825491db116447649a3864a0eba29dc5830a75268627584b8933b07f46eb8d908adb00fc6334255858e15b412a8cd69333133c626496d8bbe308c69948ed91da177a229c2ab08a603b40c3496b807604424a3ce210cde356a49ac49d0ab9243e22c8d131a7123f6264855c91df178411448ed8cd6179468a459f88b20acc2cf863091830d341fe48b78ad22672455c00b0225226e00a800b016122660108013015906fe0df8dec912b11ec166819a90eb0b346ce4867860a043c62543e188c60e4c21c83e090bf148c5bc4819816a3862402c51713ad1be61d9862585f6312a29ac5c10a69182e15885130c92324c2cc45378766118c17d83d88a0f129c28f42c3828204ec0124251858e11ec67f82510335093e2c88dc68493118c630424180160302084c27b0211047e29f8c270ab50426084811f08da30346858e2e841b070c12f41cd8a26149c542411f8b6a047a0dcc6631a1d065e1098db2823f047c0848d790aaa3534267846d181a187c2c782bb1c5205e44ac81970dee23b440286f90a4e08341208213039a32fc28381b5032612e400a81b88483230413682c2841b0b3c460826d1689065e4ac811f021211b4606861f032d06e60e58e1904c215c457c41979c0238ca08fc109057638a40cb811f12da23bc4fb818d83da0b2c05c8248823f042415d8e29032e0634158824103da047c47685130a4e06e412786030cc63794106859c849f0b2c5f4860b049e16b410589a10aca30620dcc52703da0ac414b82cf047e23040dc824f0c0607e208fc109057638a40c6862504820b2c5f58197023e0b8a120c109057638a40cb82b1031a189445b881912d611ec28982411c3a084c6f581cf047d090614b82cf1912251c4b08dcb1655083604f84511b6a238a0c6c109057638a40cb818d116e23bc47681ed05960ac428985270482198c334860b0c0e170410685371bc9063642f8109057638a40cb854b10ce063417142499aae32720c6c0b9059607b464e85ed0c1e083408f852713ed047e71482cb059e327405c81ed02ee055415889a1023e09245748b1700c63214628818c90cf25b44b582b108f60b3428985990cc62fb45f48dfd033633fc4a3811d0aca22aa42fc109057638a442f881905962faa42fc109057603fc6b18297047a07740b946259a5e0a5c6b142418a9616620fdc625019d0426084888c83ef00ec089410982ea07ec15e810912b224b415780a103da07dc42f824090a319e42f78da48c1b070c130424f8596182c12741fb83f62232277c06302910b0e2b48b9f09de2e920fdc959056a05d408488671276226c15781ed0482083c0fb860d127607b4161861883ef0abc2ee8603030607ec0fb4241855e08fc12081b901c62142433c959056a05d408482b3125a))) (q (q (ReplayFast.packedGroup 6 0x9c4669401b859a3692009c01300361d5420d86b2804315a451040138046004c15b8281003616d471484ab096212d4251821d0afe2bd2009cd9f056e167c0098021186611b46b680b1070e319c2d4402380460ae401084b1036a167c1ca81e900361d5425584b5022205ec1688dab054a15cc6f2820f05da0f7c36383930dbd0f7e22686c0872738ac1658ae70a4e11345bd85670db10bb634486810d161a8c0ba82af059619ea088c6f30d4e1a5434382c90d15008e00d87550b3e160c44c8281072a12ac2518023002612d42da811105a236ac7148d630ae60a442ae83df072614c40ea8be504c237ac36a82ed0d322dda088c6a70d2a0442379c6a70d2a1a2c57386a28223044434046958d2a1b0623984870c8619145f485d31b061c1c69e87008d4f11346ea86958d8e1b7c70086c08b3f1d6c00d87550d4e38ac2cf8b6483d3163c00d8435085a16d40f445838962128c28f457f8de61c3c05c86948af7308c58a436f93ee2fda1b6c36f06da2b6a1c9c3930af62f6c2bf8b988af715ec2c48ba487272e8c5f1858317b10bc65c18b730af62e02176c2f105da0e4a382cb4915b22d8a36ac5690e4d1b4e157899c8d9f03440ce46a78eb60e9c34a411182221a9a305c27105c514a65f68db486ab07b43054193857e064a195c32b15490bce2b38c2119fd04ce240813285df084c13882cf04bd07a65258a49182d07861ce848680371a54177852903d20d540f082ef03d20ea4179858f003630cc369873d01462b7a179c013004202c200dc01b00260bcc63e86cb986a389a177c2ef05da07a41ac81e70a5114ce23e83fa8a631ce408886ca8a5314cc0f0875b05da0bbc1ab83a9096212ac294873d0d2a163c009853105e605e463e86cf142514c625884a30a4214c2367c0a30da507860f087608d331d8434c87470a2e1c1a34cc5110a261c12299c3df0e5d147623e83fc88e30b4467043df8a3a11c41ef869888e31b3c17682ef07be29c428e8471065e29cc17989a288e30c94367851d05da0bbc5368a6f0a6611c228ec33506720c9c367851d064a0bbc17681e714e229e42998bbc8d9f147417681e70d9e0c9c1978bba8d9f0bbc1768bb106722f1234ec46109211a6617782ed0d322ea419f8ba68d330cbc1968bb28cdf109c5f3453385e60eba28ec2ed05de14741ef833106860cec5d4451d894612ac19282ef0a660c9c28e4533894612ac19282ed05de2ac419785011569147619c8501157d0f861c380b0821711d4162810a86e715345ba41e18222078423086d283c30dcc2ca851d096212ac247852908fa078429983e116f61d6c2cfc5270e1d14ce25884ab0a520bbc5ad84b109460bbc3ad85330a3e2d6228ec2ef16aa123c23e81e116d20f861f3875086e70dcc0f4c1e90e5d0dce1d4873d0b2a04440f48373075212c4251851d07c214443ad43e196f228e417943738962128c00982ed004205e451686cb07c20ea405786cf0a3a284c1b98a3687c305e421b84a3096a157c36a855b147d07a617782ed03d2167c51883e08b3f0bbc519832907be28d21f0c3e105e611c617783df14cd0bce17882f30912122c22143e183d20bbc1938b5e83d307a417782ed065a2d1a088c11105de0bb41ef83e1168e0cbc5a543e182220c9c08883df05de0ce45ab43df864a12ac2518500878f19bc60743c19b7a368a1c7c59f1c41044e22c8d371b3504460888755071e1cbc08983c707be1d021c7c3c1071d0f7e34c89470ed50f1e0888d890ea90446088845907be11c439e838f05da19142e98665078e303c3188c071b36038c04f854b0a1a0f843a64471871e11c432285d30cca18c41b98d9a88e3044422c83df890e11bc23a847105de0bcc379875108360f7a2cfc0a319e90f7e09986b2871f04440f48d350b2a16d20f4c1e91a6a0bb4244848b145e28b460b41e985da2d220f0c4ab096a15ca089c3a9071d0446397859f072a0bb4177835706b206042ca84a30046004c25a808b03d20784089869d02121c742ae811113ae0f7c3b34113872a06042ca84b10946008c00984b500423624089855b04860e3c28e80af1b1e1d044eb8714871f11741c74d8f9b1e382238ec69d02121c72704c2ed1c120dc61b88b4c9c130bb456b4de588e21d422cfc59f08221d322cfc3950b3e1cf41ce86949b1f0dbc1b68cfc8cdf19bc6cd43c78ba6199460783c7180d362617682f308b636241ed854b01c637726c4c2ed05e637921c7c2f105da36241c7850d0787027c67e43c187820f0c6ee4d3585da2d4a2cfc2f105da0bcc23183d9071a0e3c2a5850d013e167a039c0c700e51756029802b0ba9349e2ab8d26973f0ac4289844b0b3903e615b80f8897b346c5cf4033897a00ca58ccd3516320fac5ae4d3587d20f9c58e4a8787b634d41ee4a6794ce2d841978b5494cf0cfc1968b56941f117c6c74a05986212424fec9a114cd264621a843b07f627f45078a0504960f9c4c84a679c1229fa532c58d14c9139e2c28a8085ef139c2748a870b0a299a019c03305ed130627484c09c13162c5314e078a4e26c24d0c58d0b0e29a20edc1db134113062c885730aea0f9412384c0934301dc0ef8a348983130463b40cd8b26164417789a080ef16345154027804e033403b42f786e60bda278c59309e125162b389448e4f159c3934a019c0e28041988a6e9c0f) (ReplayFast.packedGroup 6 0x336458e815d00521a2462a4029805201cc5b8800116ba317c1a38b3b16fe00ac03c8b69009a07941138b4280f300a40398b7100022d7462f8b3100a20d1c59d8b7f00560d0403c85c918b233540f28b4280030004598807303aa2dc2000c02900e62dc419881bb0056132c0238a45148e0c542728b1d0d062da431e834f02c20dec56e830d16ee0be425f81f50002021c2ea8155048e031c579819f09dd06ee014807316e2132c023830b069e2da40dd8683166106ee014807316e2011c6658b5d07ae2dfc01881d7168500c6261802b0062089c671407380e606ec59840738afe01cc19280291686099c593858904762dfa0ddc58d03a22d0a039c029167601ca014c02900eb137c5b840738b0e2dfa014c02900cb079c555402980ca2bcc586806f0052058c0f281df03aa2d0c0b98b27044a01345b484dd068201d45ae83470efd01365988af3009a18f456e80730b92171c62c852f035206ec24c8b77038a365c0f44075809a01d42e38c6f06261a7a032c69500ca2cc434486bc8d2b1a5435ec1df164d1a5658686950d3f075459846958d2a2d74666868316d11a560f38aab0d062da431e8add02c60cc40008b77018200340b0468983ce2aac015806300ce2c7418a8b5c8d07137c5b881e715560d0426f8b7103ca2d0c0f38aab005601440b380790b8e31bc63d859986262d722bfc2e1170514860f1858d1685137e2c684a397060b845a1438d87520e3215ec2bf1b3909a613b8576801f003c005814e824709a409140bf886202fa15dc45b1a910a2e16784a2850f116c2bf4215857a349a106c4c91919066623d8198840f38543b941f9850e083207bc2bb01ed06fe14f8214836f0aa42cc41b3856207e205fc43d09bd02f613f81be80430edc1ed401180221a4200cc47512760e9c2e24011803200443448021017a1c4c1d382b905b230cc25984a50db22dac29040bd8d3e0044344828b017e12cc256852b0df6149c16c8b7c80430b6449140118d3e006425984ad094a12dc00887110dee38043b840118d3e006425984ad00220b04167852b004206cc05e86fb0d7a0e5436341b38d3e00441678021051602fe05c82d915e9008637486c50e261c2422683a70041004634f828b0572163c25984ad036606dc60e80110a561a0c50c8a3b040e1a5436186e9089a28842b280bf05c20982103ca271432081c51d40118b1e0ae460e869f051600441718d9503c627e236ccd4d00211a5634a86fa8dab0aac21140bf8ad2149c3844019803216cc00fc2b90c19006625b84ad0aea2cac00c801f0d3e02fc2c785b3057206cc5248af517062df45998c1d040e0b5470d87088d3f05ec2c7869e8d8f11345734683874e1d5a05ec019003e02f40d986e90df61a0c37b83a715d62cb41038b6481a324ec05c80d08d871b1429386da8d4f152c35346c1803e3702359c55f08b633ea353c0e317e11a8e0508182832711b40c9469f85a20ae460e40ad96522d1411280ac8d331b8428986c28d2b1a7c05c8712815b089c6ee40118022007c056468b87521252344c1790b1e0afc60e4671818e2ab2326c557198d18ae3e683a187460e843f14621874e24ba300c5850afa2e722fdc7f10f5e1edc28887b88beb20d41d387828be720d41cd88288b770e9c46f456b8bba372a092c12504d615ac1628c0a8abb13246214503856e11846748be71bce13c46d641c787ba36641ec401388fe17f400981a4810f00ac02885f3038d02060438081004913c6048803f002513765b48af301962aaa004cc0f001218c225dc47d195d004e0098bf281f3004c07c40f7802603da25cc01319390b0e00982c2825f004c097413d802604f207ac01301e9046e009811a866f004c25c402580260092136c3370c55099e26e80510056099c0e384bb04da01e225dc4bb19861722133c051097600ac2fd860118b2099c0d4826f00f1138632584a706d113062da89228807076c51243fd8b2210d421d86591be101de67983fc80a7014c343807685ef323c61d424b8b2210b42c7843b0aba149426a83da80a728d40f3805280fb01f412589030a222422125c5170a2625ea03ec97d121614544c64053946a1a1c02989ff03b6164414a829b0b1e0a840ea807d141a23f4326823d09d213ac59d82611402264203ec58b13fd014e51a868703aa076c029824b05ee01f452c424b83b62934527829b05420d0419d8331164a294452a8ccd09e2132c2fa80cd143a295c1308a5b040e092c384407d83b629340288a4f087e10d4216843b0806294426584e10ce201f42608a5a89c3076c5268a4f05360a842fa80cd04c2296c125871e80a728d434381d5005616ec17b80530bea140c3108a6b09c22982310c5851455140e5348a5f1512189c63985028beb0a6c1508cad04be3812029ca2b0056014c53d8a5d09c333542fa862680a700ac02980310b92171c62c8c6f19aa138452f84c115110bde51a86870c9a19ec17b45bb8b760cc451945bb946a31ec19d8a2e804f16ec31080268d0f0b84525468192ae149c4f1467b9c0e252a2d4c4e90ae5167e01d805f02d202322c1cd691a4225e22bfc3b307b114c61c588ef0b5112d60078c9e896314fc5fd44ab885a10d42494023859e008a251c271179d0f7e2398d3c87270e9c176c2cb15cd07a65988b7b040e2bca0f0c47303c104461578e308047)) (q (ReplayFast.packedGroup 6 0x102c36b422586e207ce08081f3044a0a1416d824c850b11dc0ba82eb05d211642df840b0ce60a1216dc1f30ace044c08082db1aca0dda16dc40b081e1ab2126c1f30202102c39b422583e605d46f3811d049a116423f8224850b3504376424d85d60ba423b8633062507ce3a7811383e6118423e848f02260dac08083aa844b12943af41f382260dac1cb847d09461294192833703e6089435282db083a11ec1e141f382260c9423e84a506d6128c1728101072e0cdc17582e90cfe1b8c25681f3083a0dd414286a90c5236ac31a847b04990cde35087750dba0b94174838e864b044c080832507321cb2192c11302020c9435042db85ca0bac174817501460b6a123c2530c9d044e089824684cf303c22c8cb4848f11f408082e516a612446a8849507020c1c0f8873f09aa2c3c1e28b8082271d642d9847d04ce091c24d841d0ebe044c368817508b208143398d3d0e19091e13385b30e921b3412381010e56104c20e873f0966126423d82cd047619cc08e8cff0aca0fb2133c47d03620cdc13386ee866f118462280e30b6604040bb847b06fa1cac3a48337083a12da1bec47d08c20df424744b78e7e367c35743c38d7636ac37e411382260f0a259c6ef1b561aba256c50d0a22357437144a588be16cc24844a3888a1244123c5b3048e1b8c22b874884cf06c424d82b704cd0df60bb81790202014c22e847d0b6633ac622837d01c6110c1d9875f066e1d2a24dc45d140a123a24cc6650ba6303c3538c0687db11f432d430581ea009418283da87cf08ec1f58cfe863b014c221431b86360c7424e800b06150f261858286878711ec37843b18816107435b439782021cb21bbc57700010db601e806101190c961cb839f0d19099e20e84130d56063c37a422585ca0ba4112424d85ca0ba437686ef0d7e0e5c11241f385ca0ba41cf85111a6e356a0dcc2fb03e6152c1268de30a1a0f0c597410187620c5408086a506ee0b9417481b9072a0ea435082250d1d06e61d8810108fe157c34b8405082e1a6c6d5867c822736ac3584101864a099c0dc811302021bf423f82c28227099c19281b902021d243ba839f022506e61bb817505660ec423f83c9058606e423b83e706da1cea1f3c76d1b56105c35c43c9876211fc2af82c30e7e0db43b443b182021bc21bbc1010de20dc60d886d086db0b94174839f04490c9608083950752044c37883158b66117c6d4411385ca0ba43af873b0eb21bc428881b102261b42189c2eb05ce159c1f642db8c6e0dda080c10104cf16cc16d423b82ee0bac174826682031d7c23d81010626118411d840f0e9d08ee23e8c9905860e5411d43138da205dc17582e908b218d42df85dd0bd6303c0ad889484db118424741018ebe05dc189845d07520b0c64c846f04da060468080e3062a0c94080833785ca0bac17484510a9a0f22192c6b7080a1ad218ac2c308660ea468582fb1b762664359426d82ee0bac17486d108b218d42df86630ce609b4603431388f608ec39d8759073e1a4a11dc73b02ee0b9417582e908aa18d43148377013e33ac11d42db892a0b941738b5f068a2d4a0dcc2eb05d2114431a81b885871174627426d8afa33fa080c74b02021b42133cb41033509760bb82eb05d210942f885e7033a03240c4423b8476091e22c84550d9908ee0bb82eb05d210942f3873b0d26388436842278a22366a112c5110225088e15a8c748443256c05c88de810f094c043421d839a30f436a420585d20bac2df41f388c6377460380e30cd6380c5c841e98a320652032c5390caa2fda02dc05b00c9075e1c184d083a311cc24341cd889207820e2c3e716b506ee1d3828281db06ec0e287f501da208a0e2c0e501d221ea0ddc86b1036039c4b94011802213c2040c0110101004e00880128363004428140f9802203e2066c011019903de00880f683570044161412f802204ba0cfc0110f9504f6008813c81eb004407a411b8022046a0cac011066d0096008802480b30164652416185962ff203cc461193101d62ba800080e707b4308406586da2b5a02dc70506da0dc2028c3a7187101362b48000806f159c00040359a123502008c757006a00443ae4035802200d415b82b505be0b6c25284b30a3e06c45bc85130d3202b43814035802212cc25684a5006a00dc0268c1d0a56147c02886e9039a1b9a028c4350d81013600884b3094a013428f8a36809b05ec01b85130dcd00de0ca80350d2212cc25684a5096e087438580b91432286c60e4035896e129425982d1095a087459582d90d22004428f80350dd21b9c293851317bd00d638580b90a4e2c02019caf50ce22b7a016c06b189100a602a808f0b79009e33781a4800301d403284a30d7a0754598805100022d4401684c5005200d4586804d0b92171c61f8c5918de31a40d48cd50442088c0138b69006633342cc403396fe13240008b51006e0dac12e8c6f0a5e075459884c503560b945218af300e601ec5bb803303e6143c56e889b18ae2d74272805b18ee126c10283b10c3a14f2039cb3116f607a4668402780022d4401b836b03aa2cc4028802d004e09b456e8b77007e32a42bc8b7b199e2bca026c1d5166200045a88029005a189a014c00106762d42000c02916e20004032402980021484555400180022c9c03981df16e100060398b7100022d741a38c5f1662) (q (ReplayFast.packedGroup 6 0x1e8a10dc49d09d20c3c1ad4201874e0e744e441f383b608ba0f0c41112a9050e09b814283a3106c208882e839301845f5418d86d212bc2538574828704b40124135804a02046b940f7840616cc4f080270fbe222c4f183a708e60802013c203031a03dc14c8277059e080c23686150286303411d85b31ad603c4071809f1b3e009c3ef81350156074209ac07f026a072412f826503d6086c2d441d184c6074423981f306fa03440f0848712d225044a8895f0c8a191c51085150aa2170429d8d4683a3074422388e08533080c2d9846d0c2a027c01387df0716098a07bc20301ee063601382b90fbe18342bb800105d215dc00082050346063417340f7840616cc2368615013e009c2c787df04c60af4054838b059e09d407b8299074e24dc475898b12d20aa40e64299854e098a07bc275059e05e407b8223039206d414c84af094e15ca1c5c5770002068c1738205074e034215ec7df004e080c2d9826308da185404f81f3054d07ee49d80b903f50a9e15380d10836205a153c41b1005098e4f989671c0223a20f9c2a703e627ca11dcd7709a60af2097c83913c1009e101846d05a2050c30a82b90476009c13180a9015604bc698426383621f7c1d6826313c50e06234849486fb111c22489cc86eb151406f83bc86e311342248882840b15a44cf4129842209ac2294027825203c4013418985560622101c9e5040608143ef425189421902104c45d09120ea418e40658a4e0192101c20906ea222c10482031b3e35bc2928d6f1b3e0dc43ef80c304a214b43408afe86eb06c444543718a9e15344c2433799261922192c0ab186d0c4e14081ea85fb308c68f42eb874a3712174c5691219094612888da85cf15a44a242e59c72388216dc4750b8a24ea104c5b504110a9e1d389d084c72f34296868116c9080e10189e4805316446324003800600a2004c0030011080e418826304050976623814a84071f7c4458203054e030c340852d04ba236a153c17b08fe0b446d68de71b82003404b8c710a5a1a0451e82230ac62c24072897e851f144470b405b80b61c12131c23b040633ac04f87df04c623ac45a88a90562144c0fe86050c0e107c334859c850b0d3c1ec426782ba2c7a131c0c30a5a1a0412ecaf104a302e44ab423b8362080a112c4591a290826296868116f9080e10189e0840b278c6d3892a8407106c4184201850624aa0f9c3a7073a274a0f0c1e1074e24da0f0c8fb05da24da075c27101d5074645a839311d507361668177127602e40f68d190aca08220d1c569117d063e2898604824f19940db4113859a05dc5f68be904a21862075c2b5042634ac03340bb912a21d4001854f00aa23b42ef8ddd0cd6035407585e5024e18c42dc85d680cf17ac3398cff112a159408e8022800f0bf46c2400589aa0c1a001c067022611340ba8007000a000c17582e908e636340d186730bd6191424381d102aa07840c781cd17ee0a3c1668875112a33fc08e856503e6350c3928127059e09dc10a82630bb21c6c10785cd0556187412e8203017507ce17582e90226019c6c68673089a07840c7846503a2068c2f3864d0e2e373c6a180e30e4209dc3e041cd83c2063c23281d100ce044c22682eb05d2068c2f38d8d0c8a07cc6d5864d0dd610646e786ed01c6374437781cd0d0907ce19b8112831f07840e8811308e6019c22682eb05d236343228487072a05d430d866b0346179c0f982011b560dd4159818f0c62301c2ce8dfb01c6027c2a5850d1b66318c204874284030784089847300ce113417582e91b1a191424381750c3619ac0d185e70dfa1064159818f0c62301c6fd86ed01c6152c6db86ee83e7044c2398067089a0bac1748d8d02ea186c335867319fe1d7c2be8c0683c3044c208874a83a31ac420d81128347019c089844d02ea0bac17484730849063e033817505d60ba4133410181ca09bc60a40678202019c3a9413385a21204112847080cf1b441928313064a0a9c0c783250ebe019c22381f3090a04cc17282e71ad630cc07880ab06322d1c1c28b54826710643984067831e0c94142875f0266080417282e71ad630cc0a180f103a2068c048802500ce2d1a0e8c47306e205dc102864503a20e8c3964133831e0c94142875f057e11b417282e7186635b40f0823b06e204cc1dc8531168d08ee2398177059a08ec102811d0ce637dc20041e19ad603c40a18c3308e60c6401280ab0122068c1b88177040a19140f0873a850b0c94208869684030afc16d8201050a064a055c0a901560092192c18f064a106c6cf86ba864b352c192437588121dba189c41b06250dc620886f4854f1024153418f831e0cde204874e851f0bac17481771a060a3a153c4110ec50a3e16683e6831f0c94239844b05d60ba419b818f192e0a3c153854b1afe166c331863502ee1bc219bc411064a11cc22582eb05d236ac37a8177059a08ec31a85bf023a198c3398c2f0b5e34e438c856500461c8a192c41b0d6105860f681608627104435a42db808e2cec69d82bc850b0e2c15e424d890211c41688c331ad6089600881a483e704040f98765089e1d120f9c44708921cfa089c753020307cc0898101044a104c3994225880a07ce089810103e6089439987631b3e0ec2112c1f3044a0404126840b0e6109360808d9f08161bb442886ac83e707cc08981010d92) (ReplayFast.packedGroup 6 0x27c6b0888283c335b41b881e083a3080c0e88411083227b46e389bc83a3074422681e180321f7a0e8c0271115064602a819083670abc0f682c902ee304433186690cd6186430385e5041e06cc70681868323080c07b861f1071042e58a82b10a2e07fa02ac0090216015422482c508261f8a085c055001202f40858191108e214c16585bc832306443cc86d30f4906462248191072622b20c8c6d311bd042e02a836b067a02f46b68d611ba60dac291848307360eb45b18aeb071a08842fd405583a20784004820100aa042c69783d9042d042e3ea84751b6a0b6c00c85eb0732174c2904055817a00240f081d10402120c1418055078a16d40618237075e2bec05c838e80ab344c0c8822f059211d402a810b033a17ac10a85d30fca360c49e4055803201543f2428383c20744004820107b20e84208822f93ba00643ee4191832214f416d4201981a33046b684450a46120c10083ad05b614620e8c1d103c107be2e2888e83a3002405e81d10906030c2da84f103de2bd20e8c33d0906030c29681d1057e08dc1d78b6515d607be05c819283c3002405e83bf03c21e7c46a839307ce113442541e188e633040f083d9078a07bc14183de83c307841178393082223921f3cd9f19090a0e4528283046e30e43d243df91e20e4c3d343bf817a1212141c4730b760a0c426433783da0cdc5cf439d8a4e237a0ffc6630cd21864303820f1bb607fa162c39d05b50856159846483df112c226885483c31134223884e821708843f1405587ce2fe2004c93f017a17d40f088b108ea09f415a844b02aa01541df8d9f03de23fc42b86ff0f520acc1d384870c8619145f685d31a56084c47982c5021600240ce41ef8b2a07bc1e084190bb208544a983c51299085602887ba83df21a4028878a80ab015420888f880ab10444b180510f79002602a8009030d07862fa895d081210440f0895f042a0b9a0f0c3d903c102f60f7860b127e0b446b184830b6a163c6d582e7056a084c0cb8d8107be02f462585c68c1707bc2fac41b102917ce25489348be3149c0b045c98b9205c20f7c1ef0b7f36ac2ec82b9050216fc71445d98812080a2ebc0a30142240a2eac409004d07be0f7841b103917362a6886e80bb090402e45c9990e307a2e3c097004917164ee85a313d507be0f782d11ac636ac2dfc40901ed07be0f782b5083616fc19e81330ff116fe3fc8d0b107114c6099833c87bf0b441388cab1af906463ca87970f1214c41ef413388d63114099819083df113420d85f503dd16f623985270a2a357a173c57705ce0002102c0010ace081229ec3a7111d0e8622683a0860b118c18244258b7a109429e45bd866a0cfc1a08ab48b732c0c0ae8a908b532b141978abc8b4f011c185459982aa16622cec171046a05b22cdc577116e00022ccc40f025d0afe2ab853680830afc2368d4f008103ce0798103004906be2368c0d1a96353466d8d78835b06b40d7861888b3116440a40358a9e0ab401a449388be16cc249457b8af634ca2b7c39f0add139622d83dc8843029428a84210c090dce41984e506e515fe2968af089cb20d42d984e48adf2164210c41f0841152627480368a7b2ecc19d8ac489cb14b406a8b7c86e713941b985b489cb0dcc41588431082144442f4373906e0dcc416880d0a261e046e687f703621ffc700881286e7148c41b853d1022139428b83c10cc61fec5f68be90362201c44a8d411a7233fc08e883f103e15941f68023107a14941b9453d906e115429185110a7a33ac04f85490ef21084404453d8a2214f22a4c2b1162a19a430381fd102914f60598adb0a7a029405187f28a7b1ddc053877881ab149c40a400981aa002229dc11d07d914c66118b9e8a5f09c465e452b8aee00da290c7d91af6249205dc5df0cc62fb405d451f915a145c47845198bf62d8a287c787014e1e621cdc39b11bd140e28a889c89e314b42da8b7c867b0cf420d882889df02946a2436d86da0da2272c811162a21121c6c5110a2a22ba19ec33d083617ca1bec0a3014a21721b6c50905490cf620d844903de2052147c455051d08de19e862a82030aac080420184020df20f9c23703e5088e167822286930bec1c642ed86920db205fc43b017d000e06a800283df0bb441a41938fc6149c3dd404586ce07ba020c1c1008a01040c944e389d60fea26fc2cf0c15137608a8b0a8827112420944d38ade2fea043c4e3010d13466418d8a898b0b3c01444b78aa2239a259c0f502e5061632f8184895b012466b44a38942309a1edc3b307b6128c04643db807a00ec1ed44a380be0184696448588362002240c5e919e60992238c17307ae0d6a234c03d1b7d05460a88a9102ca2a72229c49d197510f621e845288cb169c2f5445981722002229c43b0a920a92227cbed112910961a1833915650ca61948b7287cf0acc1f3441387360bb21f3c5a70ce50f66232864c878b041c37c43c381f618921d8c3b307f601ac32d43a389d610021d0c44711110e661ce887e872f038c37c438f88321f32194c32916bd0cf61d083a713610cce180835a86570ccc19e832906550cf65ab833d15410cce5a38b4b06662a7a1c5c77d0f261e1407287c486fb1f8c1cd87d485d3018c62842bd81722552153c09906d10a660f5804906b5051e0a3813f0049098e20887dc847710a4664422f8822))))) (q (q (q (ReplayFast.packedGroup 6 0x252c0348117049e28e408581b3034d01a62308a3700e6303404581710406149402883f707f201a411b83f30532381422141a7967a2dd42c48b6c81b30b7c17082d912b6144c2ca845d034e089c12681ab12963264164857705b633ac68082fd0ae6127425384fd039632e40f981eb010632c419280d904bd07ce0f9865c85fb12bc65c84c485b70aa44ad42c98b2a117464c82c5806e080a154cda710c9093622e8c7e844f256c61881ab8562144c17586530cca343c4aa41a782f628dc06181a7129606ac62e83871b2a27e40f38a71063e06c624e8506835710dc69f41a7886e0b0a0d2c657051215ea0c7c85b0a26221a0c4c38d1146144c46b41418a3e235209dc8610a062212091c5fb1aba0b24154851505b502ae15081db047900660c78019015609340d882fd0a460eb40c48b62803306c40138073047200640cc80270362048c20382631a16078207cc405058900660d8828d0032307c16881a50362002423780b702c2096a00cc2b705a2009c0bc80f9034e10d42138615188a00fc0d5809300320a9207cc14101f2009c039813b064a0cf40d88598835b14b40048b64833b18bc4f44189979a099a051c0a308ae0e7c0c4402f8212061a001c2b3044e0f1c67e8663005e2fb40d6819b000606721a9c353007a0c3212ac213059e09c42b881cb04c100260048254867b00241b943378012166a189c00909810c16004892285fb002440242db80121fb2165c009138d0b2600487d6858b002441d42bf801226ea156c00911950aa600487b4851b002449642678012279a132c0091119098e00489da84b700244ac4239801220ca114c0091381087600487d08437002448c4217859a11ec24c86730bd633fc0cd85650a75083e1338aac8123024401c420b88fa0b0a0ffc5910b2606520fcc1f91176153445e41f98a9e12da0f6c1ed17422e542c28bd683db152c2be8ba10b162e5a0e1c38519bd05de00489ae824b002446e4073824a05dc6b7893f02ee35bc0928d9f0386367c0d88d6f059634cc20286771176261c30780b900e6241a0e1c4050f8905de0e1800902ed070e00481250386078600489808387070c084c0090211070e6b687ee833300244ca4125824a06c4004812507ca13042cd8c33026209dc2e4418f8362061e00487e0824f002405c8958824b049c0928d9f080a22ca092c1271b3e061c0928d9f059a101447c8d33184606da0c3c40512c5049e0c38d9f031e367c09284771a7a10143398127114d063e20288e4830f061c6cf818f080a27720c7cd9f017211e420281fe830f04940c3879b0f4a367c3d1847705fa34f20c3c1871b3e10143de4187830e0494675809f1b3e11e415684050fd2063c3d94187801204940bbc595098104966cf81c3030e082c0e181871b3e07b40e181871b3e078405c81770596070c0c38d410ce619d433b86790c2e183c2f78125033204741078997127a0b3c13b81f90519083e05c80731261061e6b28186841710144b241ed880a239a0f0c4050fd5070e0048d9f03860784202896083c300240f0840511c5078605c8477080a00244f785f11265070e00484050fcd034637c82290a6d006612d80368013106c00480191029002620d8009038600643fc844d072620d2004c0090baa36ac06841c380321e0a004c019090a002400c85f50386380400c841b1069070e3dd87c30fc60064164847502ee34f429386730cee19e46f4860f0bde04740ce80bd0f6237f40f6828d0f92082c10782cf038609d412f41bb89da09920c4c5cf031104ce02f814a8227085c18240d1856e14c2055c2b702650106279821a803300640558d9f01a200243d8890500822172068c41901a200642df80ab0012102448288a508ea11343d886211226121c32285d312560e5c6e740bb921e02ea068c0ab0032367c42e40ab81560344166808b037602ac1408112837700646cf888f003202ac6cf87911c022192068c41901a202ac23a87cd037626c2068c0ab0032367c20c887d0f1e380443140ab8b7e237c05585bf08e606ec3d040ab8b7e00646cf884c810302045ff802480a318045bb4019803210444944041843a247a00cc263082216fc00484830082149446c8475015600644f8854f047100662088263008216fc15f82b711b211d41d3805112ca00646ac80d08157262402889868083098c20881e108220afc1318c330082027c068895480830afc6b580f1186600240208263082216fc45d82a9116607b447283a708e60b2c69e8527084219dc469860f0b8202ac105853900fe070c27c8312857f16fc20888d904c6277423a81bb11110a0e1ce88b0847316d45c0411388ea05cc0b880e3023a376408942378272302210bc17f042d08be4d483c11385088608c817d07a5085e231844306ca0c1210ac52b0fbd08061208c4b023205ba0ffcd3d0cee183c03989288013087c00441e1874e27720e8c4ef197e228a0d9c239192106461db83c2830f0f942954113855e11340c3410b89fa13fc0ca40ff8766219a05ec4590f050026204800880ab0ad426f4009801202f402a88db059205dc15a8191036609f40898413126e27d40f683c1112e03fc6b0809f0215044e6b68413126e225c0f682af1b4617742e9811300ce267a0d9c36b0679064605e800900aa236c0c8827d056a07444e9892103c2275422583370366) (ReplayFast.packedGroup 6 0x73c25841b18a4a160c5c041a78176086c0c680bb12ee04a46b289791202144c5bc81a7133206c4128857305e1086e02a8128831b0c1405dc0bb0b6605da05dc18d1b56080c05d822908fe10144dc8bf50abd02ee0c68dab040602ec4c7806910f2086c23f82c71a66101413186730cca366c48d8915045e0af2131c06910f234cc202857b0ce6199460889a9136e08be618855e843701a443c8dab0176263c133821b13b20afa0c6c0bb031a08bc11489ab08ba30c4131422f831a16d405d898f00d221e4094847d0936230c69c82170ce635c44d3418d936602ec0348879131e04a42da818d119a251c3ce418d80d221e469c82ad042e19cc6b889b6817706340bb85b31a360a64117891d114201a443c80eb055a1cd405d8982855b0b344a38002853301a443c87291356230c05d80eb12dd08be11782bd00d20a62117c069045e21e20c6c17708ba30c464c8d1b0b6601a443c89b3031a1e74466821d9b4e22820c6c06910f203ac166818c80d30dac23582b7043a0ab4034807319ca35941018c31193101a6410821d00320dac0348355119e16cc1c0406980d20d5610e836b04b621440134069843a33ac04f80191142105c4638d0b1172153c466835500d10ab61b5821d0252096e23e849a843b099c00c821d04b60ab21c7cd5102510dae4d88177071e0e5c1df836b07260e844f487be8727198c00c88c517d22fb41b5839b071e350444a8cff023a15941c98523074d0dae1df8019071e1184606833d06d6230c1d0866507890dae1df8d0b06d61184606833d072e00641c783c30cca1e741e2c0ef00ce263a1e1cb150b2e153448a43bf872e0e6c3e943a78a4a160c5ba439799d6027c00c838f072d0e861d0836b1a1631ac4b743a18b2e30bc2a6896f1a16269a1cbc397118638044a443978ade02921c7c39b057b0af4288851312210dae2288455134d07a600d89ac83c307a41d0839706d60e9c0f0833d071e11f41d983ff0bba0efa0f4c3a1072e0dac0f487d308aa0e9c0f0833d071e11f41d9821707fe21e43318c2f1a161efa0f4c1e9072e23d20f4c39707420dac1d381e1067a0e3c23e83b307fe17741df8e0103d10efe2d9861f0d3a21e422b8d15120107861668d9f1aca09dc43c8457077e080c69986730cf2174c2f78895023a05bc07181071b9e07821dfc47d07661f0410b83ff01c615ac3e943a782520eac64d43a1843a0e66133825b9c02096a1cbc3990bd619cc1cb439982ee0dac2e98da310f2199458a8399073716cc69143998452119c0bc82b719d6367c6e4833d012a103c4df847d07660c721cbc895023a0b3467f8d330aca05dc1c9c3ed135903b60718d0101d90e3e4288916871b1e341be886c870b175c3d541d183a2143c3cf433782b60cf216dc4330921055e16d81568597136437242998166148c14c8ada84d715a44c74263993204a2108c30b1bda0c220f0cc0f12f1066620b87dc825334a41bb412783c200242bf40d18332061c084812704ca0cdc6d5823904d604a4108818704ce098c06885b704b5034615586730ba6184c36a841d059603440bb4127824a06647078127030d0dce15a852e83c3049c0924109821207821b8c09b054904062f08100863f07f412d41a38ace068a17ec55111250bce67b811485d712846fa42e78be6328a16dc2990f5a028443b42c985520f2215ec9ab0a2a2472154c287008e2fc214cc37d0f590a3e3e7887b134e26dc4a389b8847b09ec11e424d8ad221ca0f4c7e31392270c6b3891a8397146c0f440038566072c23d8002844f035441a41b7836e0d0419f832d157d06de2d4834306622ef202dc05b036e27220afcb1b02be2cfa0f9c4291989072e23d8c4c82b716e40b1815b152d06de293894e836708ec64c40bb85e602ea08bc3b30776045a0d7c47d094906ae1a6831e834f06c4263418d936621e44d6896d12e105d61f9818d0885000e0ba8511000506960bd8197088614246dc416584b602960528165062a22c20b2c06912b90296034895d0a5a069447b81650b660ae44a780a50c1a250c56f80b3035e03bc19e41658a5a05940d2c1930b662df20b2cd5d0b660ae447b895b02ca219467583870c1a124c23e82e682cb357428682cd08f605944a583a508160bac61686810ca2194c5f68be90ba622542d785b1023a15941f6895482cb16cc345406980d223da06ccad502ca2b82034c06912b603640d280c303560adc3068af50a5a0ac428981a716fa0a0c15e847b1286114468241ab834a0ac428982a9034f1ef40c9879b08a20dba0d2c59508fe3494291845d09210366034895b0b2a3544101851301b214b4345852317be064c0d2894e81b316546a882030a2603642b3852d0cf62f7c5f08251036215ca06cc5951aa2080c28984fb01b2069c1758192834f194c33281a681b314d42d5406992b60b8403487bb01b2144c2ca81a70cc619a45f485c105d630c464d855f040611fc2d58d410505069e60881b710ca342c49f40d988b60ac428985950a4628dc4a780a51ab62fbc33481a50c5a080c147847d07660d84532844280d30b64158895b0a2601a43de8451034e03643cd41a7880a1f7c6bf84170ef503660c9836e80d30b7c17082d912b6036403482a8818f2a9c56d80c715dd01a629685130b2a148c51b8ceb1a0211846e481ab1b5e00fc04a8093008a)) (q (ReplayFast.packedGroup 6 0xdb4036835a834b0754609828a8297084c15a82cf00aa16cc138814b04c2074c31c835a8297328c62184f509e6041c07d83cf1c320d6c1ab8cb1029612240d242238406076c11f85230bf6159c5bb8c1314ca29f20ccc179056a088c0498dc8821b061c6b7833d1a0204340cc439388fa0ecc64a83510abd04260848264811b116c04683db001d0c0e1c8850081ab03541818255175507e63e380b903f10a7614e822286770cec026825b168d0e4627f81e5099613240f383910b162d3c0268aa887232a740268b34871f0e3c12d804d17610e3e561822f15750dd61f78d16863b122c18e42f986ea272c28a8930831f169c17c849d031e0054325438d97362e1c5678bc700622f721c2cbad04b62ae217ec2fd10e10cfe19f825b16bd0e061c08ab705322b2a1c0c04d04522eda1bac5130a22247a1b8cd0713910db61b8844286d705dc0f880ec860703545db415789460fcc1fc8156831f127c1818368827704ec42e8515031d0d8e44980e501cf2624073887083c307845da828f157507860f0804d15910d061a08aa4856307741b9428984e20ad410984cd185607541454273805e04e413982b102e1097613982ef03a605c212bc2ef195a0a2a0b0c4270852095c1fd410981ca042206ac299045e2f0205ec80f047209744188de7100211e441a881501aa05846f380bc84bb08e4418878304ba203c18a883703121fe441a8c1103121fe40508835062a20dc331866917d2181c32482891a6509763c181890ff20474400880f04ba02840c487f9112a17ac2e98631106e16cc56f414d829a31c4168847f1b810d7e22e8da886ab0dec17c40df81be38421a9c45b09a22fc21a1cacd05322aea1a0c299153d0cfe566825515850cee550822f153d0ce625181ec80e732240f6402780e6009a19bc255045e2ee219ac3830b41092623e82488663030c06080631bcd0cbe20b88d8865b2a740ae8b1686572144101425d896a142c12e432986c632e41c8432788c201cc67c8026836710041a681b286130b8467c426384c6080a11dc23b19f10b6e52982bf857e2d5c1178b4a857f095414c8b46857b33e4158c429047633cc28e42ad807a0c2422d8a8680ef11f40f9807703650aae21582da809b0cec02642998672013214ac3a500990a3e1a0804c84d7103402642638816013212dc33100990956197804c847b0cb4026422f864e0132114c3430099089619f804c82471434091421d856a08f210dc3f306e902ae14a80aa83fb132c1a940078016001a0f4c4cb0b4d078619a804c83b3105402641cd81ee3104101411387660ec432d812d0225072e1b68442836f0d6c05283a907ad01c6038804c831320d4675833d0152340401f809f031220dc6ae85b307c212520c4c019100211ec40782b10a26181440a4141831205020d8c497193101b627b806d08fa31220d3c385071906362bb81ec8297017c6ff8667029505de0b981510679055e02683fb18560caa094c16d066d044627d804c81db10941af804c81d701341948b528177159c3ef40a586ba06dc026406986560132033c41d009b05dc026847f093605dc026831500ce01a443c80a51356368c48e40a580ce01a443c81570c61013602680a502ee063405d885104b61f7a026c0bb009a07844d2404d82ee03ac5078d5d009a336a052c06910f2019c05d817701d6357428680a501da0abc0508d7b03fa107c294860281db380448d40a5814a05da075c18d00ce01a443c80eb044a26ca075c971009b03b405d8067009a03ac088806910f2208c3bf85b11015044620b806700d221e408889a71b462452088c177141e15546ae81cb01de21444c78255136903ae07680bb00d221e44d9811101d6263a088c06910f226cc159804d01de34e46a9882281db02ec076805500d221e407581770b6607844d581770b660134413885104b626fa076c0bb00ce05dc026806910f2263c08880e3181e04a42d980ec82530e3c0bb4111825202ec4c78177009a01a443c8bf10aae085c076c0ef104d02ee46680bb119e01a443c821d0f3902ee02687fd00ce05dc03488790b6602ec45c861f118e044445040bb809a1ff4033806910f20aac0728183114202843ce406782ee02ec0768067062a22e40bb80ed00ce0c5402687fd0b66187c20b88c680cf02ec4b885dd17d2174c67f806704d503b607681a7036223140c680bb0bba2fb42e9817700d221e400d8217078a25d20d8c0ed031a02ec2e9806910f2069c2d188c7078a25ca0d3c0ed031a02ec2e98979078a233a076c0ed02ee063423f8069034e326c24d8417051d069e0bb8203080a01a40d3845b08ba0a3a0d3c17718fe03b60bb847f09360eaa05dc17701da02ec0d385dd17d2013418a81b1039a350441241cd81da05dc05d81a7009a0c540d885dd17da07a20d8c7fd081e23220d3c04d104e103c4df40ed8bce19b40bb806910f203b42d985df136503b610f81a7009a01a408a817701da2c3a0d3cd5102ed063602688208177179c33680690bbe21e2056caf9183101360c680bb015a35440d781a7131e06c413e81cd023e01320e6cde103be18fa0d8c0ad031a06bc05d8d510361069e167827719ca015409c82910a4a05c412f81d90c7d02b60c680bb00d221e40d382ab02520b3c13b8d1b1aca02b4467891d014a07343e940ad843e153c0568b810b96) (q (ReplayFast.packedGroup 6 0x10b42488209067a02a40098093143e02b40678a148127058c4fd4013801210fc151843b086a10b42488209067a0c741a680130b1e148c51c807d0276039450f401380120cf421a842d09220a8c14d858f087602b408a896b0076141400e80d7029a004c07b809303a2050450b40a9801210d4151843f087610b42488209085a10ec054824b143e0f741c540a9854610d4216858f0876045428280958bf628e2049c121144501de03b8a95153501de0b1815d160901a658b83e9166d01861ad8068808316145bb4009830e0e64092800900320342008c12702c201040c48045002209ac101401182c233ac04f809502ca07ec03081e302c201040c480110a5a0064141815e80c300640b08045008206242308d0119d605e403b805308fa00fc5768061088501de022809515460064049401182c2011402081891a0233ac01f8461012a00640bc80110b3e0594546807681270a5446f407788fa12442478aed063a01861d981d911b101160b08127008206240658161008206246808ceb007e118409382b7003205e464c847d04162bb424885230af202c444d82d905c2024c030811708860a9462883b90a860594296815f008a0e7408580b915ed01860b280610172286a030c52d0a4605041418a84808305846808ceb007e118409382b702f20c9c6b78d9f004e326407882d905c211f45768061041604d40498041011605b2020c027007e010421e81691181018623e82e105b20c7403b81c3087a024c0a1802502e201840f382be812b049c189809503120c9c17080a88083149457681791b92148c1d58093008102a604a818900de009c2308c99064e05b42448ceb1a0200fc6cf8d6f024e0adc0bc8171028602a404985230a4a00fc576806f07560b64020c43d08860a840ed804107f60d2c18b834509b607fa04ac4611a0233ac00c815500e202540b3847d04161244170818311363142020c4a3008207fc2ba8545017d059e04a8577024e0b1204ac09508c2049c18480cb881e080a04ac183033234046758011056e0b3c171807102aa059c57480cb16720ea404a81a1881e03da04acceb1a0200fc0a38095022d06660b38a2a822f11f46758d01007e11840bc84430332045a0c1c06f02ce0cb20b6c237004d05861898127824e0c146a68c3302c20e1c24a4161824e0adc3068127060a0c9c6b58c331b5e11b415b8dc90126318444d8189013e16942c7801902f2150c0a482a505820b540b28305094a12540af846f072a0a0c05c86ce824f049c00c80c2824f16cc00c8126815330dc65b81bd0152035c6458025026e009a0a6c3bb0a3903560bf817d004901de06a83af00ed03560b0805300ee04e423e848b046e09e424087c11a5a147401d814d0872088430a81c301aa0afa0b0c07702c235441d7416180ee04e40c183af064e33e411d816d02e20584139857118da192a0c1c07702720af41d7416b845201345dd40d584f20e440a581bb0a0101de09c816b080201dc0a580a480ef04e403b818704f205ac09c840101aa099c0a58295171905ae09c823704f212020a5c391185503560b58d6501aa04e4292814b0b3905ae0b583af035905ae0c3829504cd053609c825c829704e4098c1d305dd04be3f181098faa0acc6ad866317d2144422b819306de16ac3d087df028a1f242b482c70b59000e166800281f32c841f58bc881ab326c23e813904ee22ac32d817109e606aa067c37d123e028443f408d8fb61e5c05387b8805f017c04640098032061c09880f90212035406782d3005e0024296812f161224e42b68c3a8263033c00c80d505a604c460181a108660024296824105ee04ba067c28d04ea143400c8265030e0b4c15780a1029608e409881a1016e033c304831e819f17942e1818302d6033a0a5c01904ca0abc28681870142052c2f18607063d052e13281090d4504be0c38267075a2f345b240d580320b4c01780d5026209dc10081a081f3051405e40d5828a166407c812e80db03540a5814d07ae011c18784cb00da0ce20a6c24308d205da0a5c0d500da0ad40a583d7020e36c46f0823f053e0a840a685a703d20ce20a6c187079a116c0da8489068a110c0e5814d07f605d400a80990bfa31420e5c187115608520dac187193208520a5c18701aa01b4121817707960ab41c9821481ab316c0c3804900da35542968193067a03540a6815e81ab061c091804908fa326c252834f0a46052a036c2b5030e015416782130b6601b423e80d5034a076c024845b0766148c2fd8a37017d06961098271056a33b41b940d581aa061c036847d00aa16cc10982cf04e20ad429185fb146e06941c881d509fa077c0ff8e190516134c1b9823f07e60f5405f41a5830e01542d985230bf609c40a5c52d03262f4c2c68b9a81ab061c02a85b30512148c2fd80d504ae074c1c0406d80da09c4158817680db061c02a85b3042609c415a806d0512052c0d280d58a4617ec06a41a598b61b920a5c32104ad01b60c3810d00aa16cc10982cf04e20ad4111806d085e116c24582a5095a052c0d281df0539052e167827101da00ec04581d3103101b615a8271059e084c0c380550b66088c29185fb146e01b414e81df03ba073c70c828b06460d6c1ae8049079a122405fc36d039501b610982b5059e0a9413883d7034a052c24f82eb0046098405f81b503a6) (ReplayFast.packedGroup 6 0xdb2037c04709460c3a02cc42d002606a201ec5770002159c34040219aaa04bc029803d0042041c02c827f02de017c0cf806f01620dec1e881dd1be501be02c807f14a6024c0374113810a044a097c27f024a08ec0498c0514a62dcc12a8b5e812709fc0f38c04804301640f38059020e09fc0b7805f00420aa4529828d086204bc04982b102a5024e16881db012500f61d58125020e07cc13e8d57051a00f46024069865a019c0c7834d00d20a7407b8b44831f03c40b381a0825f08dc101408d811a04bc1be80a1110d04be046837d124d024e2b38092811f0ecc155808e819308ac08a4093866e2ebc14c8bc280df01bc04940ad814a0d6402381b08153045c30f4035815206a2001c3950006006e08b80f080070e54064818f00060cf4073812f0fc627ac46f888f05ca256a001c18f019200d400d839f0fca1e840018790803700d40c780c90fc627ac46f888f0566108c2ee8bed015a006c10140ad93d600d4447818f11be085c0f74035831e00d446f8395015a06a41954035815a063c0648395073e1f943d08455006a06a4101418f831e0cf40908395003205340f7c0c9025e07ba0c7c0c9072a039c0b48dab0aee04bc1024035821a00d43e140c99392272c1ca80c902420064168814d10fe27142d1833d1afe101410140c98faa272c1ca80c9026a063c12b887e831f369c48f40c991a2272c10187d5072a387c4288d4101920cf433980e70ba618c443f412f873e1f94084879081cf01e401340cd81ce087c0748362811f03b4085804c8043049407d802080b309f460240578fd604bc3c94005954e001412d8b58809f07941814005800a0bd41178380800b0334002808f00ae2d340c785e91712025451b828f17960dec15e8b77009e339c0e683eb1645013e51b83e5026a110c1f88b2304a601642ff85db009e15f45898b3b17a9063e5a680cd000a023c51b8dd718aa002c6ba824906f6059a066c005011e28dc5a6831b026a063c108800d0016192c270849d060e0f44136408f94fa29d426580cc80af001455b8acb099613ac02b8c790615015e27584cb141628dc6eb8c550bd209140058aaf151e0c34124837b06fe2b1c54580c90cc2023c02b8ace800b28dc1148ab714160894563858715a22cec5498005012a0dec15e85e916ee2abc0f883e5026a110c1f882471531001626a800506160034005831b09c20a7a15fc3f5057a13cc68b818f0c96002c10842bd812a0dec1ba41f1839a339c1f58a98831f063c0f840db8766036a11ec2bd158608f456442bd851e096c5df42bb87660aaa08dc0a902350ade1c7822f89d60c0a0b5c16b068507f60fe822f070901361a08229009a2d2a018cb6716722a8c5aa8031164907f61c2804d158107960f281e7067507960f281e702e62cec0de84e9008e35d410a85490405047e08f8b6e810b04d40a183f3055901fe03f82b7033e022c042820903fa17e40f1863e8413059c0c183b307560dec10442b783ce0adc04581e319e62dba15bc1e701160afa157c3f916dd06c626581b0855b02540bf8c1a855704d4181814b09c50aa61d9828c854b0c0c0a583a2854706a405480950a450a861fc81ec853f04d41e840738bf207b2017c4f300e500260178008853b22ac00441b38366002214dc51d00110a3664a800884930924004428986be0022143c33100110a161a98008836f06dc004420b84160022141c4e5001109e6155800884e70aa400442118422002203cc079001109b6164800884cf0bcc0044265862a002212ecd49001106be0d7800884af09b400441b1836200220f9c1f30011092e67b8008847733e40044217842e0022104c209001108e634e8008846f1294004423587da0022119c2c30011088e1a4800884430aec004421589760022100c68b001107ee255800883d30a1c00441db897a00220eacbf10011073e68080088397379c00441bd941e00220ddcdef001106d66d68008835b370c00441ab9ade00220d4cc99001106666b2800883133574004418799d600220c1cd51001105b6691800882d3346c0044167993600220b1cb070011058624b800882bf31fc004414d8abe002209ac47d0011049622d8008824311fc00441178b660022085c3a9001103c624a800881cb124400440d1891a002205cc48b001102c62448008815b118400440a988be002204ac45d0011024e5aa822516ad01be11e825516c101162998008802700240098435054610fc21d842d09220c74104858f008a148c04a4013801210d4151843f087610b4248831d0b261644009810b001210d42168491054610fc21d831d0412024c054806f05c211c44fe40a98012024c21a842d09220a8c21f843b063a082417080a906a202c45318591086a0a6c2c782a10876162c2c28a7f1502196405640b18536163c15089a11be20ff4056c0ad04be04e40b480ab05cd02b62c7811f094638ec0838c8c815311c44d08a088127002421a82a3087e10ec2168491063a0d341708171064637c42738a62805723f41424013801210d4151843f087610b4248831d0412004c1a68687067a074c5198a29046628aa009c009087e0a8c21d8435085a1244104833d002600240498a1f043e10d4151843f087610b4248831d13f6066411a8a410806130c01581a90bee188c6538a2f069e161c51a4013801210fc151843b086a)))) (q (q (ReplayFast.packedGroup 6 0x7e09a802501ee00cc00f8202806704d4012803d0242236c0778992804b04d4010c40f007900561a5822e800f049401081350766059c00980470092012c0198443000e082c012801502ea0ec2012c0d718a2009404c81b4800f0ecc09281350886035c02683b1000d013609a84a302ae0d5418540338096011c024802102f60ba468e804d057600ca026c125026a08541058c7d009a07a403084fd07c501360138e2700d9012e023804902ce04d40c183b3024a0aa40ea8559009605fc0be8441004a0ec403583e3094e13a419a80330446009c0bb404b80260ad4092844306f605dc16b822d017d01260108ca1021e05ec15483010411011e0b38013076604d415a812504e20b3c1098047028e03fc0878176808f05fc1b64041876a0f342b984e900c100fe15a81b50052065a01dc167002608d414e84f3076604d407082b5024a0c641058345025207a408783e304620094167817f017d006e04480830049002e06d829a800b01045b980050002002a002c00503c6055402080f10036001401f803b039203aa01fc03f163d01060f38004807f2d140ac8b0e803703c4000800505da364c0b6809501ca04d400d81cc8017044441a4005800a08f40f0800b007e2f441478acc807f08a41128ac88017375c09a822101a2025406240058016001419f803f02d6014c15f403f942208a4541400580ce002c0b58b1f007e00f409a84010cb606ec0eb81c3000a17a40208581159901061148b8515c62e2c25f81f5010d00fe569822917b5002e0058311071e00fc03b8b3b008e35d414e826b005d002e58f800b1586057401fc2a5007b000405e400b807a002c62b403d856e132c640838302c208bc152814b01f20732019c03d04aa00ca01eca0704b629da019c229140500c61db828c805f06f4101402b856a072c0da80631bf1009e17080e480372d7c1f48b1e800f00941b283aa800300040f3800700360a04015863f16de0b9c65180211911001e0038001005606246c981e701160b6a003c001011600ac13140018502001c000802b02e2339c0308173167618fa003c02b004e000400380a500c2042c01782e105be02c405c847102e605c402380d70062046417f81c10002001c030802f05c205cc015802702e2035c02380a502160b7c05880b908e200c408c83cd05b2004c0c6808102fe02fc12c81ea806300ac0108049061e08fc0d2849f037e0a9c1b481b5002a054a017c001000e02940858061005e008413e8d63009211c46d8402f800200ac017816904ca06b4292857705e100be13c8001000e029408580610056009c017827719ca05cc0b880b30526011c095808101860272017c02b0aee000400380a502160a0423881ec800f0a04003402d895e30a2014c097050d001e003802b0c7200040b9817101ae01ac1918c490052054c13281ad005d00a6167826105223392003c02b0c72009c00082e102e605c406b806b064600a404a810b02be03b4003815305f60a2c08c402980560b840b8806b1892129c254832302e6035c16f82d9022e18e4000802901da004c05880b9005a054c0bd81b5054e110c1de802101ea012c6c8402d80020a2c2f981ec80530b840b88003064600041a28b92800300040168029033200ac1624001805a00ac0278001040200a401f4001805a00ac014803f005600a40138391006202cc14081710066080c015852d007a07140004033805609942a38032806302cc05d87d50f62048c5bb807b03262b940538790805300c40cc827702d200ac01480270296042c06181df0166148c609852d00820be41b84031805615da014c4e9005603c400d814b0aee0bac651857304d20d6416784af02e63004023825115fa058416f81df00520ca400180308083016c1c6402d89d600ac140802d02e100fe01b80f68057013401582ab054a0c0c1f881e4805701340d7803f024a00840b383b306960d3c01580450a7e07a201fc281041606bc291804d0722082c045800302e206bc6d5803f04360ee42ad8051028213e40b2806506e100fe020808b02e204b40b9820b00b204d403c80b3007e2bb40d5818a80f306bc0268041069601142ae84fd011605cc0b8812d027204dc08e80e3041601646d58135030e15d403c84af088209e41b4800d0136046415a82d9049d01e60c38575184a01e4091813b02821b2c166847b0886377c0cd8445011a061203cc1df071a030c02dc0c703250106105804d011605cc0018171023a06bc6d58079054602b41a383f90166016c0208b8e80b7050402d8de8809b01fc140804c80df0bf42a785cc809b016409a817302e204dc0268021056a03cc042809504160ab411d83f100de018414b82ca810b024c0268021010a05cc0db8061009236c40378de081270abc0b8404d809a05c40b980d700b206bc09a85250126061c07380fd15da062c10d81ec8127149406b8119008e0a84030404d812605c409b817301ae016409a8325041601340828112809b0464023804c810b0eac1b5406f82e605c409b80f302060ad409c805901ba01bc105808500e503760bf813500c203b41f883f9017207b42a1836c812705c409c817300de01841fc81ed0a860fc409b8059026a04940c184b302fe024c16c818280df05c409c817307ae011c0f683f300de0494083818301ba0b640b8814302fe016409a809385be) (ReplayFast.packedGroup 5 0x1002025c04500ce14940d9800902aa017c6298c5103ba0872022c0450a4a008c09f8271056a00440ee804b19790116033809f031200d4267834d0802011409f854100960ac42b0402b8a4a337415c8117023500861bb80050345002604081cb0032002410f81550112158c1328021000601bc0654009801200860308021036900260e581b502f6055403e812500f20ad413d81dd1b4200fc01580090766059c00d8013013201b201fc03f0026019203ec07d010306d40aa805c80fb00640e5826502aa022405a8079056a09ec0ee81e7197a047c1214079836a0064048807584ca0064291807d034e2b6a038c35100c901be154828505da0852016c02d054d014631f8b6f02a20c8c0db4005800a0144008888e80a302040b24005811600140008837014a27aa002c005000201bc038892f078201444e44071800201bc0028077010e247c028c05100cd01be4078077106900160c0806f022e0014059809d15bd01be000806f00e201e42f3866d1a1a105c41b4071901e168c498406f93ba24a403b89de800b045c0538005023a01bc22785dc80df000444a85ed0ba202b441789dd125201c404b807500dd02b60ec8079101d029e08b8200814b02044ae88510b46255c10b895481470fc4050813c804f0d9c036402581be0112001c0250005007e00f80268143007c156409f824e000a04ec0cf0005002600f80088137007c4604097852a000a038c0710005024e00f8266811f007c125408d803e08e2045c01f046d021e4a38002810b007c70a40819c02000a03fc01f040d01ee00f8dc080f316c400140779b4e000a03ac0a1000501be069800280db007c221406b803e039202bc01f01a10086000805c80230044001c01f00421f5402b84550fc604242888001067a103c3ef841700061f743c88125029a0ecc0bc8187021a004c221809f0f860d840ce837880af015c08b87e480af0084000833d082e007c11c82370496008402b4065803e0532030c01f0465008603080210fbd018600087830416019a02dc01f001208240474059803e058a021c01f00860e240574051821606e2027c125038d01360008226809700040fb4049802607ea023c29d042a035c2b1820d12d60cca005c1d503d20c041a28563001500ce00f8125005a0f3c67840258066087c01280cd0a4a000408a8551161500ce10f8025019a14940008115139e27c4449826f08ae00cc0808b1104ea266a019c21f139e224c05180b702ca06d40fc402591da009410f8525110201bc448826f0a2200cc01288911102144410f806f0a4a2dd42298cef049a01d2019c2750a462e72012c55301d2087c292800109b9)) (q (ReplayFast.packedGroup 4 0x6d403180190012055400380b5001a030200bc01702aa004404940178022023c15a8155002e006c00e8e2900aa314200ec155002e09c4628817b036a0b4402480290191006e107800980120194033801b06a207a4207802e80130014004832e803700140118067004a008429f800902aa09ec01880350ab2342c00d801d01f6064401c85230055006e1d981250106022406a801b008606540ff802680870c5c2b88149053900d600880210062310c26b802300ce128c1b9808902aa02d40984031800a008c00480a9065d008e03380250042008c09283b3006202241468035022e00440aa802500ce008401185f30a7e04941d9808900620a342ba8275059e158c31d81d304bd00d6033815504ba02342b1809a804b0084012808b05cd00c61a88c83022e015a012c00500ce009401085770a7e00240aa80a904e232cc1778133196200740be83b7006206440e780ab0a46010c015c1d102820362012c0210aee14fc011802519660bba012c021004615dc0048cb10561008e6c3802a804300240aa802500420b3c0118133043209d40e98260804700d400480250042008c0458524806b009401a8067024a01941a6806b163203da01ac067001205540998cb100e200c2012c067004a08541a68064804b019c0048155008a012c01a834d004a) (q (ReplayFast.packedGroup 3 0x6d40bd808b0012002c0ad8151024a0194035801305ba001c0068283005a01b2006c12505a200340aa8439076601fa003c013024a0b44042817b001a00240aa8007001e01fc6388d11097100460058009003e0542006c275001600240a8400b80ce0014005800d00320cbc00480070075002e0088019002e045c0048155022a059c00d80670016011c170801500a201a200dc005001a005c08b826f130622f44248077113d00660d08016801b005c08b800902aa05ec00c81cb00ce006c08a856300ca01640068013006609cc02780f7006e0c8c020401b8396035c0da80630032055400d814f007e090405a401b8396) (ReplayFast.packedGroup 2 0x140018001036a0022000c0030016000419e80070a5a0a24170803d02f605140e5805b00a60b4403d8241009a017405080a303fa086c6ba80728017000c002800980022002003c0030002018419e4003800a000c0088125065d000e00180950021000e004800b02a2022c0e78007000602cc13d8074800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18306 : (runProg 6 (evenMask 217) (s18306,get4 s18306 0) p18306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h60 h63 h64 h80 h84 h88 h96 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u84 Z1232 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1238 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1244 84) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s18306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4929 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1121 u24 24),Z5992,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R Z2239 u108 108),Z3505⟩,⟨⟨Z176,Z5158,Z176,Z176⟩,⟨(R u96 (R u84 Z1456 84) 96),Z6668,(R u96 (R u84 Z1456 84) 96),(R u96 (R u84 Z1456 84) 96)⟩,(R u109 Z2421 109),(R Z3980 u72 72)⟩,⟨⟨Z498,(R Z5433 u86 86),Z498,Z498⟩,⟨Z1753,(R Z7169 u64 64),Z1753,Z1753⟩,(R (R Z2675 u120 120) u124 124),(R (R Z4316 u86 86) u87 87)⟩,⟨⟨Z671,(R (R Z5627 u39 39) u103 103),Z671,Z671⟩,⟨Z1961,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1961,Z1961⟩,(R u60 (R u44 Z3060 44) 60),(R Z4742 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5013 u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1309,(R (R Z6234 u16 16) u80 80),Z1309,Z1309⟩,(R u45 Z2303 45),Z3633⟩,⟨⟨Z261,(R Z5212 u86 86),Z261,Z261⟩,⟨(R u93 Z1495 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2508 113),(R (R Z4035 u72 72) u120 120)⟩,⟨⟨Z519,(R Z5475 u86 86),Z519,Z519⟩,⟨Z1815,(R Z7369 u64 64),Z1815,Z1815⟩,(R (R Z2783 u86 86) u120 120),(R (R Z4483 u39 39) u103 103)⟩,⟨⟨(R Z771 u80 80),(R Z5698 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z2047,Z7730,Z2047,Z2047⟩,Z3195,(R (R (R Z4776 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5047 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1356,(R (R Z6340 u16 16) u80 80),Z1356,Z1356⟩,(R u109 Z2326 109),Z3756⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),Z5253,(R (R (R Z349 u72 72) u87 87) u103 103),(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨Z1553,Z6852,Z1553,Z1553⟩,(R u49 Z2530 49),Z4124⟩,⟨⟨Z555,(R Z5515 u87 87),Z555,Z555⟩,⟨(R u44 Z1836 44),(R (R Z7441 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u113 Z2927 113),Z4596⟩,⟨⟨(R Z934 u86 86),Z5781,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u44 Z2150 44),Z7782,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3335,(R Z4829 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5098 u86 86) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1408,Z6444,Z1408,Z1408⟩,(R u109 Z2359 109),Z3868⟩,⟨⟨Z455,Z5292,Z455,Z455⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6987,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R u49 Z2589 49),Z4182⟩,⟨⟨Z579,(R Z5567 u87 87),Z579,Z579⟩,⟨Z1871,(R (R Z7462 u16 16) u80 80),Z1871,Z1871⟩,(R Z2996 u124 124),(R (R Z4644 u39 39) u103 103)⟩,⟨⟨(R u84 Z1031 84),(R (R Z5823 u39 39) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2187,(R Z7851 u64 64),Z2187,Z2187⟩,Z3454,(R (R (R Z4878 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4952 u86 86) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1169 u24 24),Z6008,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u60 (R u44 Z2248 44) 60),Z3533⟩,⟨⟨(R u84 Z183 84),(R (R Z5165 u39 39) u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1474 29),Z6704,(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2469,(R (R Z3992 u72 72) u86 86)⟩,⟨⟨Z502,(R (R Z5439 u86 86) u120 120),Z502,Z502⟩,⟨Z1760,(R (R Z7198 u16 16) u80 80),Z1760,Z1760⟩,(R u113 Z2726 113),(R Z4374 u87 87)⟩,⟨⟨(R Z695 u16 16),Z5636,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1968,Z7618,Z1968,Z1968⟩,(R u60 Z3067 60),(R (R Z4753 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5021 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1330,(R (R Z6300 u16 16) u80 80),Z1330,Z1330⟩,(R u109 Z2314 109),Z3671⟩,⟨⟨Z282,(R Z5216 u86 86),Z282,Z282⟩,⟨(R u29 Z1505 29),(R (R Z6790 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2512 113),Z4051⟩,⟨⟨Z539,(R (R (R Z5481 u39 39) u86 86) u103 103),Z539,Z539⟩,⟨Z1821,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1821,Z1821⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),Z4553⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5757 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2067,Z7735,Z2067,Z2067⟩,Z3209,(R (R (R Z4799 u72 72) u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5060,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1362,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1362,Z1362⟩,(R u45 Z2331 45),Z3763⟩,⟨⟨Z357,Z5271,Z357,Z357⟩,⟨(R u29 Z1567 29),(R Z6862 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2550 113),Z4151⟩,⟨⟨Z559,(R Z5542 u87 87),Z559,Z559⟩,⟨Z1848,(R (R Z7445 u16 16) u80 80),Z1848,Z1848⟩,(R u113 Z2939 113),Z4615⟩,⟨⟨(R u84 Z970 84),(R (R (R Z5792 u39 39) u103 103) u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2161,(R Z7796 u64 64),Z2161,Z2161⟩,Z3352,(R (R (R Z4841 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5111 u87 87) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1416,Z6524,Z1416,Z1416⟩,(R u109 Z2363 109),Z3877⟩,⟨⟨Z475,Z5298,Z475,Z475⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7071 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2603 113),(R Z4198 u87 87)⟩,⟨⟨Z593,(R (R Z5573 u87 87) u120 120),Z593,Z593⟩,⟨(R Z1920 u103 103),(R (R Z7466 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u63 (R u60 Z3006 60) 63),(R Z4659 u120 120)⟩,⟨⟨(R u84 Z1035 84),(R (R Z5830 u39 39) u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u44 Z2198 44),Z3460,(R (R Z4885 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4962 u86 86) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1255 29),(R Z6026 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u60 (R u44 Z2254 44) 60),Z3542⟩,⟨⟨(R u65 Z221 65),(R Z5174 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1485 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2484 u80 80) u108 108),(R (R (R Z4018 u39 39) u72 72) u103 103)⟩,⟨⟨Z506,(R Z5464 u86 86),Z506,Z506⟩,⟨Z1765,Z7245,Z1765,Z1765⟩,Z2748,(R Z4402 u87 87)⟩,⟨⟨(R Z721 u80 80),Z5666,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1974,Z7709,Z1974,Z1974⟩,(R u109 (R u93 Z3150 93) 109),(R (R (R Z4760 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5030 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1343,(R (R Z6314 u16 16) u80 80),Z1343,Z1343⟩,(R u109 Z2318 109),Z3707⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R (R Z5227 u39 39) u87 87) u103 103),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u29 Z1509 29),Z6839,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2516 113),(R (R Z4091 u39 39) u103 103)⟩,⟨⟨Z544,(R (R (R Z5486 u39 39) u86 86) u103 103),Z544,Z544⟩,⟨(R u44 Z1827 44),(R (R Z7421 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2841,Z4563⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z2084 45),(R Z7740 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R (R Z4805 u39 39) u72 72) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5068,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1376,Z6364,Z1376,Z1376⟩,(R u45 Z2335 45),Z3826⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5277 u39 39) u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6875,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,(R u113 Z2554 113),(R (R Z4159 u39 39) u103 103)⟩,⟨⟨Z563,(R Z5553 u87 87),Z563,Z563⟩,⟨Z1857,(R (R Z7451 u16 16) u80 80),Z1857,Z1857⟩,(R u60 Z2962 60),(R (R Z4628 u39 39) u103 103)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z5802,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z2179,(R Z7807 u64 64),Z2179,Z2179⟩,Z3395,(R Z4863 u72 72)⟩⟩,⟨⟨⟨Z159,Z5125,Z159,Z159⟩,⟨(R u96 Z1440 96),Z6546,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u45 Z2383 45),Z3881⟩,⟨⟨Z486,(R Z5308 u120 120),Z486,Z486⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7078 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2613 113),(R (R Z4223 u39 39) u103 103)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5609 u39 39) u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1940,(R (R Z7477 u16 16) u80 80),Z1940,Z1940⟩,Z3045,(R Z4694 u120 120)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z5848 u120 120),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,Z2230,Z3467,(R (R Z4899 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4974 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1292 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u60 (R u44 Z2259 44) 60),Z3589⟩,⟨⟨(R u65 Z233 65),(R Z5183 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1490 93),Z6774,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2490 49),(R Z4024 u72 72)⟩,⟨⟨Z510,(R Z5468 u86 86),Z510,Z510⟩,⟨Z1800,(R (R Z7298 u16 16) u80 80),Z1800,Z1800⟩,Z2768,Z4443⟩,⟨⟨(R Z746 u16 16),Z5688,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2043,(R Z7722 u64 64),Z2043,Z2043⟩,(R (R Z3180 u61 61) u64 64),(R (R Z4769 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5036,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1352,(R (R Z6332 u16 16) u80 80),Z1352,Z1352⟩,(R u109 Z2322 109),Z3737⟩,⟨⟨Z308,Z5237,Z308,Z308⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6844,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,(R u113 Z2521 113),(R Z4107 u120 120)⟩,⟨⟨Z548,(R (R Z5499 u86 86) u120 120),Z548,Z548⟩,⟨(R u44 Z1832 44),(R (R Z7436 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R (R Z2865 u24 24) u64 64),Z4584⟩,⟨⟨Z883,Z5772,Z883,Z883⟩,⟨(R u109 Z2121 109),Z7757,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3319,(R (R Z4811 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5092 u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1400,Z6392,Z1400,Z1400⟩,(R u45 Z2339 45),Z3841⟩,⟨⟨(R u65 Z440 65),(R (R Z5285 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u88 Z1641 88) 96),(R (R Z6938 u16 16) u80 80),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,(R u113 Z2558 113),Z4168⟩,⟨⟨Z568,(R (R (R Z5561 u39 39) u87 87) u103 103),Z568,Z568⟩,⟨(R Z1866 u108 108),(R (R Z7456 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2992,(R (R (R Z4635 u39 39) u103 103) u120 120)⟩,⟨⟨(R u84 Z1025 84),Z5809,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z2183 u108 108),(R Z7841 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3425,(R (R Z4872 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5149 u39 39) u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1447 84),Z6580,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 Z2395 45),Z3885⟩,⟨⟨Z492,(R (R Z5424 u86 86) u87 87),Z492,Z492⟩,⟨Z1736,Z7125,Z1736,Z1736⟩,Z2628,Z4236⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5615,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1948,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1948,Z1948⟩,(R (R Z3050 u124 124) u127 127),(R (R Z4736 u72 72) u86 86)⟩,⟨⟨(R Z1117 u24 24),(R (R Z5970 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2235,Z3498,(R (R Z4913 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4931,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1164,Z5994,Z1164,Z1164⟩,(R Z2240 u108 108),Z3527⟩,⟨⟨(R u84 Z177 84),Z5159,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1470 29),(R Z6670 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2435,(R Z3982 u72 72)⟩,⟨⟨Z499,(R Z5434 u86 86),Z499,Z499⟩,⟨Z1755,(R (R Z7173 u16 16) u80 80),Z1755,Z1755⟩,(R u113 Z2708 113),(R Z4318 u86 86)⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5628 u39 39) u103 103) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1962,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1962,Z1962⟩,(R u60 Z3061 60),(R (R (R Z4743 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5014,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1318,(R (R Z6236 u16 16) u80 80),Z1318,Z1318⟩,(R u45 Z2305 45),Z3639⟩,⟨⟨Z262,(R Z5213 u86 86),Z262,Z262⟩,⟨(R u93 Z1498 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2509 113),(R (R Z4036 u72 72) u120 120)⟩,⟨⟨Z522,(R Z5476 u86 86),Z522,Z522⟩,⟨(R Z1817 u103 103),Z7383,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2784 u86 86) u120 120),Z4487⟩,⟨⟨(R Z772 u80 80),Z5700,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z2048,(R Z7731 u64 64),Z2048,Z2048⟩,Z3196,(R Z4777 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5049,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1357,(R (R Z6341 u16 16) u80 80),Z1357,Z1357⟩,(R u109 Z2328 109),Z3758⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),Z5268,(R (R (R Z350 u72 72) u87 87) u103 103),(R (R (R Z350 u72 72) u87 87) u103 103)⟩,⟨(R u29 Z1564 29),(R Z6855 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2531 49),(R Z4130 u86 86)⟩,⟨⟨Z556,(R (R (R Z5524 u39 39) u87 87) u103 103),Z556,Z556⟩,⟨(R u44 Z1838 44),(R (R Z7442 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u113 Z2928 113),Z4599⟩,⟨⟨Z936,(R Z5784 u120 120),Z936,Z936⟩,⟨(R u44 Z2151 44),Z7785,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3337,(R (R (R Z4830 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5105 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1409,Z6512,Z1409,Z1409⟩,(R u109 Z2360 109),Z3873⟩,⟨⟨Z459,Z5293,Z459,Z459⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z7026 u64 64),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,(R u49 Z2590 49),Z4183⟩,⟨⟨(R u44 Z580 44),(R (R Z5568 u87 87) u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u109 Z1905 109),(R (R Z7463 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2998 u124 124),Z4651⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R (R Z5824 u39 39) u103 103) u120 120),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z2188 u108 108),(R Z7852 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3455,(R (R (R (R Z4879 u39 39) u72 72) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4956 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1170 u24 24),Z6012,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u60 (R u44 Z2250 44) 60),Z3536⟩,⟨⟨(R u84 Z187 84),(R (R Z5166 u39 39) u103 103),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u29 Z1477 29),Z6726,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2475,(R (R Z3996 u72 72) u87 87)⟩,⟨⟨Z503,(R Z5441 u86 86),Z503,Z503⟩,⟨Z1761,(R (R Z7199 u16 16) u80 80),Z1761,Z1761⟩,Z2731,(R (R (R Z4390 u39 39) u87 87) u103 103)⟩,⟨⟨Z715,(R Z5639 u120 120),Z715,Z715⟩,⟨Z1969,(R Z7622 u64 64),Z1969,Z1969⟩,(R u60 (R u44 Z3068 44) 60),(R (R Z4754 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5024,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1336,(R (R Z6308 u16 16) u80 80),Z1336,Z1336⟩,(R u109 Z2315 109),Z3672⟩,⟨⟨Z291,(R Z5217 u86 86),Z291,Z291⟩,⟨(R u29 Z1506 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2513 113),Z4055⟩,⟨⟨Z541,(R (R (R Z5482 u39 39) u86 86) u103 103),Z541,Z541⟩,⟨Z1822,(R (R Z7414 u16 16) u80 80),Z1822,Z1822⟩,(R (R (R Z2835 u87 87) u120 120) u127 127),Z4555⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5759,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7736,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4800 u72 72) u86 86)⟩⟩,⟨⟨⟨Z88,Z5064,Z88,Z88⟩,⟨Z1369,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1369,Z1369⟩,(R u45 Z2332 45),Z3764⟩,⟨⟨Z360,Z5272,Z360,Z360⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6869,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2551 113),Z4152⟩,⟨⟨Z560,(R (R (R Z5543 u39 39) u87 87) u103 103),Z560,Z560⟩,⟨Z1850,(R (R Z7447 u16 16) u80 80),Z1850,Z1850⟩,Z2946,(R (R Z4623 u39 39) u103 103)⟩,⟨⟨(R u84 Z971 84),(R (R Z5794 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z2170,Z7803,Z2170,Z2170⟩,Z3357,(R Z4859 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5117,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u60 Z1417 60),Z6528,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2364 109),Z3878⟩,⟨⟨Z476,(R Z5299 u120 120),Z476,Z476⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7074 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2604 113),Z4203⟩,⟨⟨(R Z612 u80 80),(R (R Z5577 u87 87) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1924,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1924,Z1924⟩,(R u60 Z3009 60),(R Z4660 u120 120)⟩,⟨⟨(R u84 Z1039 84),(R (R (R Z5833 u39 39) u103 103) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u44 Z2199 44),Z3462,(R Z4887 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4970 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1281 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u60 (R u44 Z2256 44) 60),Z3564⟩,⟨⟨(R u65 Z226 65),Z5176,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1486 93),Z6759,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2485 u80 80),(R (R (R Z4019 u39 39) u72 72) u103 103)⟩,⟨⟨Z507,(R (R (R Z5465 u39 39) u86 86) u103 103),Z507,Z507⟩,⟨(R Z1788 u39 39),Z7278,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2749,(R (R Z4406 u87 87) u120 120)⟩,⟨⟨Z722,(R (R Z5681 u39 39) u103 103),Z722,Z722⟩,⟨Z1975,Z7710,Z1975,Z1975⟩,(R u109 (R u93 Z3151 93) 109),(R Z4761 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5031 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1345,(R (R Z6316 u16 16) u80 80),Z1345,Z1345⟩,(R u109 Z2319 109),Z3719⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z5228 u87 87),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u29 Z1510 29),Z6840,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2517 113),(R (R Z4092 u39 39) u103 103)⟩,⟨⟨Z545,(R Z5489 u86 86),Z545,Z545⟩,⟨Z1828,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1828,Z1828⟩,Z2843,Z4567⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5766 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z2110 109),Z7742,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u96 Z3306 96),(R (R Z4806 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5069 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1380,Z6366,Z1380,Z1380⟩,(R u45 Z2336 45),Z3827⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5278,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1591 93),(R Z6883 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2555 113),(R (R Z4160 u39 39) u103 103)⟩,⟨⟨Z564,(R (R Z5555 u87 87) u120 120),Z564,Z564⟩,⟨Z1860,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1860,Z1860⟩,Z2965,(R (R Z4631 u39 39) u103 103)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R Z5803 u120 120),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z2180,Z7833,Z2180,Z2180⟩,Z3397,(R Z4866 u72 72)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5131,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1442,Z6548,Z1442,Z1442⟩,(R u63 (R u45 Z2385 45) 63),Z3882⟩,⟨⟨Z488,(R (R Z5419 u86 86) u87 87),Z488,Z488⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7080 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2615 113),(R (R Z4224 u39 39) u103 103)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5610,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1943,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1943,Z1943⟩,(R (R Z3046 u124 124) u127 127),(R Z4696 u120 120)⟩,⟨⟨Z1102,(R Z5853 u120 120),Z1102,Z1102⟩,Z2231,Z3488,(R Z4906 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4981,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1293 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u60 (R u44 Z2261 44) 60),Z3591⟩,⟨⟨(R u65 Z239 65),Z5185,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1492 93),(R Z6778 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2505 49),(R Z4027 u72 72)⟩,⟨⟨Z511,(R (R Z5469 u86 86) u120 120),Z511,Z511⟩,⟨(R Z1812 u103 103),(R (R Z7303 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2777,Z4447⟩,⟨⟨(R Z747 u16 16),Z5691,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2044,Z7723,Z2044,Z2044⟩,(R (R Z3181 u61 61) u64 64),(R (R Z4770 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5037,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1353,(R (R Z6334 u16 16) u80 80),Z1353,Z1353⟩,(R u109 Z2323 109),Z3738⟩,⟨⟨(R Z323 u39 39),Z5240,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1532 93),(R Z6847 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2526 49),Z4115⟩,⟨⟨Z550,(R Z5501 u86 86),Z550,Z550⟩,⟨(R u44 Z1833 44),(R (R Z7438 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R Z2866 u24 24) u64 64),(R (R Z4591 u39 39) u103 103)⟩,⟨⟨(R Z906 u20 20),Z5774,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 Z2122 109),(R Z7758 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3320,(R (R (R (R Z4818 u39 39) u72 72) u87 87) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5093 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1402,Z6396,Z1402,Z1402⟩,(R u109 Z2356 109),Z3854⟩,⟨⟨(R u65 Z441 65),(R (R Z5286 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z6941 u16 16) u80 80),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,Z2574,(R Z4174 u120 120)⟩,⟨⟨(R u44 Z569 44),(R (R (R (R Z5562 u39 39) u87 87) u103 103) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1868 u108 108),(R (R Z7457 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z2993 u124 124),(R (R (R Z4636 u39 39) u103 103) u120 120)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R Z5818 u39 39) u103 103),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z2184 u108 108),(R Z7842 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3427,(R Z4874 u72 72)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5150,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u96 (R u84 Z1450 84) 96),Z6592,(R u96 (R u84 Z1450 84) 96),(R u96 (R u84 Z1450 84) 96)⟩,(R u63 (R u45 Z2398 45) 63),Z3886⟩,⟨⟨Z495,(R (R Z5425 u86 86) u87 87),Z495,Z495⟩,⟨Z1749,(R Z7151 u64 64),Z1749,Z1749⟩,(R u60 Z2645 60),(R Z4238 u120 120)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5621 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1951,(R (R Z7484 u16 16) u80 80),Z1951,Z1951⟩,(R u60 Z3054 60),(R (R Z4737 u72 72) u87 87)⟩,⟨⟨(R Z1118 u24 24),(R (R Z5972 u16 16) u80 80),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R Z2236 u108 108),Z3500,(R Z4917 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4932,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1165,Z5996,Z1165,Z1165⟩,(R u60 (R u44 Z2245 44) 60),Z3528⟩,⟨⟨(R u84 Z181 84),(R Z5161 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u29 Z1471 29),Z6676,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u44 Z2446 44),(R Z3983 u72 72)⟩,⟨⟨Z500,(R (R (R Z5435 u39 39) u86 86) u103 103),Z500,Z500⟩,⟨Z1756,(R Z7187 u64 64),Z1756,Z1756⟩,(R u113 Z2713 113),(R Z4336 u86 86)⟩,⟨⟨(R Z693 u16 16),Z5632,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1963,(R Z7556 u64 64),Z1963,Z1963⟩,(R u60 (R u44 Z3062 44) 60),(R Z4744 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5015,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1321,(R (R Z6296 u16 16) u80 80),Z1321,Z1321⟩,(R (R u45 Z2312 45) u61 61),Z3642⟩,⟨⟨Z263,(R (R (R Z5214 u39 39) u86 86) u103 103),Z263,Z263⟩,⟨(R u93 Z1499 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2510 113),(R Z4043 u72 72)⟩,⟨⟨Z531,(R (R Z5477 u86 86) u120 120),Z531,Z531⟩,⟨Z1818,(R (R Z7403 u16 16) u80 80),Z1818,Z1818⟩,(R (R Z2786 u86 86) u120 120),Z4491⟩,⟨⟨(R Z773 u80 80),(R (R Z5753 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z2049,(R Z7732 u64 64),Z2049,Z2049⟩,Z3207,(R (R Z4780 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5052 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1359,(R (R Z6342 u16 16) u80 80),Z1359,Z1359⟩,Z2329,Z3759⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),(R (R Z5269 u39 39) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103)⟩,⟨(R u29 Z1565 29),Z6857,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2532 49),(R Z4134 u87 87)⟩,⟨⟨Z557,(R Z5526 u87 87),Z557,Z557⟩,⟨Z1845,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1845,Z1845⟩,(R u113 Z2933 113),Z4603⟩,⟨⟨(R Z959 u20 20),(R (R Z5789 u39 39) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u44 Z2152 44),(R Z7786 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3339,(R Z4831 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5107 u39 39) u87 87) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1410,Z6516,Z1410,Z1410⟩,(R u109 Z2361 109),Z3874⟩,⟨⟨Z471,(R Z5294 u120 120),Z471,Z471⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7032,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2591 49),Z4184⟩,⟨⟨(R u44 Z581 44),(R Z5570 u87 87),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u109 Z1906 109),(R (R Z7464 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2999,Z4655⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5826 u39 39) u103 103),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,Z2189,Z3456,(R (R (R Z4881 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4957 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1172 u24 24),Z6020,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u44 Z2251 44),Z3538⟩,⟨⟨(R Z189 u72 72),(R (R Z5167 u39 39) u103 103),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6733 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R Z2482 u108 108),(R Z4011 u72 72)⟩,⟨⟨Z504,(R Z5448 u86 86),Z504,Z504⟩,⟨Z1762,(R (R Z7200 u16 16) u80 80),Z1762,Z1762⟩,Z2734,(R (R (R Z4391 u39 39) u87 87) u103 103)⟩,⟨⟨(R Z718 u80 80),(R Z5648 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1971,Z7706,Z1971,Z1971⟩,(R u60 (R u44 Z3072 44) 60),(R Z4755 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5025 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1337,(R (R Z6310 u16 16) u80 80),Z1337,Z1337⟩,(R u109 Z2316 109),Z3675⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5218 u86 86) u120 120),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u29 Z1507 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2514 113),Z4083⟩,⟨⟨Z542,(R (R (R Z5483 u39 39) u86 86) u103 103),Z542,Z542⟩,⟨(R u44 Z1823 44),(R (R Z7415 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R (R Z4559 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5762 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7737,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4803 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5065 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1374,Z6352,Z1374,Z1374⟩,(R u45 Z2333 45),Z3765⟩,⟨⟨Z366,(R Z5273 u120 120),Z366,Z366⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6873 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2552 113),Z4155⟩,⟨⟨Z561,(R (R Z5547 u87 87) u120 120),Z561,Z561⟩,⟨Z1851,(R (R Z7448 u16 16) u80 80),Z1851,Z1851⟩,(R u60 Z2958 60),(R (R Z4624 u39 39) u103 103)⟩,⟨⟨(R Z988 u87 87),Z5796,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2171,Z7805,Z2171,Z2171⟩,Z3385,(R (R (R Z4860 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5118,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u60 Z1423 60),Z6534,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2365 109),Z3879⟩,⟨⟨Z478,(R Z5303 u120 120),Z478,Z478⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7076 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2605 113),Z4215⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5579 u87 87),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1936,(R (R Z7474 u16 16) u80 80),Z1936,Z1936⟩,(R u63 Z3018 63),(R Z4679 u120 120)⟩,⟨⟨(R u29 Z1044 29),(R Z5839 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2215,Z3464,(R (R Z4894 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4971 u39 39) u87 87) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1286 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u44 Z2257 44),Z3566⟩,⟨⟨(R u65 Z227 65),Z5178,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1488 93),(R Z6763 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2486 u80 80) u108 108),(R (R (R Z4020 u39 39) u72 72) u103 103)⟩,⟨⟨Z508,(R Z5466 u86 86),Z508,Z508⟩,⟨Z1789,(R (R Z7294 u16 16) u80 80),Z1789,Z1789⟩,Z2750,Z4436⟩,⟨⟨Z724,(R (R Z5682 u39 39) u103 103),Z724,Z724⟩,⟨Z2030,Z7720,Z2030,Z2030⟩,Z3158,(R (R Z4764 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5032 u39 39) u103 103) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1349,(R (R Z6328 u16 16) u80 80),Z1349,Z1349⟩,(R u109 Z2320 109),Z3733⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z5229 u87 87),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6842,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R u113 Z2518 113),Z4095⟩,⟨⟨Z546,(R Z5494 u86 86),Z546,Z546⟩,⟨(R u44 Z1829 44),(R (R Z7434 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R Z2862 u24 24) u64 64),(R Z4573 u120 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5768,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z2115 109),(R Z7747 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z4808 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5071,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1383,Z6368,Z1383,Z1383⟩,(R u45 Z2337 45),Z3829⟩,⟨⟨(R u1 Z408 1),(R Z5281 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R u88 Z1637 88) 96),Z6912,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,(R u113 Z2556 113),Z4164⟩,⟨⟨Z565,(R (R (R Z5559 u39 39) u87 87) u103 103),Z565,Z565⟩,⟨Z1863,(R (R Z7453 u16 16) u80 80),Z1863,Z1863⟩,Z2979,(R (R Z4632 u39 39) u103 103)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z5805,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z2181,Z7834,Z2181,Z2181⟩,Z3417,(R (R (R Z4868 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨Z163,Z5133,Z163,Z163⟩,⟨(R u96 (R u84 Z1444 84) 96),Z6552,(R u96 (R u84 Z1444 84) 96),(R u96 (R u84 Z1444 84) 96)⟩,(R u45 Z2386 45),Z3883⟩,⟨⟨Z489,(R (R Z5421 u86 86) u87 87),Z489,Z489⟩,⟨Z1712,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1712,Z1712⟩,(R u113 Z2616 113),Z4227⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5611,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1945,(R (R Z7480 u16 16) u80 80),Z1945,Z1945⟩,(R (R Z3047 u124 124) u127 127),(R Z4715 u120 120)⟩,⟨⟨Z1114,(R Z5858 u120 120),Z1114,Z1114⟩,Z2232,Z3489,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4983 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1304,Z6116,Z1304,Z1304⟩,(R u60 (R u44 Z2262 44) 60),Z3596⟩,⟨⟨Z244,(R Z5188 u120 120),Z244,Z244⟩,⟨(R u93 Z1493 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2506 113),(R Z4032 u72 72)⟩,⟨⟨Z512,(R Z5471 u86 86),Z512,Z512⟩,⟨(R Z1813 u103 103),(R (R Z7305 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2781 u120 120),Z4452⟩,⟨⟨(R Z748 u16 16),Z5693,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2045,Z7724,Z2045,Z2045⟩,(R (R Z3182 u61 61) u64 64),(R Z4774 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5038 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1354,(R (R Z6336 u16 16) u80 80),Z1354,Z1354⟩,(R u109 Z2324 109),Z3739⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z5245,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u93 Z1533 93),Z6848,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2528 49),Z4122⟩,⟨⟨Z551,(R (R Z5504 u86 86) u120 120),Z551,Z551⟩,⟨Z1834,(R (R Z7439 u16 16) u80 80),Z1834,Z1834⟩,(R Z2916 u61 61),(R (R Z4592 u39 39) u103 103)⟩,⟨⟨(R Z907 u20 20),(R Z5775 u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2133,Z7770,Z2133,Z2133⟩,Z3321,(R (R Z4819 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5094 u39 39) u86 86) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1406,Z6416,Z1406,Z1406⟩,(R u109 Z2357 109),Z3861⟩,⟨⟨(R u65 Z446 65),(R (R Z5287 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1645 96),(R (R Z6944 u16 16) u80 80),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2579 49),(R Z4175 u120 120)⟩,⟨⟨(R u44 Z574 44),(R (R (R Z5564 u39 39) u87 87) u103 103),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1869 u108 108),(R (R Z7459 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2994 u124 124),(R (R Z4642 u39 39) u103 103)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R (R Z5819 u39 39) u103 103) u120 120),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R Z2185 u108 108),Z7843,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3451,(R (R (R Z4876 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z5153 u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u96 Z1451 96),Z6656,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u109 Z2409 109),(R Z3975 u72 72)⟩,⟨⟨Z496,(R (R Z5426 u86 86) u87 87),Z496,Z496⟩,⟨Z1751,Z7160,Z1751,Z1751⟩,(R u84 Z2664 84),Z4247⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5623,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1954,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1954,Z1954⟩,(R u60 (R u44 Z3055 44) 60),(R Z4738 u72 72)⟩,⟨⟨(R Z1119 u24 24),Z5980,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R Z2237 u108 108),Z3501,Z4927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4933 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1167,Z6006,Z1167,Z1167⟩,(R u44 Z2246 44),Z3531⟩,⟨⟨Z182,Z5163,Z182,Z182⟩,⟨(R u29 Z1473 29),Z6696,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2459 u16 16) u64 64),(R Z3984 u72 72)⟩,⟨⟨Z501,(R Z5436 u86 86),Z501,Z501⟩,⟨Z1759,(R (R Z7191 u16 16) u80 80),Z1759,Z1759⟩,(R u113 Z2714 113),(R (R Z4356 u86 86) u120 120)⟩,⟨⟨(R Z694 u16 16),(R Z5634 u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1966,Z7557,Z1966,Z1966⟩,(R u60 (R u44 Z3066 44) 60),(R Z4751 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5019,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1322,(R (R Z6298 u16 16) u80 80),Z1322,Z1322⟩,(R u109 Z2313 109),Z3649⟩,⟨⟨Z267,(R Z5215 u86 86),Z267,Z267⟩,⟨Z1500,(R (R Z6788 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2511 113),(R Z4044 u72 72)⟩,⟨⟨Z536,(R Z5479 u86 86),Z536,Z536⟩,⟨(R u44 Z1820 44),(R (R Z7409 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u63 Z2796 63),Z4492⟩,⟨⟨(R Z774 u80 80),Z5754,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z2050,Z7733,Z2050,Z2050⟩,Z3208,(R Z4782 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5058 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,(R (R Z6344 u16 16) u80 80),Z1360,Z1360⟩,(R u45 Z2330 45),Z3761⟩,⟨⟨Z354,Z5270,Z354,Z354⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6858,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2549 113),(R Z4136 u87 87)⟩,⟨⟨Z558,(R Z5527 u87 87),Z558,Z558⟩,⟨Z1847,(R (R Z7444 u16 16) u80 80),Z1847,Z1847⟩,(R u113 Z2934 113),(R Z4608 u120 120)⟩,⟨⟨(R Z960 u20 20),(R (R Z5791 u39 39) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2156,Z7787,Z2156,Z2156⟩,Z3351,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5110 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1411,Z6520,Z1411,Z1411⟩,(R u109 Z2362 109),Z3875⟩,⟨⟨Z472,Z5296,Z472,Z472⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7053 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2602 113),(R Z4194 u86 86)⟩,⟨⟨(R u44 Z585 44),(R Z5572 u87 87),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u109 Z1917 109),(R (R Z7465 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u63 (R u60 Z3005 60) 63),Z4656⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,(R u44 Z2197 44),Z3458,(R Z4884 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4958 u39 39) u86 86) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1254,Z6024,Z1254,Z1254⟩,(R u60 (R u44 Z2252 44) 60),Z3540⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5168 u39 39) u103 103) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1484 93),Z6743,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2483 u80 80) u108 108),(R Z4015 u72 72)⟩,⟨⟨Z505,(R Z5449 u86 86),Z505,Z505⟩,⟨Z1763,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1763,Z1763⟩,Z2744,(R (R (R Z4392 u39 39) u87 87) u103 103)⟩,⟨⟨(R Z720 u80 80),(R (R Z5664 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1972,Z7707,Z1972,Z1972⟩,(R u109 (R u93 Z3141 93) 109),(R Z4758 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5029 u39 39) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1341,(R (R Z6312 u16 16) u80 80),Z1341,Z1341⟩,(R u109 Z2317 109),Z3677⟩,⟨⟨(R Z295 u72 72),(R Z5220 u86 86),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1508 29),Z6813,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2515 113),Z4087⟩,⟨⟨Z543,(R (R (R (R Z5484 u39 39) u86 86) u103 103) u120 120),Z543,Z543⟩,⟨(R u44 Z1826 44),(R (R Z7417 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R (R Z4560 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5763 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z7739,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4804 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5066,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1375,Z6360,Z1375,Z1375⟩,(R u45 Z2334 45),Z3823⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5275,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6874,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,(R u113 Z2553 113),Z4156⟩,⟨⟨Z562,(R (R (R Z5551 u39 39) u87 87) u103 103),Z562,Z562⟩,⟨Z1856,(R (R Z7450 u16 16) u80 80),Z1856,Z1856⟩,(R u60 Z2959 60),(R (R Z4627 u39 39) u103 103)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z5800,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z2172,Z7806,Z2172,Z2172⟩,Z3393,(R Z4861 u72 72)⟩⟩,⟨⟨⟨Z141,Z5120,Z141,Z141⟩,⟨(R u60 Z1429 60),Z6536,(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2382,Z3880⟩,⟨⟨Z483,Z5305,Z483,Z483⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7077 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2612 113),Z4219⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5608,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1937,(R (R Z7476 u16 16) u80 80),Z1937,Z1937⟩,Z3041,Z4687⟩,⟨⟨(R u93 Z1088 93),(R Z5843 u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2229,Z3465,(R Z4896 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4973 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1287 93),Z6084,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u60 (R u44 Z2258 44) 60),Z3575⟩,⟨⟨(R u65 Z232 65),(R Z5179 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1489 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2487 u80 80) u108 108),(R Z4023 u72 72)⟩,⟨⟨Z509,(R Z5467 u86 86),Z509,Z509⟩,⟨Z1799,(R (R Z7296 u16 16) u80 80),Z1799,Z1799⟩,Z2754,(R (R Z4439 u39 39) u103 103)⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5683 u39 39) u103 103) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z2042,Z7721,Z2042,Z2042⟩,(R (R Z3179 u61 61) u64 64),(R Z4766 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5034 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1350,(R (R Z6330 u16 16) u80 80),Z1350,Z1350⟩,(R u109 Z2321 109),Z3735⟩,⟨⟨Z300,(R Z5230 u87 87),Z300,Z300⟩,⟨(R u96 (R u93 Z1529 93) 96),Z6843,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,(R u113 Z2519 113),Z4099⟩,⟨⟨Z547,(R (R Z5495 u86 86) u120 120),Z547,Z547⟩,⟨Z1831,(R (R Z7435 u16 16) u80 80),Z1831,Z1831⟩,(R (R Z2864 u24 24) u64 64),Z4583⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5770 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z2116 109),Z7754,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3318,(R (R (R Z4809 u72 72) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5088 u86 86) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1396,Z6388,Z1396,Z1396⟩,(R u45 Z2338 45),Z3830⟩,⟨⟨(R u65 Z434 65),Z5283,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1639 96),(R (R Z6936 u16 16) u80 80),(R u96 Z1639 96),(R u96 Z1639 96)⟩,(R u113 Z2557 113),Z4167⟩,⟨⟨Z567,(R (R (R Z5560 u39 39) u87 87) u103 103),Z567,Z567⟩,⟨(R Z1865 u108 108),(R (R Z7455 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2991,(R (R (R Z4634 u39 39) u103 103) u120 120)⟩,⟨⟨(R u84 Z1024 84),(R Z5807 u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2182,Z7840,Z2182,Z2182⟩,Z3424,(R Z4871 u72 72)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5148,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u96 Z1445 96),Z6578,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u63 (R u45 Z2394 45) 63),Z3884⟩,⟨⟨Z491,(R (R (R (R Z5423 u39 39) u86 86) u87 87) u103 103),Z491,Z491⟩,⟨Z1735,Z7122,Z1735,Z1735⟩,(R u113 Z2617 113),Z4234⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5613 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1946,(R (R Z7481 u16 16) u80 80),Z1946,Z1946⟩,(R (R Z3048 u124 124) u127 127),(R Z4733 u72 72)⟩,⟨⟨(R Z1116 u24 24),(R Z5864 u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2234,Z3495,Z4912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4998 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1307,(R (R Z6176 u16 16) u80 80),Z1307,Z1307⟩,(R u45 Z2297 45),Z3620⟩,⟨⟨Z247,(R Z5209 u86 86),Z247,Z247⟩,⟨(R u93 Z1494 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2507 113),(R (R Z4034 u72 72) u120 120)⟩,⟨⟨Z518,(R (R (R Z5473 u39 39) u86 86) u103 103),Z518,Z518⟩,⟨(R Z1814 u103 103),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2782 u86 86) u120 120),Z4474⟩,⟨⟨Z768,(R Z5694 u120 120),Z768,Z768⟩,⟨Z2046,(R Z7729 u64 64),Z2046,Z2046⟩,(R Z3183 u61 61),(R Z4775 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5043 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1355,(R (R Z6338 u16 16) u80 80),Z1355,Z1355⟩,(R u109 Z2325 109),Z3741⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5252,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1536 93),Z6850,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2529 49),Z4123⟩,⟨⟨Z554,(R (R (R Z5513 u39 39) u87 87) u103 103),Z554,Z554⟩,⟨(R u44 Z1835 44),(R (R Z7440 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u113 Z2921 113),Z4595⟩,⟨⟨(R u84 Z923 84),Z5777,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z2136,(R Z7775 u64 64),Z2136,Z2136⟩,Z3323,(R Z4828 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5097 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1407,Z6440,Z1407,Z1407⟩,(R u109 Z2358 109),Z3866⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5288 u39 39) u103 103) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,(R u49 Z2588 49),(R Z4176 u120 120)⟩,⟨⟨(R u44 Z575 44),(R Z5566 u87 87),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1870 u108 108),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2995 u124 124),(R (R Z4643 u39 39) u103 103)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5821 u39 39) u103 103),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R Z2186 u108 108),(R Z7845 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3452,(R (R (R Z4877 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5157 u39 39) u103 103),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1453 84),Z6664,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2412 109),(R Z3979 u72 72)⟩,⟨⟨Z497,(R (R (R Z5427 u86 86) u87 87) u120 120),Z497,Z497⟩,⟨Z1752,Z7167,Z1752,Z1752⟩,(R u84 Z2670 84),(R (R Z4313 u86 86) u87 87)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5626 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1957,(R (R Z7486 u16 16) u80 80),Z1957,Z1957⟩,(R u60 Z3056 60),(R Z4741 u72 72)⟩,⟨⟨Z1120,Z5988,Z1120,Z1120⟩,(R Z2238 u108 108),Z3503,Z4928⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18306 ok18306)
