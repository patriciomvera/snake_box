import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s24725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369915805712) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 100067638165556) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399365) (lf 7305577262904345001996) (lf 14027399365) (lf 14027399365)) (lf 909419)) (node (node (lf 22541129293831) (lf 13087801408) (lf 22541129293831) (lf 22541129293831)) (node (lf 1417261) (lf 8264961099116549947444) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 114359141859348) (lf 14295916741) (lf 14295916741)) (lf 17248985321)) (node (node (lf 9346855575561) (lf 1008923977362178134) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 85222217744406) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241755165) (lf 1107993268392067104) (lf 6241755165) (lf 6241755165)) (lf 3522833)) (node (node (lf 18143619768341) (lf 8265006119719660945432) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292335) (lf 1107993270875504708) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 114362497417272) (lf 6778560549) (lf 6778560549)) (lf 3440973))) (node (node (node (lf 1335435) (lf 10939990040) (lf 1335435) (lf 1335435)) (node (lf 100616656707719) (lf 112163071557696) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679437) (lf 675618011578810382) (lf 1679437) (lf 1679437)) (lf 16577880243)) (node (node (lf 110512261243017) (lf 16912449603) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062946280693858444) (lf 9298113881832055013440) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16577650899) (lf 140747554947094) (lf 16577650899) (lf 16577650899)) (lf 140754468896988)) (node (node (lf 29139004465171) (lf 12885426192) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107986125593821334) (lf 127553751547936) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843423) (lf 140753058463776) (lf 1843423) (lf 1843423)) (lf 3178789)) (node (node (lf 10268893321) (lf 123155772080156) (lf 10268893321) (lf 10268893321)) (node (lf 565315) (lf 1099008061853302892) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 9076861042636729712710) (lf 7986864231) (lf 7986864231)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 1008913529116033048) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 138553498501216) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132676) (lf 1071953477867782158) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443547861)) (node (node (lf 42332338626571) (lf 1008913530458210348) (lf 42332338626571) (lf 42332338626571)) (node (lf 131404458745999) (lf 96767426232328) (lf 131404458745999) (lf 131404458745999)) (node (lf 1745097) (lf 891802890870751264) (lf 1745097) (lf 1745097)) (lf 2105537)) (node (node (lf 117108525703317) (lf 918839882200645648) (lf 117108525703317) (lf 117108525703317)) (node (lf 499755) (lf 140748495478820) (lf 499755) (lf 499755)) (node (lf 1153045214564942032) (lf 936857585150640164) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359023)) (node (node (lf 990878240020267148) (lf 7822338307344378200092) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172896167502018) (lf 675614713043927048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047028777) (lf 3260777))) (node (node (node (lf 2617368583) (lf 1134996726765027356) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 7896026213243641315372) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027423944) (lf 738671705165398036) (lf 14027423944) (lf 14027423944)) (lf 16577880247)) (node (node (lf 774704907278172292) (lf 918839882200670272) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308936883) (lf 891797947766325260) (lf 16308936883) (lf 16308936883)) (node (lf 1827027) (lf 108863462883360) (lf 1827027) (lf 1827027)) (lf 3482023)) (node (node (lf 47832446984199) (lf 138548666662936) (lf 47832446984199) (lf 47832446984199)) (node (lf 4362575917) (lf 130853696135278) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 9003074048749571244070) (lf 1892515) (lf 1892515)) (lf 3506497)) (node (node (lf 352291) (lf 100067101294636) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 792724803009429512) (lf 57729259987013) (lf 57729259987013)) (lf 8389500973) (lf 3449251)))) (node (node (node (node (lf 548871) (lf 100066497314832) (lf 548871) (lf 548871)) (node (lf 8412526040113757855906) (lf 116560312827956) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490495625) (lf 76969572302860) (lf 13490495625) (lf 13490495625)) (lf 16040911023)) (node (node (lf 40134926016521) (lf 13691805772) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068532865973856059428) (lf 9298077846437966217268) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16443416773) (lf 140751448211476) (lf 16443416773) (lf 16443416773)) (lf 140753999134952)) (node (node (lf 1224996691971784716) (lf 864774695634010128) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1098977826827436180) (lf 891797948437413910) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101304989) (lf 1062958370958917664) (lf 15101304989) (lf 15101304989)) (lf 3211543)) (node (node (lf 31338296188951) (lf 9298077831044803428376) (lf 31338296188951) (lf 31338296188951)) (node (lf 11806208975238779568160) (lf 1107994370387132486) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 1108015258624950328) (lf 16443613413) (lf 16443613413)) (lf 3359055))) (node (node (node (lf 7158066364012550996100) (lf 878294296514854936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 138551351017536) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249052438445024641036) (lf 96766552965134) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 68727329415221)) (node (node (lf 7379454317793297612932) (lf 819747502097350696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049777679) (lf 9298113888429124780108) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430036119) (lf 1107982275423682582) (lf 14430036119) (lf 14430036119)) (lf 17249001695)) (node (node (lf 46732801155093) (lf 14362001424) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 17181138976) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585320401457348640) (lf 140753461166112) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3326245)) (node (node (lf 237595) (lf 8264898035527627112476) (lf 237595) (lf 237595)) (node (lf 1614019) (lf 1108016360619688046) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 140753998839926) (lf 6912794663) (lf 6912794663)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 13087506460) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 7379517376979811090472) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854107422429315212) (lf 1153029266276384782) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664330421)) (node (node (lf 42334217707533) (lf 819754099167117364) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 1044920334828765192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843353) (lf 140748494503968) (lf 1843353) (lf 1843353)) (lf 17248821441)) (node (node (lf 117108525670533) (lf 8264843990133075312664) (lf 117108525670533) (lf 117108525670533)) (node (lf 516139) (lf 1044926383417786406) (lf 516139) (lf 516139)) (node (lf 942183) (lf 1098992669294493732) (lf 942183) (lf 942183)) (lf 3424565)) (node (node (lf 18143888220177) (lf 9298113862040845713436) (lf 18143888220177) (lf 18143888220177)) (node (lf 8412670172895966150788) (lf 747672307484590088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241449) (lf 3408241))) (node (node (node (lf 9597689991) (lf 11544059948) (lf 9597689991) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 8265006130714777223212) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5839167571) (lf 891794094777696276) (lf 5839167571) (lf 5839167571)) (lf 16577781943)) (node (node (lf 7527046286980775231620) (lf 1008911876090257472) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 1062934733606715404) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728667) (lf 134152230699040) (lf 1728667) (lf 1728667)) (lf 3211529)) (node (node (lf 100615582834835) (lf 6641602569237720039448) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074909) (lf 17181311131) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 135251742343224) (lf 1990851) (lf 1990851)) (lf 3195205)) (node (node (lf 1466531) (lf 116559775957036) (lf 1466531) (lf 1466531)) (node (lf 1477220814650114056) (lf 114358336552968) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 139104127639725) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 112155286855696) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 1098955282677235724) (lf 128107132035209) (lf 128107132035209)) (lf 24696963176)) (node (node (lf 79791760605864921497911300) (lf 14362632278) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 9298077847537477845046) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 96767089836054) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020088513050675347516)) (node (node (lf 1543675923) (lf 810733698323546128) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 1107970730551590934) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353229) (lf 140750776483872) (lf 16980353229) (lf 16980353229)) (lf 3424537)) (node (node (lf 31337759285257) (lf 94568469331996) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187619047669792) (lf 130855843618926) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16443547813) (lf 9076689904751377694788) (lf 16443547813) (lf 16443547813)) (lf 3424597))) (node (node (node (lf 2483101701) (lf 810737553325326360) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 117661435084876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082885) (lf 1044913185855111182) (lf 114912724082885) (lf 114912724082885)) (lf 13724904574675183108148)) (node (node (lf 1006739467) (lf 1008913530189774888) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510375) (lf 11812429947) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430150857) (lf 936857584211116054) (lf 14430150857) (lf 14430150857)) (lf 140753999085758)) (node (node (lf 83417800140907063963435012) (lf 810742494416699408) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542185) (lf 882795697320525860) (lf 35737953542185) (lf 35737953542185)) (node (lf 193520556802080) (lf 792724804888477732) (lf 193520556802080) (lf 193520556802080)) (lf 3309863)) (node (node (lf 1286173) (lf 7822230220953321111580) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 666607513789169672) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1153056760375722092) (lf 15638257831) (lf 15638257831)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 810737553593761820) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824421) (lf 8265042157312772997160) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449862215) (lf 140751448162318) (lf 7449862215) (lf 7449862215)) (lf 65427854778423)) (node (node (lf 81000834017446539126980612) (lf 954870335466537012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766697) (lf 698139315498287116) (lf 106114751766697) (lf 106114751766697)) (node (lf 778323) (lf 891803990382395424) (lf 778323) (lf 778323)) (lf 3219847)) (node (node (lf 7822122132367603810436) (lf 98966247473176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564851) (lf 140748629696550) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 9076861023945032040484) (lf 1892581) (lf 1892581)) (lf 3359035)) (node (node (lf 53328528777233) (lf 100066832859176) (lf 53328528777233) (lf 53328528777233)) (node (lf 6912794631) (lf 891787497707929608) (lf 6912794631) (lf 6912794631)) (lf 15906726091) (lf 3277173))) (node (node (node (lf 10134610055) (lf 12080930868) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 8265096202707324796972) (lf 3154485291) (lf 3154485291)) (node (lf 64327135158341) (lf 1107966880112705556) (lf 64327135158341) (lf 64327135158341)) (lf 16577650871)) (node (node (lf 3154255887) (lf 1135017068199903304) (lf 3154255887) (lf 3154255887)) (node (lf 31339638464533) (lf 96767426281486) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321749) (lf 108856349229088) (lf 6510321749) (lf 6510321749)) (lf 3326217)) (node (node (lf 118209782145159) (lf 7084360455804573614104) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107741) (lf 127553751547960) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 140753059053672) (lf 7315726437) (lf 7315726437)) (lf 3342661)) (node (node (lf 88255274378863047984037892) (lf 98967723868206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 1044949471886901256) (lf 13490512069) (lf 13490512069)) (lf 130307497500845) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 123156241842192) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 117659958689846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614411) (lf 96766418944012) (lf 614411) (lf 614411)) (lf 16577896691)) (node (node (lf 92919001325703) (lf 15033720928) (lf 92919001325703) (lf 92919001325703)) (node (lf 792728653582860428) (lf 7896125303430559924288) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856248672326) (lf 114359275880470) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 141304224719085)) (node (node (lf 12013723795) (lf 11543085072) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 11812429856) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 135253889826848) (lf 1826911) (lf 1826911)) (lf 3440925)) (node (node (lf 10330428900450345598984) (lf 105563585773596) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 17181450430) (lf 1062977065811017832) (lf 17181450430) (lf 17181450430)) (node (lf 7449944167) (lf 9076861041537218084932) (lf 7449944167) (lf 7449944167)) (lf 3473751))) (node (node (node (lf 4630618117) (lf 918823944382414872) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 123159530176596) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323589) (lf 792723703900438542) (lf 130306155323589) (lf 130306155323589)) (lf 139104664576181)) (node (node (lf 13624254603) (lf 918828892922937388) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 698139315229851656) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101255833) (lf 9076861016248450646038) (lf 15101255833) (lf 15101255833)) (lf 2105597)) (node (node (lf 99516339626131) (lf 954862082686615568) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511025036863824265240) (lf 114360216150052) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305041) (lf 1044931881579905060) (lf 15101305041) (lf 15101305041)) (lf 3375405)) (node (node (lf 85837127663781805736280084) (lf 8264961085922410414108) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115943859833552900) (lf 7305577260705321746440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577781959) (lf 3309923))) (node (node (node (lf 1543577607) (lf 900809546141335580) (lf 1543577607) (lf 1543577607)) (node (lf 128104984289447) (lf 7084360466799689891884) (lf 128104984289447) (lf 128104984289447)) (node (lf 1504262754990112782) (lf 1153052356020912142) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 13798700558169410289718)) (node (node (lf 95118293049477) (lf 954870335600754742) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995944616) (lf 747682759690207244) (lf 105564995944616) (lf 105564995944616)) (node (lf 1827037) (lf 1107976775717404704) (lf 1827037) (lf 1827037)) (lf 3318163)) (node (node (lf 7822230220957885309060) (lf 112160387203096) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466523) (lf 13960085659) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 140749300875302) (lf 1876131) (lf 1876131)) (lf 3375425)) (node (node (lf 53330676293657) (lf 123156577386536) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035937878814244998) (lf 1107960283042938888) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1941613) (lf 3252619))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (node (lf 15772000427) (lf 8265042160611307880494) (lf 15772000427) (lf 15772000427)) (node (lf 64327135043605) (lf 9002758786880050085908) (lf 64327135043605) (lf 64327135043605)) (lf 2023669)) (node (node (lf 95667109314694) (lf 1008918473160097859) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593337364) (lf 85222083526676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241820749) (lf 17180327968) (lf 6241820749) (lf 6241820749)) (lf 3162383)) (node (node (lf 7896026202252887867526) (lf 7379517368183718068248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309039) (lf 114362363895876) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 140753998577782) (lf 7315693637) (lf 7315693637)) (lf 3293511)) (node (node (lf 95119098552453) (lf 116559910174766) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614601) (lf 9076861008551869251592) (lf 114912455614601) (lf 114912455614601)) (lf 1067481769849749676) (lf 107212584452112))))) (node (node (node (node (node (lf 155653) (lf 95668450738192) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 105565196386356) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035269) (lf 738667307118886924) (lf 128107132035269) (lf 128107132035269)) (lf 909415)) (node (node (lf 40133315338247) (lf 13423370312) (lf 40133315338247) (lf 40133315338247)) (node (lf 24741897609229) (lf 7527136372163099492404) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916693) (lf 7305793440084505690132) (lf 14295916693) (lf 14295916693)) (lf 2105589)) (node (node (lf 18143082831885) (lf 702645106632753168) (lf 18143082831885) (lf 18143082831885)) (node (lf 99517749035156) (lf 747682760361295894) (lf 99517749035156) (lf 99517749035156)) (node (lf 8389369885) (lf 140750642249760) (lf 8389369885) (lf 8389369885)) (lf 3277077)) (node (node (lf 13745439023113) (lf 9298023787849274884120) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564855) (lf 114362498113606) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 140750776483896) (lf 15906709733) (lf 15906709733)) (lf 3457357))) (node (node (node (lf 1597579) (lf 10201096216) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 116561118134336) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551710733) (lf 936831195394785294) (lf 59928551710733) (lf 59928551710733)) (lf 1108019665060905138)) (node (node (lf 756688309476966532) (lf 16913031292) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433647) (lf 8265105220901695832128) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 936838892513165334) (lf 14430134423) (lf 14430134423)) (lf 140754468831452)) (node (node (lf 46731190509587) (lf 13422362640) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220062870) (lf 129752774836256) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827031) (lf 1108015258624950304) (lf 1827031) (lf 1827031)) (lf 3195173)) (node (node (lf 10268876937) (lf 138548935098396) (lf 10268876937) (lf 10268876937)) (node (lf 581699) (lf 1108015258624950299) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 1108013065641574504) (lf 7449927719) (lf 7449927719)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 1134996726496591896) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 7379472340983537303592) (lf 57727112241161) (lf 57727112241161)) (node (lf 8117504253868195217548) (lf 140749300678670) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443547829)) (node (node (lf 15944059559941) (lf 864786796906020910) (lf 15944059559941) (lf 15944059559941)) (node (lf 7010555477762724118670) (lf 85221278416904) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1745049) (lf 114360215437344) (lf 1745049) (lf 1745049)) (lf 17248821441)) (node (node (lf 99516071190661) (lf 1008911876090232848) (lf 99516071190661) (lf 99516071190661)) (node (lf 499739) (lf 96768164585510) (lf 499739) (lf 499739)) (node (lf 843877) (lf 1044949473765949476) (lf 843877) (lf 843877)) (lf 3408175)) (node (node (lf 120956816408724) (lf 8265060165114212745244) (lf 120956816408724) (lf 120956816408724)) (node (lf 7822338331541218279556) (lf 675614714654539784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13282128667113555558440) (lf 3309929))) (node (node (node (lf 2617434119) (lf 11275624488) (lf 2617434119) (lf 2617434119)) (node (lf 128104984289417) (lf 8264961094718503436332) (lf 128104984289417) (lf 128104984289417)) (node (lf 15034097868) (lf 747678904554356756) (lf 15034097868) (lf 15034097868)) (lf 2023655)) (node (node (lf 918820095354028164) (lf 954868679756505152) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282388627) (lf 114359612309516) (lf 12282388627) (lf 12282388627)) (node (lf 1827019) (lf 13960085536) (lf 1827019) (lf 1827019)) (lf 3514795)) (node (node (lf 10256632912558071889926) (lf 6715371531134182948888) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4362575901) (lf 134152230699035) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 9076861025044543668262) (lf 1990891) (lf 1990891)) (lf 3522881)) (node (node (lf 1351843) (lf 105564659515436) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 96766150508552) (lf 40136939708425) (lf 40136939708425)) (lf 7315497005) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105564055535632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 117659824472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595131529) (lf 891789696731185164) (lf 128106595131529) (lf 128106595131529)) (lf 131407344877742)) (node (node (lf 40134926082057) (lf 14228414548) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865973856059404) (lf 7527136373262611120182) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14295802005) (lf 9076861015148939018260) (lf 14295802005) (lf 14295802005)) (lf 1024123)) (node (node (lf 1224996691971784712) (lf 10469212176) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134152566636692) (lf 1044920335768289302) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832804045) (lf 1071965570347876384) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 31337759301641) (lf 8265096191712208519192) (lf 31337759301641) (lf 31337759301641)) (node (lf 1441187619047702584) (lf 127557308735592) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 140753326932024) (lf 15906676933) (lf 15906676933)) (lf 3457359))) (node (node (node (lf 1089541) (lf 774708756306296856) (lf 1089541) (lf 1089541)) (node (lf 127005338427527) (lf 117661166649416) (lf 127005338427527) (lf 127005338427527)) (node (lf 12249124496039062568972) (lf 78069083930638) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 68727329300533)) (node (node (lf 900812294652502150) (lf 864783498371137576) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11142328842320922066958) (lf 8265105227498765598796) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16577650839) (lf 140749300744214) (lf 16577650839) (lf 16577650839)) (lf 17248936159)) (node (node (lf 29139004465157) (lf 15033171984) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953558569) (lf 747687708499165220) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585320401457348640) (lf 1108019656671526944) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3162407)) (node (node (lf 1286299) (lf 7379472334386467536924) (lf 1286299) (lf 1286299)) (node (lf 1630403) (lf 639585916024897544) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 9076861061328427384936) (lf 16040927463) (lf 16040927463)) (lf 3440993))) (node (node (node (lf 11074117765) (lf 756694358065217564) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 8264961092519480180776) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898083468) (lf 936857583674245134) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 134705544077493)) (node (node (lf 42334217805837) (lf 900818892459933748) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524526761) (lf 1062934733338279944) (lf 97318524526761) (lf 97318524526761)) (node (lf 1646745) (lf 96768163627040) (lf 1646745) (lf 1646745)) (lf 3162371)) (node (node (lf 117110136348821) (lf 92369177608216) (lf 117110136348821) (lf 117110136348821)) (node (lf 516123) (lf 1062940781927301158) (lf 516123) (lf 516123)) (node (lf 843843) (lf 1107999868549251108) (lf 843843) (lf 843843)) (lf 3178809)) (node (node (lf 35736342732825) (lf 94569274638376) (lf 35736342732825) (lf 35736342732825)) (node (lf 5839069255) (lf 96766150311944) (lf 5839069255) (lf 5839069255)) (lf 15638012073) (lf 3457393))) (node (node (node (lf 10134560903) (lf 13087637548) (lf 10134560903) (lf 10134560903)) (node (lf 1044928033423917192) (lf 9298023798844391161900) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309215443) (lf 114359141662740) (lf 16309215443) (lf 16309215443)) (lf 16577650871)) (node (node (lf 918828892453707908) (lf 1008913531800387648) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 1107970729880502284) (lf 1482805) (lf 1482805)) (node (lf 1663131) (lf 135251742343200) (lf 1663131) (lf 1663131)) (lf 3227913)) (node (node (lf 100615582834823) (lf 7895981166252251250712) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389107765) (lf 107762541953080) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 17181311032) (lf 1990819) (lf 1990819)) (lf 3227973)) (node (node (lf 1351717) (lf 117659287601196) (lf 1351717) (lf 1351717)) (node (lf 12101532526851584983048) (lf 936856483759947784) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 130307900154029) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 112163272884240) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 109963377180726) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012041) (lf 1107962482066194444) (lf 15638012041) (lf 15638012041)) (lf 24696946792)) (node (node (lf 79791760605869319544422404) (lf 14362001475) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304007577765) (lf 8265096208204882935862) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 82467130441750) (lf 1761367) (lf 1761367)) (lf 14020088513050675216444)) (node (node (lf 10134659219) (lf 819740897712504848) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 140747891458070) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832738461) (lf 127557308317728) (lf 14832738461) (lf 14832738461)) (lf 3490073)) (node (node (lf 31338296188937) (lf 95667980976156) (lf 31338296188937) (lf 31338296188937)) (node (lf 1441187618913452064) (lf 134154378182683) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 15369543845) (lf 1044949475913433156) (lf 15369543845) (lf 15369543845)) (lf 3473749))) (node (node (node (lf 4630585349) (lf 878300893584719896) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 123158993305676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082829) (lf 1071934784021987342) (lf 114912724082829) (lf 114912724082829)) (lf 16980549875)) (node (node (lf 5033271307) (lf 783720904101576748) (lf 5033271307) (lf 5033271307)) (node (lf 131403519221931) (lf 135250333098102) (lf 131403519221931) (lf 131403519221931)) (node (lf 1761493) (lf 1153030366324899862) (lf 1761493) (lf 1761493)) (lf 140753998954686)) (node (node (lf 83418980840614172431630340) (lf 864785690750451728) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 891802896575283236) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101321425) (lf 936839992964333604) (lf 15101321425) (lf 15101321425)) (lf 3326247)) (node (node (lf 18143888187405) (lf 7896017197248293535772) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 6051198663690790535176) (lf 46734412161093) (lf 46734412161093)) (lf 16577847527) (lf 3539297))) (node (node (node (lf 13221798021) (lf 819744752848519196) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 8265060171711282511912) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375923727) (lf 1153049057485979662) (lf 6375923727) (lf 6375923727)) (lf 1684411689229664342)) (node (node (lf 95118293049483) (lf 1008905279020490804) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318457409704) (lf 698140415009931276) (lf 97318457409704) (lf 97318457409704)) (node (lf 778315) (lf 114360349671456) (lf 778315) (lf 778315)) (lf 3260675)) (node (node (lf 7822230220957885309074) (lf 100065759117336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564843) (lf 11812429880) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 96768163774502) (lf 1925349) (lf 1925349)) (lf 3391803)) (node (node (lf 53330676293661) (lf 105564391079976) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821732469624815622) (lf 114358336356360) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943819) (lf 3309941))) (node (node (node (lf 11208351879) (lf 12080144436) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 8265105209906579554348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 140747420729364) (lf 46734814781461) (lf 46734814781461)) (lf 135805189939383)) (node (node (lf 9961448974183116652550) (lf 954875276826345539) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 85221681070094) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321741) (lf 13959102496) (lf 6510321741) (lf 6510321741)) (lf 3178765)) (node (node (lf 819738705199775878) (lf 7379508360984463310872) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564735) (lf 129752774836280) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1108015262517346412) (lf 7852597349) (lf 7852597349)) (lf 3162439)) (node (node (lf 88255274414891845003001860) (lf 100067235512366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 110514274869385) (lf 1107999866670202888) (lf 110514274869385) (lf 110514274869385)) (lf 139104127393965) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 123151745310736) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 123157516910646) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772262603) (lf 140746884055052) (lf 15772262603) (lf 15772262603)) (lf 16443662547)) (node (node (lf 110511187370119) (lf 15033172035) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062946280693907620) (lf 8265060184905422045248) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12617996332616565440534) (lf 1044917583901622294) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 139104664527069)) (node (node (lf 14161207443) (lf 11677319184) (lf 14161207443) (lf 14161207443)) (node (lf 855784546461073558) (lf 10402332704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338135) (lf 17181573152) (lf 6510338135) (lf 6510338135)) (lf 3473693)) (node (node (lf 10330428900450345582600) (lf 112160655638556) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 140750441922736) (lf 1071984265065775208) (lf 140750441922736) (lf 140750441922736)) (node (lf 7986815079) (lf 1044949476047650886) (lf 7986815079) (lf 7986815079)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 918841536568459288) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 138552693194836) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 936838891976294414) (lf 114912724033677) (lf 114912724033677)) (lf 16980549861)) (node (node (lf 7453250302387237781643) (lf 918841537910636588) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 85221278220296) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761481) (lf 747687700647411744) (lf 1761481) (lf 1761481)) (lf 17249050849)) (node (node (lf 117108525670547) (lf 900819985864507408) (lf 117108525670547) (lf 117108525670547)) (node (lf 11511056563710617518104) (lf 1044925283906158628) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 17248821469) (lf 140749300858916) (lf 17248821469) (lf 17248821469)) (lf 3391789)) (node (node (lf 85837127663781805736280076) (lf 8265006121918684200988) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747322053) (lf 936830095480487944) (lf 117111747322053) (lf 117111747322053)) (lf 16577781927) (lf 3342691))) (node (node (node (lf 2617319431) (lf 918841536836894748) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 7822230229749414133804) (lf 128104447402121) (lf 128104447402121)) (node (lf 1504262754990080014) (lf 675621310113693716) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 1684411688424226870)) (node (node (lf 112710479093893) (lf 1008906383028650038) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 96767426265100) (lf 3691421747) (lf 3691421747)) (node (lf 1810643) (lf 140748628738080) (lf 1810643) (lf 1810643)) (lf 3326211)) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 127555161251944) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 7305793449980110340134) (lf 1925351) (lf 1925351)) (lf 3408193)) (node (node (lf 53330676293649) (lf 138549740404776) (lf 53330676293649) (lf 53330676293649)) (node (lf 8486466154191170060422) (lf 140746615422984) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389501035) (lf 3277175))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 8265096203806836424750) (lf 11745452171) (lf 11745452171)) (node (lf 12544308438262509879364) (lf 140749300727828) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17249001705)) (node (node (lf 11678113930) (lf 1008918479804039244) (lf 11678113930) (lf 11678113930)) (node (lf 99517816152213) (lf 96767426330644) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369941) (lf 891820483057057824) (lf 8389369941) (lf 8389369941)) (lf 3408145)) (node (node (lf 963870386017198214) (lf 7896026202248525037592) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953575607) (lf 1044942876092203076) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 891820483057057848) (lf 7315693605) (lf 7315693605)) (lf 3342663)) (node (node (lf 125905692598437) (lf 117659421818926) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012103) (lf 639588115048153100) (lf 15638012103) (lf 15638012103)) (lf 1135037413930401964) (lf 1335312))))) (node (node (node (node (node (lf 90119) (lf 107214061027344) (lf 90119) (lf 90119)) (node (lf 125906229436549) (lf 109963242962996) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455598217) (lf 747674506507845644) (lf 114912455598217) (lf 114912455598217)) (lf 909359)) (node (node (lf 22541666230281) (lf 13691543628) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403915789) (lf 8265006135112823734324) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832804037) (lf 9076680871163843870740) (lf 14832804037) (lf 14832804037)) (lf 2007273)) (node (node (lf 18143082831881) (lf 10200743952) (lf 18143082831881) (lf 18143082831881)) (node (lf 134152566751396) (lf 96767426347030) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101305037) (lf 114362497417248) (lf 15101305037) (lf 15101305037)) (lf 3293461)) (node (node (lf 31337759301653) (lf 8265042148516679974936) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564847) (lf 1044943975603830854) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 127557308317752) (lf 15638241477) (lf 15638241477)) (lf 3490125))) (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (node (lf 127004935774343) (lf 117660629778496) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928551661581) (lf 738668406630514702) (lf 59928551661581) (lf 59928551661581)) (lf 2007157)) (node (node (lf 900803497552822404) (lf 774711505823563816) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 25841409253391) (lf 9298167925027583557696) (lf 25841409253391) (lf 25841409253391)) (node (lf 14967038151) (lf 792724803948953622) (lf 14967038151) (lf 14967038151)) (lf 139104597410012)) (node (node (lf 29139004497941) (lf 13690830864) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558581) (lf 134150821412896) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843297) (lf 140753326932000) (lf 1843297) (lf 1843297)) (lf 3260709)) (node (node (lf 84122707067016) (lf 6346436651858344083484) (lf 84122707067016) (lf 84122707067016)) (node (lf 614467) (lf 1108015261108060268) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 1108015264664830060) (lf 7986798663) (lf 7986798663)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 10940022812) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 8264916056523206393896) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707800064226900869260) (lf 114358739206158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443416757)) (node (node (lf 24740957921293) (lf 954870335063883822) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715651750) (lf 891797947497889800) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1843401) (lf 1044925280483049504) (lf 1843401) (lf 1843401)) (lf 17249050849)) (node (node (lf 117110136316053) (lf 85772107743256) (lf 117110136316053) (lf 117110136316053)) (node (lf 1007677) (lf 91269867438118) (lf 1007677) (lf 1007677)) (node (lf 942181) (lf 1062963872275464228) (lf 942181) (lf 942181)) (lf 3522863)) (node (node (lf 120956816408716) (lf 9298077833243826683932) (lf 120956816408716) (lf 120956816408716)) (node (lf 8412634141899923931268) (lf 936831194992132104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257865) (lf 3342697))) (node (node (node (lf 4764917767) (lf 11274838056) (lf 4764917767) (lf 4764917767)) (node (lf 792726454291169416) (lf 7527136367765052981292) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15034097864) (lf 81367618813972) (lf 15034097864) (lf 15034097864)) (lf 2023639)) (node (node (lf 918828891447050372) (lf 954870336271843392) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 114358605537292) (lf 16308953267) (lf 16308953267)) (node (lf 1826971) (lf 127555160834080) (lf 1826971) (lf 1826971)) (lf 3547567)) (node (node (lf 84023517546404981246148614) (lf 7895963151853741735960) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389140541) (lf 134152231018612) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 13960085560) (lf 1925315) (lf 1925315)) (lf 3547567)) (node (node (lf 1368227) (lf 109962706092076) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 1044931879700856840) (lf 57729259986953) (lf 57729259986953)) (lf 68726792233005) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 109962102112272) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 123157382692916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 114358604791820) (lf 15638077641) (lf 15638077641)) (lf 7449976937)) (node (node (lf 79790579942186610048679940) (lf 14227767363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318390292645) (lf 8265006136212335362102) (lf 97318390292645) (lf 97318390292645)) (node (lf 16443416725) (lf 9076897043945958047764) (lf 16443416725) (lf 16443416725)) (lf 2072701)) (node (node (lf 1224996691971768328) (lf 756690501989793808) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1499191) (lf 1062934734277804054) (lf 1499191) (lf 1499191)) (node (lf 16980353237) (lf 1098987168514752544) (lf 16980353237) (lf 16980353237)) (lf 3293463)) (node (node (lf 18143619751945) (lf 9298167903037351002136) (lf 18143619751945) (lf 18143619751945)) (node (lf 11806208975238779568160) (lf 129756331606043) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676901) (lf 936857587298123844) (lf 15906676901) (lf 15906676901)) (lf 3539279))) (node (node (node (lf 872488965) (lf 878296495538143256) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 123158724870216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124504285601153036) (lf 891790796242812942) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 68727329169461)) (node (node (lf 900812294652502148) (lf 900812295390167080) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11142328850567594852366) (lf 9298167931624653324364) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116066455) (lf 140747555143702) (lf 135804116066455) (lf 135804116066455)) (lf 17248936127)) (node (node (lf 46731190509573) (lf 16912449552) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558553) (lf 96768030367780) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585320401457348640) (lf 140753863868448) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3211559)) (node (node (lf 1269907) (lf 8264916049926136627228) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 8559928836122088685576) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 9076870070726705397868) (lf 16577798375) (lf 16577798375)) (lf 3473761))) (node (node (node (lf 13221601413) (lf 774708756574732316) (lf 13221601413) (lf 13221601413)) (node (lf 10920940896786378440712) (lf 8265006128515753967656) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7449698375) (lf 1153030365788028942) (lf 7449698375) (lf 7449698375)) (lf 9298262528114529304756)) (node (node (lf 80999653353768227677749252) (lf 954862087988478004) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751783085) (lf 1071941932593037320) (lf 106114751783085) (lf 106114751783085)) (node (lf 778333) (lf 91263223513120) (lf 778333) (lf 778333)) (lf 3187075)) (node (node (lf 117110136283269) (lf 94568200896536) (lf 117110136283269) (lf 117110136283269)) (node (lf 1007679) (lf 1071947981182058534) (lf 1007679) (lf 1007679)) (node (lf 942147) (lf 140751448342564) (lf 942147) (lf 942147)) (lf 3211577)) (node (node (lf 53328528777241) (lf 95668786282536) (lf 53328528777241) (lf 53328528777241)) (node (lf 6912925767) (lf 74770549047304) (lf 6912925767) (lf 6912925767)) (lf 1049465172316979368) (lf 3482023))) (node (node (node (lf 11208302727) (lf 11678277678) (lf 11208302727) (lf 11208302727)) (node (lf 1044931881915957384) (lf 8265060173910305767468) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8929188018558074372242) (lf 1044916484389994516) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577880247)) (node (node (lf 1171471) (lf 954873083104755784) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 140747891376140) (lf 31339638579237) (lf 31339638579237)) (node (lf 999920077649821850) (lf 17181311008) (lf 999920077649821850) (lf 999920077649821850)) (lf 3260681)) (node (node (lf 118209782161559) (lf 8264916047727113371672) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 108862053597240) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 140750643134532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741)) (node (node (lf 29140078370853) (lf 123156845821996) (lf 29140078370853) (lf 29140078370853)) (node (lf 1477237857281671176) (lf 936857583271591944) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 139104127590605) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 116559171977232) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 112162400469046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560226109437932765320) (lf 140746883858444) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7986913395)) (node (node (lf 79791760605869320014209030) (lf 14362894422) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130304007577741) (lf 7527172407557188288576) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834326425623) (lf 882787994900365334) (lf 47834326425623) (lf 47834326425623)) (lf 14020088513050138345532)) (node (node (lf 12013707411) (lf 864776894657298448) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 90170355646496) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980353181) (lf 129756331606048) (lf 16980353181) (lf 16980353181)) (lf 3375389)) (node (node (lf 10330320810210796666888) (lf 98966515908636) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 141300197744817) (lf 134154378502260) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074085041038983332) (lf 1107999870696734788) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 864774695835664408) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 138552156323916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871693) (lf 1107963581577822222) (lf 130305886871693) (lf 130305886871693)) (lf 16443662549)) (node (node (lf 9597722763) (lf 819749701120606252) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 698134917183275016) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101255881) (lf 1044949472826425366) (lf 15101255881) (lf 15101255881)) (lf 140753462083774)) (node (node (lf 86321931657363) (lf 864790088797028368) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638497305) (lf 114360215437339) (lf 31339638497305) (lf 31339638497305)) (node (lf 17248821471) (lf 96768029556772) (lf 17248821471) (lf 17248821471)) (lf 3457321)) (node (node (lf 33537050976269) (lf 9297969746852769595420) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681079912863791333380) (lf 666607515399782408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911047) (lf 3162467))) (node (node (node (lf 1105927) (lf 864780749122306076) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 9298167911833444024360) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449665551) (lf 9076861011850404134926) (lf 7449665551) (lf 7449665551)) (lf 1684411689229664310)) (node (node (lf 112710479093899) (lf 1008913530995081268) (lf 112710479093899) (lf 112710479093899)) (node (lf 105564995961004) (lf 85221546655756) (lf 105564995961004) (lf 105564995961004)) (node (lf 680011) (lf 1044926379994693664) (lf 680011) (lf 680011)) (lf 3285391)) (node (node (lf 7822230218758660702340) (lf 105563317338136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564827) (lf 107763951951940) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 1044931881714122790) (lf 1990885) (lf 1990885)) (lf 3522875)) (node (node (lf 35736342700049) (lf 116559507521576) (lf 35736342700049) (lf 35736342700049)) (node (lf 1035945575462789314) (lf 1044909887320227848) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16040943787) (lf 3162487))) (node (node (node (lf 13355835527) (lf 12214255651) (lf 13355835527) (lf 13355835527)) (node (lf 11745468587) (lf 9298167914032467279916) (lf 11745468587) (lf 11745468587)) (node (lf 64327135158293) (lf 936838892378947604) (lf 64327135158293) (lf 64327135158293)) (lf 17249001717)) (node (node (lf 95667109314694) (lf 954875284275494988) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864341) (lf 1044920335231418382) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389402717) (lf 127550328602656) (lf 8389402717) (lf 8389402717)) (lf 3195149)) (node (node (lf 963853893275631750) (lf 7527082313574408159256) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362592311) (lf 130852286480440) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 140753327489132) (lf 7047258181) (lf 7047258181)) (lf 3211591)) (node (node (lf 88255274414894044026257412) (lf 105564793733166) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027399367) (lf 140751448113160) (lf 14027399367) (lf 14027399367)) (lf 1135037413930598604) (lf 116561319460899)))) (node (node (node (node (lf 1597575) (lf 123158389325840) (lf 1597575) (lf 1597575)) (node (lf 96218610196615) (lf 138550679928886) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758980235) (lf 9076861010750892507148) (lf 13758980235) (lf 13758980235)) (lf 16443662515)) (node (node (lf 92919001325701) (lf 15033983072) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062946280693907596) (lf 9298077853035035983936) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12618104422856248672278) (lf 1098960780235374614) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153060609204256988)) (node (node (lf 1220629) (lf 12080021520) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 107762541953056) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794719) (lf 1062977062656868384) (lf 794719) (lf 794719)) (lf 3490077)) (node (node (lf 84122774184073) (lf 116558702215196) (lf 84122774184073) (lf 84122774184073)) (node (lf 17181450416) (lf 1108013062084804712) (lf 17181450416) (lf 17181450416)) (node (lf 7047274567) (lf 1107999870830952518) (lf 7047274567) (lf 7047274567)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 954852741401444376) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 123159664394326) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323533) (lf 1153011674090078222) (lf 130306155323533) (lf 130306155323533)) (lf 16980549845)) (node (node (lf 1155085) (lf 954870334929666092) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 738675560167014408) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761433) (lf 96768029392928) (lf 1761433) (lf 1761433)) (lf 17249050817)) (node (node (lf 86321931657349) (lf 918834384642424848) (lf 86321931657349) (lf 86321931657349)) (node (lf 11511056563710483300376) (lf 1062939682415673380) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 141302345474257) (lf 114360215601188) (lf 141302345474257) (lf 141302345474257)) (lf 3457325)) (node (node (lf 121506572181645) (lf 9298023790048298139676) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840344261) (lf 8559955857719852957704) (lf 125907840344261) (lf 125907840344261)) (lf 15503777959) (lf 3178857))) (node (node (node (lf 4764803079) (lf 1008895937198424092) (lf 4764803079) (lf 4764803079)) (node (lf 97318121808009) (lf 9297969755648862617644) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709085556937) (lf 675621311724306452) (lf 123709085556937) (lf 123709085556937)) (lf 2023667)) (node (node (lf 112711552835717) (lf 1008913531129298998) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 85221546852364) (lf 12282405043) (lf 12282405043)) (node (lf 1810635) (lf 11811618848) (lf 1810635) (lf 1810635)) (lf 3350935)) (node (node (lf 47832447000599) (lf 117657945423896) (lf 47832447000599) (lf 47832447000599)) (node (lf 104465551409306) (lf 129754184122395) (lf 104465551409306) (lf 104465551409306)) (node (lf 1990887) (lf 936857585284857894) (lf 1990887) (lf 1990887)) (lf 3440961)) (node (node (lf 303139) (lf 95669054717996) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 792723703497785352) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8389501029) (lf 3309943))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 7527091336166825705524) (lf 15772016811) (lf 15772016811)) (node (lf 12544200348022960848916) (lf 882786895388934164) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2105591)) (node (node (lf 11678113926) (lf 1008922871206674499) (lf 11678113926) (lf 11678113926)) (node (lf 134702322573477) (lf 85222083723284) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241820701) (lf 114362363183136) (lf 6241820701) (lf 6241820701)) (lf 3457297)) (node (node (lf 963870385950048390) (lf 8264961083723387158552) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575599) (lf 1062957274601717828) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 114362363183160) (lf 7852564549) (lf 7852564549)) (lf 3457353)) (node (node (lf 99517145063557) (lf 123156980039726) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512009) (lf 666609712812425228) (lf 13490512009) (lf 13490512009)) (lf 1135037413527748780) (lf 548880))))) (node (node (node (node (node (lf 286727) (lf 98966985670672) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 112162266251316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 96766418747404) (lf 15638012101) (lf 15638012101)) (lf 16040943791)) (node (node (lf 40133852274697) (lf 13690830915) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068316684945203691532) (lf 7822338320538517733428) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14832803989) (lf 1153030366190682132) (lf 14832803989) (lf 14832803989)) (lf 2105577)) (node (node (lf 18143082815497) (lf 810731499300257808) (lf 18143082815497) (lf 18143082815497)) (node (lf 134152566751380) (lf 85222217941014) (lf 134152566751380) (lf 134152566751380)) (node (lf 16980386013) (lf 1044943972181000224) (lf 16980386013) (lf 16980386013)) (lf 3162391)) (node (node (lf 18143619768329) (lf 8265060162915189489688) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 1062958374113345606) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 17181573176) (lf 15638241445) (lf 15638241445)) (lf 3539277))) (node (node (node (lf 1597587) (lf 756694357796782104) (lf 1597587) (lf 1597587)) (node (lf 100617059360903) (lf 123158187999296) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249124504285601153092) (lf 747675606019473422) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 68727329415253)) (node (node (lf 900812293645844612) (lf 810740302842593320) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34637770711055) (lf 8265096220299510841420) (lf 34637770711055) (lf 34637770711055)) (node (lf 16577650887) (lf 96767090032662) (lf 16577650887) (lf 16577650887)) (lf 17249001711)) (node (node (lf 46731190542357) (lf 14227767312) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813353) (lf 135250333057056) (lf 31339772813353) (lf 31339772813353)) (node (lf 193520556818524) (lf 1108016358136594464) (lf 193520556818524) (lf 193520556818524)) (lf 3309861)) (node (node (lf 1269787) (lf 7822176177757792567324) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 1108015258960576620) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 140753327751276) (lf 7986798631) (lf 7986798631)) (lf 3375457))) (node (node (node (lf 13221568645) (lf 10469531676) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 7379481348182792060968) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898132620) (lf 1071934784022183950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664461493)) (node (node (lf 42333143965709) (lf 1008913530592428078) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715651726) (lf 114359612276744) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101141145) (lf 1107975676205760544) (lf 15101141145) (lf 15101141145)) (lf 17249050817)) (node (node (lf 99516339626117) (lf 7895909108658213191704) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 891803996086911014) (lf 516147) (lf 516147)) (node (lf 827459) (lf 1071971071530221604) (lf 827459) (lf 827459)) (lf 3391797)) (node (node (lf 990878240020267148) (lf 8265096193911231774748) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670170696942895236) (lf 738665108095631368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638241481) (lf 3285391))) (node (node (node (lf 4765048839) (lf 11543085091) (lf 4765048839) (lf 4765048839)) (node (lf 1044931881915957412) (lf 7822284272944942678060) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 123159329734856) (lf 882786895388737556) (lf 123159329734856) (lf 123159329734856)) (lf 2023607)) (node (node (lf 918828892453707914) (lf 1008911880586788928) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308920467) (lf 1044920335097200652) (lf 16308920467) (lf 16308920467)) (node (lf 1728715) (lf 129754184122400) (lf 1728715) (lf 1728715)) (lf 3178761)) (node (node (lf 10256777044238889312262) (lf 8264898033328603856920) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094074925) (lf 135251742646390) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 127555160834104) (lf 1925283) (lf 1925283)) (lf 3178821)) (node (node (lf 1400995) (lf 112161729380396) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 140749300629512) (lf 57729259970569) (lf 57729259970569)) (lf 139104127639757) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 109964249595920) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 138550545711156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399305) (lf 1044912086343483404) (lf 14027399305) (lf 14027399305)) (lf 24696963180)) (node (node (lf 79791760533807327459983364) (lf 14228676692) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 8265060179407863906358) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704470204565) (lf 747680004065984534) (lf 134704470204565) (lf 134704470204565)) (lf 14020088513050675347548)) (node (node (lf 1204243) (lf 783712100156669968) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 1071941933532561430) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832803997) (lf 1107994367903711264) (lf 14832803997) (lf 14832803997)) (lf 3326231)) (node (node (lf 31338296188949) (lf 92369446043676) (lf 31338296188949) (lf 31338296188949)) (node (lf 1441187619047702560) (lf 129756331991148) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16443547845) (lf 8560181070686570725444) (lf 16443547845) (lf 16443547845)) (lf 3391829))) (node (node (node (lf 1409359877) (lf 783715955561054232) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 116561923440716) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12249124504285601103884) (lf 114358739009550) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 13724936101522781798452)) (node (node (lf 1138699) (lf 954870334661230632) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594819598) (lf 85221547401228) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 936856484699471894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140753999085790)) (node (node (lf 46732801187861) (lf 900812289282998288) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772715033) (lf 90170355810340) (lf 31339772715033) (lf 31339772715033)) (node (lf 193520556818464) (lf 140753998102560) (lf 193520556818464) (lf 193520556818464)) (lf 3260711)) (node (node (lf 1269899) (lf 6715398554930970476572) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 5534689829625983565832) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 9076897092324469669996) (lf 15638257863) (lf 15638257863)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 783715955829489692) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786378424328) (lf 7896107275837910876200) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 5033746447) (lf 1107999867072856078) (lf 5033746447) (lf 5033746447)) (lf 2023543)) (node (node (lf 81000833945388945089052676) (lf 954862082686738484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751783081) (lf 698136016963354636) (lf 106114751783081) (lf 106114751783081)) (node (lf 761931) (lf 882796790993436704) (lf 761931) (lf 761931)) (lf 3195139)) (node (node (lf 6641530511650192507012) (lf 95667712540696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 94905178124558540946620442) (lf 1107976778201088038) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 106994141370981130044981282) (lf 9003074047650059616292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277113)) (node (node (lf 35736342732817) (lf 98967321215016) (lf 35736342732817) (lf 35736342732817)) (node (lf 5839052807) (lf 882780298318970888) (lf 5839052807) (lf 5839052807)) (lf 16040960235) (lf 3195253))) (node (node (node (lf 13355786375) (lf 12080021539) (lf 13355786375) (lf 13355786375)) (node (lf 1044931881915941000) (lf 9298077842039919706156) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1744981) (lf 1098959680723746836) (lf 1744981) (lf 1744981)) (lf 16577781943)) (node (node (lf 1140973575) (lf 1008916280780783688) (lf 1140973575) (lf 1140973575)) (node (lf 64325255864371) (lf 738675560569667598) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810525) (lf 107756703383584) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 118209782145171) (lf 8264925054926368129048) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 13959913528) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 17181573296) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 88253503491431971867082756) (lf 138550008840236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912455614661) (lf 1153030365385375752) (lf 114912455614661) (lf 114912455614661)) (lf 139104127590573) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 116561319460880) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 116560447045686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 630859) (lf 936838891842076684) (lf 630859) (lf 630859)) (lf 7852679219)) (node (node (lf 79791760605869320014209028) (lf 15033172003) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130303739076749) (lf 7822338327135587500096) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 891795194289324054) (lf 65426780905495) (lf 65426780905495)) (lf 114852565098911132447113276)) (node (node (lf 14161191059) (lf 11274616848) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 91269867290656) (lf 65424633159703) (lf 65424633159703)) (node (lf 9298167940976408625308) (lf 134154378182688) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3391773)) (node (node (lf 10330428900450345598996) (lf 100066027552796) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953567408) (lf 135253890130038) (lf 12953567408) (lf 12953567408)) (node (lf 1892455) (lf 140751448604740) (lf 1892455) (lf 1892455)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 900809545872900120) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 117661971955796) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 140747018076174) (lf 121510062301381) (lf 121510062301381)) (lf 16443662517)) (node (node (lf 11476770955) (lf 864785697394393132) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 698136016694919176) (lf 97318524477583) (lf 97318524477583)) (node (lf 1843415) (lf 140751448227862) (lf 1843415) (lf 1843415)) (lf 135255903944894)) (node (node (lf 99516071190675) (lf 918833285130780688) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953443865) (lf 114360216412196) (lf 35737953443865) (lf 35737953443865)) (node (lf 141302345490641) (lf 114361021792292) (lf 141302345490641) (lf 141302345490641)) (lf 3162411)) (node (node (lf 85837127537679366701088780) (lf 7896026204447548293148) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681115941660810297348) (lf 7231790284410349322248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911015) (lf 3260771))) (node (node (node (lf 1006706695) (lf 864776894858919964) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824393) (lf 8264925065921484406828) (lf 97318121824393) (lf 97318121824393)) (node (lf 1504262754990112838) (lf 9076870019049658892302) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 1684411689229533238)) (node (node (lf 112711552835723) (lf 954863182198366262) (lf 112711552835723) (lf 112711552835723)) (node (lf 105564995961000) (lf 738675560435449868) (lf 105564995961000) (lf 105564995961000)) (node (lf 104576584825608356753915930) (lf 1071947978161569824) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293443)) (node (node (lf 7822230220957683957892) (lf 109961363914776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466539) (lf 108863463579718) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 1107982276497424422) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 53328528744465) (lf 117659019165736) (lf 53328528744465) (lf 53328528744465)) (node (lf 963880284776317062) (lf 1098953083653980168) (lf 963880284776317062) (lf 963880284776317062)) (lf 1071986469458493610) (lf 3211639))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 8264961095818015064110) (lf 11611234443) (lf 11611234443)) (node (lf 51132995510293) (lf 9002749779680795328532) (lf 51132995510293) (lf 51132995510293)) (lf 16577896681)) (node (node (lf 9597698182) (lf 1008918477656555596) (lf 9597698182) (lf 9597698182)) (node (lf 64324987297813) (lf 1062934733740933134) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321693) (lf 135247849521184) (lf 6510321693) (lf 6510321693)) (lf 3244301)) (node (node (lf 963870386017198226) (lf 7896017195049270280216) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362592303) (lf 135250333057080) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 140753864360052) (lf 7047258149) (lf 7047258149)) (lf 3260743)) (node (node (lf 99517413531813) (lf 112161863598126) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 9003074032256896827400) (lf 128107132035271) (lf 128107132035271)) (lf 1135037413930598572) (lf 89620398407696)))) (node (node (node (node (lf 1204363) (lf 734172511369134104) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 109964048269376) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053954476615417994) (lf 1153051256375050252) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16577880275)) (node (node (lf 110512261111941) (lf 16912769148) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062944631225090188) (lf 8265096213702441074752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134471) (lf 1107967979624333334) (lf 14430134471) (lf 14430134471)) (lf 140754468897004)) (node (node (lf 15944596496403) (lf 12214255632) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107989974220161174) (lf 13959913504) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778327) (lf 1108013059601661984) (lf 778327) (lf 778327)) (lf 3522845)) (node (node (lf 10268893333) (lf 117658213859356) (lf 10268893333) (lf 10268893333)) (node (lf 1597507) (lf 1071986464089030764) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 140751448621126) (lf 7047274535) (lf 7047274535)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 954870333587488792) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 138552827412566) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886822541) (lf 936839991487938574) (lf 130305886822541) (lf 130305886822541)) (lf 16980549813)) (node (node (lf 15944059559947) (lf 1008900885470511148) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384938639) (lf 747682759421771784) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843413) (lf 90163711868960) (lf 1843413) (lf 1843413)) (lf 2105569)) (node (node (lf 99516339658901) (lf 1135007169977434128) (lf 99516339658901) (lf 99516339658901)) (node (lf 516157) (lf 1071946881670430756) (lf 516157) (lf 516157)) (node (lf 17248821457) (lf 936856485638996004) (lf 17248821457) (lf 17248821457)) (lf 3522861)) (node (node (lf 86321998758028) (lf 8265042150715703230492) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377215173) (lf 9002677715489687502856) (lf 125908377215173) (lf 125908377215173)) (lf 1908841) (lf 3211625))) (node (node (node (lf 1543626759) (lf 1008913529384468508) (lf 1543626759) (lf 1543626759)) (node (lf 128104984289445) (lf 7527091331768779194412) (lf 128104984289445) (lf 128104984289445)) (node (lf 123159329734856) (lf 9002686729286012026900) (lf 123159329734856) (lf 123159329734856)) (lf 16577880279)) (node (node (lf 112711552966797) (lf 918839888039215168) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 882790748511567884) (lf 12148170899) (lf 12148170899)) (node (lf 1810587) (lf 107763951239200) (lf 1810587) (lf 1810587)) (lf 3449251)) (node (node (lf 47832446984211) (lf 123155503644696) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575925) (lf 129754184507500) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 140751448358950) (lf 1892547) (lf 1892547)) (lf 3473729)) (node (node (lf 319523) (lf 98967589650476) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 936838891573641224) (lf 1646665) (lf 1646665)) (lf 8389501005) (lf 3342711))) (node (node (node (lf 13745036271623) (lf 12885450816) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633859947400709554314) (lf 7896026217641687826484) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308438262509879316) (lf 891794094777892884) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2023657)) (node (node (lf 95667109314694) (lf 1008922877850550356) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573461) (lf 1062934734143586324) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369933) (lf 1044942872669356064) (lf 8389369933) (lf 8389369933)) (lf 3490065)) (node (node (lf 1253401) (lf 7527136356769936703512) (lf 1253401) (lf 1253401)) (node (lf 1581247) (lf 1071964473856475204) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 1107993268392067128) (lf 7852564517) (lf 7852564517)) (lf 3391821)) (node (node (lf 125906229469349) (lf 138550143057966) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 7231790286609372577804) (lf 128106595147913) (lf 128106595147913)) (lf 1957999) (lf 1597456))))))
set_option maxRecDepth 524288 in
private def p24725 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ace3978eb18f8e1c2a757c07507b105360fe814d0615380603d8e009d5b129c1ea4a5d86ca0d7c1b08a5c9d5713640bdc3830d6505de0bd801902ed1b6633386d89d533aa47558cc5048a33d2755c249049632fa754cbd5179a091c5e34ea78f7a1f8c3ea86549d4b34b466482f718e53a8e5d88bd705ee2f1a2fec1e30096081a0e2c0d5038917ee2fe85530bf53a8634584ff019239142f2828b1d3f1fb439ec7cd0e791cfe3b2873e9d3b16742e14e9b8b26083a410c82103aa21f274cc38106353a5e08981749d2b1ef43f18e938e5603c410b4e918192270a747c5cf0d8e17da6aec59d0b3e35720f8c1dd006e0a140f84e8d82960c1a745c0b501e93a0e05a80e4827704ec7414e8983ca3a1e2dd8234984f309c7434755869e1d943aa4e8792be3a160e489a09d07143c1c84e819d023a0c0ed89549d07257c740c1d703aa289a73fce7f03aa073c4a24e7f92aa07244cc4c21984e308273ec0b501c539ee0d781ab01c51f3e3f287ce9cf302d407b427783ce09dc0144e778626086273ac2a30c1539ce00d856c9ce30ea41e2800f083d39be1d1806707a51f463e387d09cdb0b741ae4e6b80a20542734c1e50b6e15b2733c21909471d8c373411b8236128c2364e6583c615b2391c7231cc71f943744e618ec61ef272fc47b0fd61e463f087908f931a2c3e44e5d8752102402383c69cb70ddc1c5468f89ea1a3a72cc3a10769395e3f187729cab07740f846918d161a42729c26704de08740524e518366243262ec18d030e064c62e468f8d161a3a727c61b09d939361788577007607ca725c3390e561f8c3a54e498c921a82075c11302a1039e073800f01d5391e29186710d6538c61bb8e309c8b0dbc2f286949c870d9427a8e418a3638e60ed8df58a5a0e3c619c7af0f621d82217c521186510ae21584cf085d335e286863d0d49334627f85df0f9130ce3618c2d86fe1ad2613c1d703a22512610cc211292073c4c04c21839207544dd41598a221a8a0a9c6a10d4618642c4856c815b054c0088158815702b400680aa8e9f01ac05546d180a20f0a367c00b0da21b3a394c5d3083d1c4605c843301c91c1632e86b309c2188a36ac2cd072d03f63f0871081030e1435b400780b6017402b8107000e30b46708cd100aa0202041c57703e1001e083805900b6015c02a80071842323c6488081856e03f203fc3ab1be9001e083805b00ae01540038e3919c630bc07e807f184e0af466b407f85720adc61940078e52041c040807f0106016c02b8055000e000471c8ce3185e334c15b81e50b7a38fc1188d1304a216646798cc30aee170c3df87c10da21b54391874f03e20cec140838705a91b661c186b082631c9c09886d90e0938fe0f285b104b208c271ec6590a8a170a71dc2e506b938de16e831c9c630d941c7474d9c4e1d32709c7e30f79342e14082d49a131f1c3a74729820e016402d805700aa0c343948e371842323c64882b70fb11ca618681070102020c02d805d00ae015400380011a0a30b46708cd1056e079411a822d0aa2156c2cb85b70b6209446858d07198215dc39485c31c261efc368872303e20a041428e311a1138e602a8e249c6f38dc02d810700aa334c712c3ab1c4938de186810700ae01543ec8e3719c60adc6174e378b7a015471ac3f51c3938ce1d481e300a600a2718c4390bf138be21c84609c5b38b42e147d38db21f4a716ce270f7d38ae2c98053078938a63d2876e9c4f1f943914e2589520fd41eb4e2387ee38862d78e1c9beb12a41fa83da8e5316642ba8007000237d42e180c90f8a07c436ec6dd0e5102ee0d780ba856b0ad4158835c9c3f0eac1eb4e1d87560f6270dc5b51c3316f41624e158756385270bc01f02f938562de83d89c2733ec3ec8cce9c2314240e24e0f84ea0b2c16341c38a1e070a706c3ab07b9382e6fe852c9c130eac703c5bd07b937ee0d58dfa8fb307942de82348def1f6437b4df58b3237d2702c1ab03891e263f987888edb04cc3b687038f8e1c0a701c7e50ed138062de82329bff1e9c3cac7f30f291e2e38b87a88dc31b843c5473b8fd21cea6fec7e70f511b7e36f87969bef06ac6fb4dfb8a2607126fcc76f0f4a1c9a6dbc5131b6d37de28a81c49beb00240008575076a37ce2e187690fca1efa6f8c1af01ed37be2e785f69bdb0b3c1cb4deb8e921f843f54de984ea0b126f3c2750be207ec14d471d8e3a1fba6f2c0bd0bb237823e5c6e10f95373e1b68dce9bc7079c0f4835c9bc309d414e4ddf8be61a926e0c68b1b81377611e8cc68e6f1d6c38bc7e90e2d1bfe6e3838a8dc71b8c37f46cd84ea0b2c0fb8ddb087a0a6a139c6cd0e6e09ca6edc1f705311d1e3f487469bb30eb41d784ec901f203c40680289baf11a423f4dd588d212726e9c07907b137462f0828a9b9f140c2f086949b9b0b746e5c27506b937260d485030371371e3f3875a9b8b04fc1c84dc3853a07dc16b4dc18a061a4a6dfc58f078d36f639087638fc61caa07dc0fb002e03f2372c6e50ec51d1637287448f6b1b343da854e8e831fcc3a047c98c1e1a543e487e78fd21f9a6ddc06901ed36e605e829c9b6f06ac06f81c48e3b1b8c38e4db582121bee38b87e90df50e4e28e852c838706ac0a081c2872306ac0e1433f87260cfc1c84531835213dc1b181d3037114be29884cd0a5d36ce19683750721) (q (ReplayFast.packedGroup 6 0x1f1439882bb00f208d46a5859b012e3b2c69985bd07b508d66a185b9095a3b2c2cc859f1a8e08d4699454583be086215dc6ef0f4a1cc437887570f8a08cc1d58d4319460f74699807b0b7a0aec1ed84ab9dea352a1eec1df0b3e3c1a15dc3dd046708cc6a0423585720c62119c2331a6634f45ef805d046a1bbc25587a51a961cc404b42359a7a2f7c75b8d3d046634cc11a8ca317be01746a1859d057600042a280710ece30ec3f18e928a8b2f7c02e83a305760004049800d1db6305a255c1df1a86167437886ef0eae1e943e28731042e0a8c76c8d450c0a351c2d98ede846b2f7c02e818b1e3a0c4478d80030e5e1f1c3858162846734f45ef805d1a8616741d1854509260f4c3bc87730f4a1f8c3e186e70466352c74e8f030cad08ce6a1859d07462f7c02e854509260f4c3bb87c70e161dcc3f186e70eea1f943b481e5046a34f425585bb1946062c767800101260c340158c171db608ca2a2c2351a7a2f7c69b8a4f194601dc3838d4b1e9207946a1859d0f8a1f7c7778e9d045a15141868654949f08d469e8bdf03163c146a58497149e132c4b24f0583ca08d45ef805d074634dc2dd8f470eae1bc40008093005600cc0178c171a7e31d42458f050f7e1f943b48edb1e973bbc1184f478b7607946a1859d0f8a3bbc1188073187611546a38ed91dbe351232bcca300ee3d1a11acd430b7e09ac69e8bdf046a01dc32b8f498eae1bc47a3ceb705753a1e08080908577017415d47079dde0c6232bcd430f8a3cd479e431980ee079418c8e86846b350c2df826b1a7a2f7c02e83a31946062c7a38001012600ac0018033005e305c69f8c750cae08d46a58ec7166e3c1211acbdf0316079402e83a31a6e16ec3838f050f7e1f943b48edb046a3bbe15b82b91ddd3b6e69b8bdf1a86005c2b88edb1ab91c1e1868f050f7a1f8c38381629e0b0ea46a1859d1d3a3b642b78f051a893d1e5ef8ca31a8601741d186f10eae1dec3e28ec71a963a742b98f458cf2352271ec7c50fbe38f27a1c6f10e1e3b3a15dc0010576024a1eec5b907560f72703c05500b6381c6994f419a9619f46a64f3f80f20f5a3cfcd4300f63b746998ee51a910f7603d83dc8f2f1e5c3f0879e9e7b35243418d4c9e7711f479cc78f0fd23cde3d485269e6b15cc74e4ef58b363b2a32bcd4307ca0e8c237848b1dea34fc01983b70cae024a799c3df1c393c0603c8f008907120c2764dd39ba6328a798c0751cf112b61d58079095a0f6a75ac0631d693c5611f805b0b4e3c521ecc3ab00f60f62797c2630b993cb62be84790c613cae1898e4b012d1be63f186f89e53007c07f4f278346010c0544e638b0a398a77bc0671ded3c9629085409cc7122c73147518fe61d441a74f239dea397469f4f2181be054278ec18b1e3902562c180949e3f158c3054ec9892e0c547644f1d847e024c2518f1b86223bb278cc1a30086029278bc5cb014938060f28e009e2b025c30a86591dd61cca789c66b064125ce63a8d3d1a920c2c17a89729e230ea41e34f0f98ea3c360c78cc29def3bb404b830d1dee352a0e0c50f03813c2e2a9860a9e131f8c3834f0786220862782c43f07913be61d4804d1df13c0e2a385450a86125c76383151cef1de473b86589deb122c2468ef51a7d025e0ef80969e0316bc1d583fb1d793bfe15b8e3e9dfb157c2b080289df70a8c07c4ee187460c5c7638eed1dc21de277cc43f07893bde25581789deb15f46a44ef38b9e3bc632e856c9dd71d5c3ef4e778f4a1f723e9c1e504651dbe3e9876e8fab1f8c3ea40978b4e39da04ac5cf0bf1000604a8001012d3b7e2e7860a9cc70ea476f465b84fa0d7232bce630ed1152632d85490cad350e7758d429ddf351c22a8c3a9dbf014476f4eed83be16a410c4eeb8d0e353276fc407078d399e0ef818b0622399c04a4eb78326330a74ac2b91c7d357674a8cc31aba3b7c5ef806d1a6634f41208ed11a9201b4699806b1946003400c831103123b9475b8c750e56068c24587e302aa1d2c17583389dbf04141f28c3b00ea35026aec0551dd62f7c037806d00d234cc6ae8c3b1dbe3a4c3f187bd0b853bae6618d45020a30ec69b860d1a8e3ba615e80fa9d27077c7494ee78f86170a772c31105ea392c75b4edd801a00742c78489078d3b0e24581509d2b015469f8e9517be00cc1f38cc3020a30ec039807500e234cc6ae8d411946090c76e81871d853b8e70187749d67077c0c483110482058c75982189dc31e943984e9580aa34fc0378d4100da3574699806918763a5476fc2411a793a560ef8e951dbb0f842e14edb852a0394210843f1a7e00cc1da4571801a005c2b88d450aea0a5469f843f01c93b662b885c2966f395c3de42bb998600bc63a8113006634fc1d48c1700562cdc0828d37187602d401481e903ce0d7415d8e8a9daf01ec70a46198c32163c2b64ec99d8e3b240b24ed59a7a3b4e0c48cc29da3163c2448e5c9b7f0ea46df4ecf80b2059400180929d9b0c5c75b4ecb87be0fc42e185751a7d305e018802d182d3b2675887769d8f169424b83d29d8b3a7402e8ec38f86024c760c7a50ddd3afe0d0806b01510c8e2dc806f07b50c861908351064539360ee8e4c9d6f077c75b4ebd89520f6a75dc00d02e93ae60ef823f042e128c0494eb78b3e018c10c43d587560f5275ac1df02220614188821902ca) (ReplayFast.packedGroup 6 0x77c10a43d387460f4a10bc1df042d1e8e1658de68ecb1a2c6e746938d161a4a34ac68b0d291c7e3b2871e8e031d9438047538f621d4a3c2c7b10f5d1d5e3d887848e271ec438946db8eae1b6a378c7570de11b5e3d286d68ef31e943bc470d8f4a1c323c1c7cd0f051df63e6877c8e6b1f3439a46fd8f9a1bf23a4c7e10e911b4e3f486d2869f1fa41a7477f8fd21dfa3cdc7f30f351e863e387da8deb1f9437a46cb8fc61b2a2a7c7bb0a9d1e7e3dc854e8f3b1edc2a744d78f42135a3cdc79b09ad1d4e3d184d68da71e7426b434f8ea60d3a005c6d300151b2e365800a8daf1b5c00546db8db6002a0e0c1ab03811e5e0338eec8f1f0eac757457b83c63a6a0f8c57b03e1046e1d7811a8e530eb43944777848e3932368c3a90da11b561be86d48eeb01e4712407f80f201fa3b9c1ab1c2109fe0f3827e84630794118422f83ca08ba20fc3ad083d06fe0d581be838f06ac0e3420f83c6083a106c1e3041908260f182088417078c105422d83ca08b21e1c3a907850f261d483c887b70eac1ed42e983d20ba2236c3af08d9081e0f182068ed30dc46e043c587520f121e0c3a907811d3e0398efe8e970e0c72346ef80f61f621ebc3a91c550d4e2888dde864710ec1e2410f86ae0d4c18e400387ae000c191810f046e1d2c25d874e87af000c191806b021e08dc3a580a3002205d2087c76909760f5c6a0810f0006330c377874b064601ac3b98d3d031e3a5c63a4773879e25923b4c6ef0e96000c3a783228ddf0f5c6a0810f00ce1bbc699474b80060684191473384ae029a1ebc7330756000c191806b09520f5a399c3fd000508662cf81df0e160862397c06d03ca095c15b823086471ccc001832300da328c032872f1a811cce001832300da043c397c5bd07fa3872191cca31a66018c19183df1daa34cc69e8d430006018c087824100de35343418f191a923b9463a472b829e007c070470f80de12b62da8e1c8647350c001810f0646352c2cd83fd095a01bc69e872f1c2a34ca191c3fd0756129c19143b78b3a0edc7098e9c8cb3162c77c449d87023732087c10f1a7a19641ef8f0f000634f40bf849d0e6519663878d3d021e350432c8f0e8e1f34cc395800318ea010c036810f02fe1c3a399ced319451cae0878f0d1a7912b60018d430ae615d46a48ed11a7d11ce3ab873287bb09041ee43b783be0e8c395877304320f4c186849302f1043e1db8d411a7a350c2ce876907be0f8469f848b00063b446a484731a66068c24e8ca30086090418883dd0e561f8c3a5833905d635340aa867d021e12b46a5449d80861272239c0030346010c23947698ed234cc69e86598cb2000c0d18d430b3a09042e187bd0fc61cac1ee8ca300d6044c77b4769800601b40d180430e1f34dc383c25701450ed601c80c9076919660018d430ade15d47914657808e102475f44778a4602021dbcd3d18ea350c6a0859d00060edc1f08d3f1da2352423b81a1194604442568f408ae3090477244ad8c2a0c5424b81650cb23bac387447798ea34f40018d431a820f8469f8ed11a92011c1ef84771a6609047728ca3093b01ac052447780060f7c6a18d4107c234fc023847380da15c405443b79a7a31d46a18d410b3a000c59c8b35095a328c0d086571a7e15d43838d3304821cbc74e803d07461efc3de87e50fc61da43b983b5076e0f4c23b84730a3e105c26b879709391cbe12080970e1739842e14707800612b465181a100d635043778d370e161c1c61d470b800601ac15b80a3001e03e2383c1e51dde115411885b71a8d1bbe2b880028caf000c768840912e512b669e8c751a82000c08887071a9612b4699806d0cae1bbc69b44ad9a86090425646ef9a8216ec377470787463b22377c1e51e95195e63a8d3d1a82000c11b84ad1a6615c612b8d36895b350c7708ee51e8a352a255c2b701f5000e6a18bdf0006092c69e41c58a260712001cbdf1a8608cc1ef83e707ca34fc6a083a90006015402d80591a66328c2de8ebc878f16e4756400397be350c11983e71a7e0ea41f28d4107be12ac2458051078e15446e98bdf1a8608cc1f38d3f075212ac24583df00a20f1c2c78d490aa20f946a08d3d0006124c2538d4b062a3c541ec8d3280072f7c69e818b1a8608cc1f38d3f075212ac24583df00a20f1c2c585510ade0f946a083db00f63574699859f07ba1cac3f18cc30dce02340018eb2895708cc1ef8bdf1a860f9c69f83e51a820ea425584a91e7d12ae69e8bdf18ea06441198d4307ca350465181110956124c2538d4b0b360c540b2870f0eae1f7c32c86151e7912ae11983df1a862f7c1f28d411a7a31d40c883e71a7e328c3cf83a90b7e0f6c2dc85bd1a960c841358315034a258a18cc7a9046b1fa43c7423397be350c11982350926129c2548d4b194634f418a818b06321d5c7a143198b3638f215dc3a1076d08d611983ab17be381c6a18d3d0576352c2cd8233046a16f469980970e6635343ab87c50b8615cc3418d48857734dc5ef82bb00b6016402b8d33194630ec15b8318857708cc2dc8235846a2f7c75b8233075634dc5ef8d430002024c019802f182e34fc63a83f109161b441ed843f0ae2357211ac233075634dc5ef8d430de208d43ab805500b6016402b87c51a66328c61d85bd056e0f6c18c84aa846b08cc1d58d371a861bc437787570f4a))) (q (ReplayFast.packedGroup 6 0x3ae603c8e209d6f160472c4e938b4600b40808e929d6b15fc0f94eb388061732758c41b0bad1d3616e831e8e0707cc19cc74d067104ce38181329d5f168c10b4d0b9a1607ba756c00b17f23a860c98d22949308446c48cb906420c445244e9b8b0a3662749c2a90947024425182169d0b06346914e6780162fe4730c1071a45394615b80f88e5f1cbc6d6474f8b5e1732397c00b17f21d3c6d08e5100162fe47308d510476358c03d872e9cc316bc11b85871b4a0fdc2e64e5d8b7a08c23a7c00b17f2115462a874f1ca336ac1258d889c9b0a341ae474f80162fe46b9874f1ac6391e11f8d889c8b04146914e2b80162fe4712c1871a45374622a8c549a9301b40544d478eea3682509c6851b5d25e601e82f103e5259603183110a89002e0058d72927714fc23240af815e1efa489cdd1014d1f1616e8381063d1b763b886dd03e51cbe7118da48e0f15d46cc440b88763692098c5b10b0e027e3e98231041a1274105400b8262358c6688dad013e31540058706806b164c105400b8262358c12b806d001630740208d49014d002e0988d6304ae3804186806d0816322c04f8c55016200d46d283f90fe6029c0558493008e01140bf816d1b32354465c83a103ba017c088800b02c91c2660e8c8b1a4606fc0818e508263351c09882111b121c2405581a119720c841888a128e133624098840b191608dc131825d1b5635442cf86578eee15dc7164131813e3154030840b19160f7c6d28d890262366401e86571aa2160411c82f103e61c843b187090156098c6d5859f07ba0f8410b8cb91b420aa403f85b51b591c2632b8d51026236642c08d890472102c645803d05e207cc3908f09013e315403081a119720c440b146578816322c0988d99007a0e841ef8d89013e315403081df008a09740538ebf00de32e46d0811106220f840b18dab0e12161c367820b01620a4460e413187be36946c482110816322c04f8c55026235441eb825d0b2610ec32b8e5d183a32e419081c11a460c4408181b3122504c62058c8b07be36946c48ed11b5e0bd4023809f18aa018401d857f047207cc39087630e5e36ac131858502620c8c60e472f8f8a0f740358cb88e0f11546d044ab8d0e36c2205c40b1b4201bc1fe8f188817068c02183b71ac6351c78c80ab00d608dc131825d1b120c8465c8dab1aa21ec42bb872d1c4e102c1f08da51b32328c2458daf07860bcc21d81f3006e3072205c31112f2062469143b780da1c1a057ce2703e5027e6c4809f015e36ac12084ab1ac502be2098069013e08dc05380451aa202bc6d5874f1ac608e46c440af848e362204fc0690816098c12b8dab1ac6362439783b71b32027c05783e11b4a368478c8c8b1c3e1dd42498eb5197102be04f83b71b32102c12e8d5104c636ac7158c1d006e15dc6c480af0086369464587770e4e38a472c83f38842118204fc3b71b32102c1ef809f015d0ede205825d1aa2098c6d585770e5e362412b8d6300d224ec1ef80a107e63684712806704321ef418889651972007c1db493b881636241318dab00d2095c6b187c5808e02940bf8ed11e320684722440b80d2102c6cc80470812029a205c40b0056011402180411aa2322c60e85811a8e04c6055817f034236246918cb905e206cc088813103e51c0e3818724881701a405383df015d0306023840b014d02be03480af1b56098c20980a6815f02bc1d08e2b0aea307401c81a30342322c6c48cb902221f146b1832103be018c1ee872d1c061b3c72c80c11a8e24ea3e2cd470f891cbe2cb859f0e5e358a057c0690146029413182571b56358c057859f003e38943de89651b4235261fc8da49a8f103c6d240af9b4a38ac60e825704ba354401b85771ac636240348d4707f202846d080671a9202bc1db8cb89a8f15dc2cf80a51a8e322c71687769a8f067465c80630622351a722ccb9191615c46d74e3d827e37326a4c5751a9138ae0348e789c4b09746a885770b85384e6b982bd1d15112e2cf8243042d111622284dd089502be2d4806703be0e8c3b18e5712ca1e5c1e980af02be1b2a4b2c5a900ce1d8c77d8216890f0afc4b24483890e120a0b1c111030a058a708c6330ad9381e29586d30f51379e16e83029bbf13040a84dd384fa15b26e0c1a31b81374626580a284ff123c1e440b78baa02dc13f4dcf8b563b7a6e6c5130721370623781509b7f0e0c1ae4d5d80c60f726a6c04101451c563cd87149a9715d42e14d498f7a3a726a3c575043135162b985c29a87098c0554d418afa0aea69fca2b02ba284a69ec31512a5293e5278d349a6f144c0e34d339dc60f4a668c25700da25ca49dc3111275330e2618f109947123c6df4c7580de387a20ec06f0fd102ee20e80ba98772ccc276400b9d62002a60bc5830b992f7e0358174967301ac0d08174966b01ac0d080a4949f34e41208d3092e70ae44b2c5b70461258e2ba8e9c8fe716f41ed47e98b5e0f6a3f2c4f70a551f8e02d8eb88fc30f9476247db847e399a3ecc68b19a10ed61d083b48f9b0dbc75047c786de3742191c3a906451f1603987328f7716ac7974619875218623dcc0671dc11ede1d18ec68f63019c78d408383ba020a3d7c1d71d091e963458e44837306a40dc46978d161a5a0fac1dd03e907be0ee81ee83e707740f941bb835206ea0dbc1a9036d0ee61d083b8842b) (q (ReplayFast.packedGroup 6 0xf9c6a541ef80a607bc2bd42158dda34240058bf903220bc419e41ef85d60cf20dac0cd1916002c5fc8d8903220cec6b1823f005e315402b82811ae60b44733808d0dd2389c0f78d5105221c22066cda51d2a151c2a18c8b00162fe46c481910676358c11f802f03be315402b8ba3174e35cc10a80930fc61ba437382a3054a0a9c37a8e270ec60b5c16a854505020c3c0f78d51052207dc60e80b10202033436781b5036604843a889350eb20e3a0f7c2f103dd08566b98c8b1d2a15bc0058bf91b120cec6b1823f005e315422683df1b6236ac2d583f70b9a1ba4373825f1c4e1d8c6a8821505e20a8c6854db187be15bc2ba85770ae636646a88db11b5d3a56645800b17f236240c8833b1ac608fc0178c5500ae3a54722808c9d2b0cec6b18e951b56167c645800b17f236240c8823f005e315402b86e71d821d8c3e183dd19723a6c3f08da09d3711342da80791e66170a74acda51ae6322c0058bf91b120cec6b1823f005e31541fb86e90dce389c3b18e95054608521fbc00b17f2015c7228ebc842b0cec6b1800b17f208fc62a8057042e08542d483111b4232e41fb8eb89d2b0b5c16a825f050239546a84e839cce31526a3c5931a8d399e0058e4517f1187630e82e8813f164c029809e9cc308c424e87d29b7f013c2c88301041936b602683c286770cec6b949798b26014c1e4470781721ca219dc33b089a0ae42db8f0b089a0ae42db823704620034117823700162fe45d28d89048a3544105820d051a0f6616e8dbe8677113415c85b718aa0f646d58e9504b201ec03b822f1b421c1c4bc86ed1a1236241868cb900162fe40c5833b070e0b5a383c00b17f20f7c1f18e9b0b990f6622685b718aa002c5fc870712f20f7c1f283d91b4125e60058bf900ae3a1c60e89791aa200c47414979889a0ae42db800b17f20944148804b0462082c03b85931b1232e46cc818b0066024a383c44d057216dc5d287071aa20944118822f001a182c1c185530baa39b41064707889a16dc2bb849f1b4201ec383472f89da045c23647079c1a12ec70e449f9d821f0c0058bf907ca3a72226cdad0e0e32e40058bf91cce002c5fc872f089a307424f87c31d8225e26d6cdad0e5e127c2558dab1cc235442bb85990b8525e601689789d171dd4743c02d00ae3a1a730c49f1b5a12ac6d585990e5e398476087c31d16352c6cc4e8b9b5a12ac6d58da51cc23b043e1849f0b321cbc2c9805308023c442448d451b5d39863838cb900162fe47308e6780b601746b18da11cce3692738c4a907e21fca733c5bd00fd398624f800b17f2113460e802d0e5e25e673080908e0f127c0058bf9089a3074016872f00b225e43838da49b6312246a3c0531e211c1e3748e030e0e14fc6d84707895636ac2328d4708021c1a6a3c49f00162fe42268c1d005a118c2328421080239646cc49799c4a024a24fc4ab1b56351c65c849f1aa215dc4bc449f80162fe46a38cb900b2113460e83df095636ac6d283e51b420f9c6cc8e67005a1cbc5d2859307ae014c21884371e2211442458c8b0306023470f86e70ec6127a6a3c4ab1b56002c5fc8da507ca351a4bcc44d183a002c5fc8e67005a1cbc02c89791ba33894046497980162fe42558dab07ce36641f28da11b4a0f7c2268c1d005a1cbc5d286e90dce389c3b181f3093e25e46e88451086238742a8855b1ce13a16007841e9ba310dc24283c10da2163c64582f71b5d127e2558dab1b5a002c5fc807b00ea127a4bcc00b17f212ac6d583e51b420f7c70f449f9ac6374462a4451894a127c276444d895636ac397800b17f211341ef83e507ce36946d08d99009a10ec3bd83d7078615bc2a8858f1aa211bc245807f1b5e00c46458cb905ee060c0888133826607ca226cd7300162fe4226805718aa016c6b18055056e3a2a226c44d095636ac2288d510aee25e46d685990e5e002c5fc80930eeb3b04773444d9b4a11346d0800b17f2348c0c38775197111462268da108a23cc462a44519ae6002c5fc805712f21cbc2288e839c8a0242228c00b17f2015c02584ab1b5636b43738ec10ec61f0c2288d631ba30aa42254979889a36840058bf9006636640188d510b2636943bdc3ef06451136226802b009a012c0248d991aa2322c397800b17f201743bd8ec11d0a024a3bdc4ab1b5615d4397872712f23622226cdad089a3742228cdad095636ac2cc872f05220944105856f0b8511360058bf91b4a3b3c6d6800b17f201742558dab0b32348c3bd8451089a0f4c6d280bd0e5e2e8c5d38ed31916063404986e91c06389c75f8d99087639f4741828101060e446a8850f0b260f22769cdad095636ac2cc800b17f20174691877b07a611442268da5017a1cbc5d18ba71da63b646cc85751be63afa76cc40119453afe2ba8ebe9da736b40058bf900ba12ac6d585991a461dec228844d07a612ac6d58daf0ae6369405e8ba3174e3b4c3df8e031d7e366421d84011dab122c3684ed3895636ac6d785731b5a166439785c28ef736940058bf900ba1cbc3bd86f11da6024c0c98d889da7002c5fc8ecf806200cc6a88d991d97164c20083229d933ab46c44ec78b0a100c1914ec580a2328a191c04d06453afe15d8e5909f211a4216878309ad04c612a81309d6b0bcc75a4ebd80162fe4048808d0316064465c8c8b1e02398c6d083e31b31) (ReplayFast.packedGroup 6 0xc1a3abc1f706090ffe16683fe8e8b18941834743882e1162384c145060d1bb603980288d9f0dfc36183988b731fbc3c2852687370dfc360839a8a87255c0ea892289af16e41ea44ab8bb20a7224fc1250371123e6f582f8889b052c1c8441d8c7e1a8220cc63d0d410ffe1be839a87f714241c843dd8e8a1e321bcc7570fdd0d3e20f84ec86770dec1cb4339809e081a187c21b05850c062c38208858301e470f42a586f60e62147c19d1d2d08561ff841c837b3ad41798338836b06f4276400b8956002a066c5a9042d002e0da800b17f20a946a880cd00b60de2066c0cd061e3682066cdab00162fe42ce83e5069e00ac019802f005a36646458c1d019a36ac0058bf907ca0a946a887c31d920b02066c2a51aa2164c6d581b5042a0334226800b174a35146d78301091e083c4bc8291067609b4039828e8677083c06f80ac85830cec6d2428f816a164c1d481e30052045409b820f051e0d7416080f8869f0a946a881b5069e0de61bc8d62869f36ac0058bf907ca0d3c37383dd0ec608543d88d8887bb03346d5859d00162fe41f2834f0dce395c1e98493197208543b183dd1ac61e5c186844b05460fde0388f2902f90f761528d51036a0de61288d72869f08540058bf91d92024a152cdab042a0334076844d0bfe002c5fc8ba3174e00c41878da100ba0f941a780731ac60a941bc8092854b15dc01886e90dce389c3b1808303e6112c1b3827105490de606680711c5632e21a7cdab061e36841a78c1d00162fe410a83e5006236241bc8ea1000d0de62bb8215093d0d3e0668e130899001e049800700010c3e066844d00ea0fda152c59f00b6112c2a282db06f20d3a0dac44d019a06d418783f51b4906d620c800b17f20a946a88031042a06d43908e55050211341fd80cc836b368422680cd036a358c2d4800b17f2016c10a83dc869f0d3c3a182ac890f3b043e18e9c87bb1d8c1ee4419854a35442bb8dab0afe284a203c5210d650fee6b982bd05a50c3e03a84ac854b11340058bf9054a0c3c1ef84ad1b420f946d585ab0b0e1732187c2a5089a0c3c6d083f78b6a12b425d8e0c861f002c5fc83f7191600bc22680cd036a358c2d482a51b1206443f182a31e52113406681b51ac616a40058bf900b60fdc645802f042a36240c880930dce395c1e984930ec61e5c18686e91c060c3c1fd8dab054a05e42038d990816284a203c58700a6101a205c4791a81101e2038cc287ef1134152800b17f203340da8d6300b608546c4830f0226102c3738ead07ee024a205c113089a03340da8d630b52002c5fc805b042a1d8c72b879707a60c34249817c87f73b2422680cd036a358c2d482a500162fe402d82151b120c3c1fd8c8b005e024c3f186e705461d8c72b879707a60c342498e1701fe03321fdc2a5042a03340058bf91b7e044c6d785730fc20fde019802d1b32307405a8e32854b002c5fc80cd00e232e471282a51b49077e701805b03be00cc2ba86cf0576396420c84f908b21b8426b42a5889a03340da8d6300ea36842d4800b17f2016c10a82a51b560f9419d873107bb085c15180fa867708540058bf91d82024c019802d1b323b2c60e430f889a03340da8d631972002c5fc805b042a362452487b103161cc47608093006636642008da4854b113406681b51ac601d46d080711972003410a8587041a0bac7158d890f620c447254215819a113411b830f036b01cc24340cd87ee03320b3c59f0b850336152800b17f2315402b82151b3200cc74180910dce1d8c19d8d63019a0c3419085450f2e06d2066c0cd1b120a940058bf918aa015c10a8d9900663a0c04886e71e121d8c19d8d6319721ec418887db07ba36842cb8dab02ce362419d8d6319720c440058bf90316254a066c0cd1b120a940058bf918aa015c10a8d9900663a0c04886e71e121d8c19d8d63081632e43d883110fb60f746d085971b56059e0bf816707f6124c1ea40cd819a044c152800b17f2315402b82151b3200cc74180910dce395c19d8d6302e605dc03c84931b4216a41e9440b833e0332153c311123d0a9662a800b17f23914226800b17f208546cc83e71b5616ac1f18da107be0f542498f0119720cec6b18c5500ae0a943738f091a46061c0b383111b1103ce05880f2854b08546cc800b17f20f8c6d083e71b563c0465c803318aa015c6e84215819a0cec6b1800b17f2315402b8ba3174e085460e83f71cc6122c6d585431aa200c41528e6701220f7c20586d0854b15dc018859f00ae1ba43738e270ec6020c0f9844b0a8a0b6c1b382a5054e151e3a887390515150e066848b042a3074205897887ef0cec187cd630016391c5fc4215842a36ac0668051061e328c6d7833b1ac6167c0058bf90486315402b844d09163c442a885530b2635441fb872d1cea085a1fbc00b17f200b47138eb51b110c3e19d8d6300162fe410a8dab0b3e315412183df1d0e1b9c3b180570a8a3b043e1830f1b110cf62ae8f1e861f0cec6b1859f00162fe412180cd00a20c4465c85c3022615bc2bb85731aa236bc180848f041e25e46db8156842b398c06641ef8096082a0dac59f1b423c046d540cd80162fe462a8e451ae6322c0da80cd070e002c5fc8d8903220cec6b1823f005e315402b808d0dda3b0468487c3042a35440f78d99067a0bac17a8daf0b22082412f8dab0b3e)))) (q (q (ReplayFast.packedGroup 6 0x229602e83d28ed706b40d5804f02a10aee2e78e6883bb08f4596409d8b162322047c5cf0d6901fe4098b5b03ba01fc04e8b5710022b040238b5507c2023a04ec07f10262d6c15d809d15810aee03f81dd10262d6c02283fd165a08f470a8b42813b090c5a185bd1c6a2d6203fc81316b6077442582bb00562b6c002835b00fe0f7c04e8ac107ce0f945aa8b5916ae014c028843905322cb457d83c1117607cc3938ec10ed60ed62ad85f8813b06ac023804316aa2bec1f08b57163206cc6f88af102060ed404e890c876b06ac1da8b05030225121dac1ad095205d203fc07f011f001c5ac407f90262d6c0ee802b15b62b0403f808f076a2d4a047c08f0121212e2ba857716aa014c59646f18b36170a1dacec10f861ba471383b516aa15d45ac85c30b3216745b08b3316ad0ed60298051165a1ddc57d407f80ba016c02c8b5716862c142de807f16b10aee0ee802b10262d6c56d800506b615bc2a8858b0b1a16245aa829916ca0aec3788b5b15820f9c596826f076a1c9c75a8b52876b06ac7608e291cb22d641da809100ba01645ab807f16090ed61da80c713491bc65b28b2d16aa06ac26f835909d2010c57d8491061211e417b89b114b6031449c42bb965a2d545b284df06b213a41248ac100862bec248830908f20bdc50441dd835e06b40ee802907562d5c5ac881316b600144d58b5507c2001c560857515b600e4425846f05761dc43788801035e3a1c07b8af090972d644098005035e06b40ee89c1005120061258b5283bb00145ac89ab16aa100c4098b5b15b60d6c0f1829910020f7c1f08b5716661e3c5b081dd15e120065ad81e3165a07945a1823d0356001c13488a51096031440049c196b626ac5aa857515b600e40d681ab07562d5c1f08b53000e2b0412587e102fe06440a88afa800f103c00349ab8b161004464c439078922ee245848915f60bdc5b248b985e60c4c4644403835a06bc77e422388aa2bc20eec4551c3a2d5a003c54316310016201800516aa014c0238b2d1582001c08fc24516a5001e1ad829d08062d7c56d800516aa014c0288afb008e00ac4098b5916b62cb40f887271d820a140ee8ac103561004111876b16ae0e8c02e83e5000e02444d5811f017e1b5a3b5c07f0f1e1daa111cb5b1582088c1f28b57166618345b04223965a0a1456081ad000e290c0bf8183044605cc58248138d0e2da23b5cb0515e2040445d4007917207c2002cadb16be100c1ad829d09d6137c1d88579084a11244098285165a013c57d804515820ec401581ab09be13a477c8e211cb21dac3b886f70de2001c104859116ca124423c8a87138203140928004800f013c57d8045158200ac11b8efb000d38861ef83e707c638845ad4ef9808a2b0402783591df20f9c5ad8685060d3be60278afb008a2b040158e590ed61dc437b86f11dfe0014047c1071631001604780051df2033a77fc04f15f601145608efb831a2c62409c4df09d60ec42248adb16be0d6c14e88129c4338845ab4ef983662c6277ac54316452cce1fa84ac917701640c1808c91731c9c760800690b72cc41f18b32902710944f344a7894e0c7a201c35b053a13ac0d684df035e2d7c56d8813165a0a142018ef50891100e5968285035a06bc45c842516b22d541d4802903ca15645a183c5080a100c560826904762292409cadb16be0d6c14e84eb035a06ac26f81af03c638cc014844916aa109445d885b018a204a77bc1ad035e082c0f18557005122e60d681af117222ec0144ef5875221a40144e498a1a392204fc5bd00f6027a6cdc1db1b353bbe06581ba8ba7174c2764eed89ee127a775cdf700923b3a481c1d303b2240a111c22304d1191e2798d628c7318e4323856c9dcf0214086479989ee074477046e18dc21e62772c51d09ee0744770878b0a591c0638087b29dc7036c0e34ee186da03140dd4edb9242366e0e88998901721540e8880a9b2711942224bf19b262fc41f18d9a9db3143c36284188443088419047538d161d4a250c4a109d93b4e28a86a29d9f14541c84ecb827e0c2a764c3611a45158e2c485f70ac6193275ec591041d3ae628a8dc49d5b08741324ea18442099274dc6650a461aca0e0c14103811e9627985b90f493a56234879a9d07086c19047538ea61a52709c6711c2539d629086bf1ccf0e1435a4e478a123712722c5070a421aec2a04e2b8b7608ba712c0bd037d37b61be8dec9c2f01cc1164d4b9a961faa709c16d063d0a1e05e82869bd704fc0df4dd18b1a082a1eec2ad07ba11623a2c11d0e8936fe27f86948a8f09c42a34db1822e187e30f846c8ea31b0c79247398ea21ce41444daf8cce1aca2a1c543143e0dfc1cc85430d82287a6d5c741055936962c8858d0d4936861bf86bd8d7a0e62691c2710515150e69185429b33179427f86969b1313fc3d24d73823a11f26b1c41708593546362841c9a971e4423f4d41844e3a62691c92303b613245164d0b86d618b43494d098d8e0e725d1c5070a421aec1c186a30d661ad42f48ba299870b741834cb989c6111a651c58b1e211d4e3a987ee99171bfc349438b871631566e38694983b1a54213c379084d2fe620b8426891f0dac2478692974f16dc1174ba38b66054a524c23b1aa9284e1bf839892f30dfc49ac6c107311f8e6fb8515052a1a8a3edc3710a06176434a47b1827e) (q (ReplayFast.packedGroup 6 0x6bc035807f008211bc42780cf03ca00a40d0806b035a05d405484b50e9d213e035807f008208dc0d0841301511d3e0d588811092074c44e46f78e9e08dc37b85b10826305a37bcb17163608dc11c86f6901f2cec11c8b488f5f1ebc123824116551ebe597823d16891d3e11b8b1b1642091c37bcb15054e2c62375c881039e2122246c1ab1b362cfa243c43d1cf511be14b8e34854f011401b425f9cfe241212cc5830e9d07760d681af15dd04ce0d681af0aca159c01440cf96b607745a140c18b66182a01bc2931ba100165c7800504be033c5c3805d006e2df40608b3d007e00141ef8b8f035610345cc82490266024c04882590f5e2c8a12cc4c5000904ce0608b3d000a2e3c2068b990492033c5c3803716fa16041ef8486819f00141fa8b8e818300145c78259018200dc5be8005171e10345cc857507be0114565859d019e3b043e18b730496170a067c005171e10345cc80cf01820114565805d00560f7c0998090819f03040228acb001a012c5748101019d03060028b8f018210345cc40c1800a2e3c060825f881e2b2a060c005171e030412cc3f5170d0306060813384962dca060c59d006e2df42ba800507be0304745859d15ee017401b8b7d006600141ef81330dce3c7c048413380ba1d8c6f880fb00e60a8c10b8b4a811b0a8c04640c19e062ba201bc00508022e3a002cb8f000a003401b8b7d1dea09645a580c115ee01d40348071170e2b2c58683e517323b1c2c28e631dba2ba47888aff1742097c016846f0222060c59e823b0afe0bdc09940c184b22d2c77a803716fa001402a800d171e0304586806b00f22b2c5c383e517323b1c7318edd15d200b40808ba504bf398c2c28ec706b23bf41ad835904be0a74183857a818303040ad825916960d541ac8b7306360a9a060c03716fa2e3c0608ae902062c8a12ccef5006e2df4002807b00da2e1c56583e5173216142d885cd04b22d7a046c763042d00de77a8005001a007401b8acb07ce0f8c0198b99170e3c1c03c8b4b161a023459e823b0d0a2dcc5d0818b062206f2046c5af16be161c12f85cc806f0ec4002800d171e13ac26f806900da01bc0358af7170e0f845cc80371e0a3c5201bcb0d16960d6c0d5835506b206bc59e803715d203845b9831b053608e4188826313a100de59181ad03560d6401b8aff034605440a7848d060900de08181ab0366242a002c1ab06b200145cc892315d200dc5be808d1be22bdc77a83e71596010c0228aff167a2c8c5b983030366040c1788910811b37c401b8b7d12462ba40028b9906b606b40d78ef507c20f9c5c38acb075612b40148b69053e2bdc0f28b4b06b606ac1aa8b9f05920aa4401884f018a22ca01bc08d159600dc5b980a502fe06bc0d683a9005207945a5800517323b4478c8b3517422bfc2b88b0c811b0234067cdf115ed02360d781ad075200dc01481e51696248c574800517320d6c1aa80ed0202203c1f28b87095a2e7c16482a9100500de4918ae9035e06b47198b3d006e00145cc804700a22b2c57f8249121a10846f88af70162040402b8b23031a06cc04680cf0dee1baa391c7230eed24360288aff008e2b2c1ad8923035e06b4719829f167a2ba40d583591be22bdc080890d0b1e2e8418482f7122224c40658936921b06bc0d68e33167a011c565805115fe248c5748b8f03560d644868ba106120bdc591810703662442491c00517322e3c0608b7d1246010456583e71de9248e0028b99171e248c5c384ad173e16641d580c116fa15d40d681ab035e100c0708f0700521e3c1408b4b03c62bdc59e8061055200fc11e89c0924700145cc89231de9030602680c092472e3c1f283e115962df402080c1887639ea002cb8f1c4603045c38acb1e3a3acc5c780c11596388c5c38ae9000a09645a58df115ee2d9408089229d672e3c0608acb1c462e1c0d78f1b16fa161475985ab173e115407b8af69e1b01240704b65971e001457b8b6515963c3478780ab0992119a5b2c06715d206b40d78b6507c604045be8e631c662e9278fc10716452e9659e823b15fe2dcc0c8808d0dd21b9c71387631d6a025c5d0867917493c767638b7d1e370f8c77a4f0f89d60d6c0d6835509be06bc2248e330b0a3acc14f85ab0b620b2416940c189d6137c7868f0f01823c5622484609e1f01040534f0d86b606ac0d7826104c601fc14d804101c13c1e0d681af03ca01ec01449c193823952782c04b1e0706ac0d78b5f0522038277ec30704192da60d681af16d138762018e1c967f06ac77e81ab167d3c0628183710d293bfe5ad83e516ad386670c88809cbb01ec72e4efd9216074c4954ec3835a06ac7614ef98b6a3b7a77bcb1900fe2b6c0838103158201a45784edb8992119259fcedb12852bbe2ab85590051232659f845515dd10162c58047080a232271ac0451ded38862d88c169c33072c4124e15835a06bc1d4804700512ea635c86a096d3078c022802896cb06b40d789b11c660c025a6c6330d412b5e3198622921b10044864a8798660e4a52dcb6d07c62daa521c58309be17342ad86850d0e1a842fa4301805a00cc56f425586b209541808ef70c7e013c18349c19b7a085a4d8c031005a2b5a4d2c3df07c612b45c240ff86b60d540d780ff1c321e3a49cc4010872243624483c0917722ec2db85b3169d22ee5d485bb1699) (ReplayFast.packedGroup 6 0xe8c00285cf0bfe02a40d387b7092a082422587970546057c0608ab303be26ac5c04209969e1a9c5a8408d970a2b9c5a48b0b005a16a43dc8091173a1b9c04680c0830f00142e7807f016201c40398075015208240c38225170a2d2458587b901822e72112c075041201fc02a800d1dee02a411287311d8202440008301005a00bc0bf8ec315a108960548075016208240c380050b9e01fc0388073018208945a38b091d9a2e22112c07f016201c403980551dee02a4079802d01221b9c72b8b050f6e2d9a0c3c07f00e201cc02a82a3044a2e145a381870895089603f80551dee08945738b49005a16a4251422580fe01540c3844b1685061e03f80551dee1cc47608091000200b40c3420997160f945c140f395ce2b4c56c8aeb07ca1ee2058c07516ae03cc03f8055001a3bdc0548b5b07ca089403b8209005a024437486e71d821bd472b87c315e201fc03b80050b1a006c006801d1dee0d6427480b108aa095458785cf0b6e39a4305821d041a082c14080d1084217d458986390d4e188a12ac055000a163400d87b704aa0a9c10888bb015200145bc8b91172e173c30c8f3517290a9e006801d000a26ac5bf8b810b9e197473442558152258a104c59d07ca02a400281a7155e2b3c10486e90dce380c72b83d3089e114c57189ab06023afc56f422580fe00340028225060200b44d58ae2844b2bc41f2807f00aa3bdc05480910dce1d8c1aa835b0586001422a8b611686173c0608b67012e2d4a08fc5751cb103ce03a8eff023e0a8c4d88ef700fe015405480910dce1be457880f315b5047e03f811f00fa09a41128075054e3b7c002411f9dee02a448b407596b201fc03d811f06aa01d41ad82c3001a02a40028ef9013a09545a1409d87de027212acb61136201fc02a8ef704aa1cc4760809105a72d6c1f38b5484ab168c10b822385522bc208fc35500fe01d41ad807b05860154054800516b23be408f8b6116aa2d0c5788b5b15b60f9c749411f87de047a104c0011d0e061a0d9ce0b0d29047e21c83d6815300140d9811f041202a4560420990022d6a08fc2370b06047c0f181dd00fe007412a85ad1de62d840548237023e0774560807f041201ec5ab80730445095612a80a9046e047c0ee8ac100fe01dc10442a796c22bc422a8b5684ab09540548ac10b62082212ac2370b06047c0ee807f001a083400e80a91582078c1ad835506b213a418f820900e608bc16385cf0ada18dc3114209968608fc5a941dd8096077208fc0a91582047c59641b383660012067c0cf15860a9c56441b3815208dc1ac86f70b1a00dc149804f04120c1c34281b308de0b4c56441b389d606cc26f86f7046e00dc029804b088600340548255158e2dbc1258b8a84ab0a4c12a85fa8def06cc0548ac703662dbc0d98245000512d60288ec284b31dbc796418795aa061c56941b3815206cc55d81b3046e09642c680370526013c1048359060e1a14253cb1b04962c82237c4a708dd09660d9823704b2103471084b5048a08fc59544b5968a08ec5974259962a092459041b3815208dc12c840d036612d40068037019f033c40144b58f5e06cc12c83f5081a08dc3a789730f7612d412486f690072dc41248b2e819f092c06747bb86aa0d642c680370526013c10487bb05b11ebe0d98259081a08dc3d780370526013c16c840d0f5e163411b820906aa0d643ddc3070d060e623d7c7af169208ec59d47af84860924595446f96e2090c5a241b384b210340548ac903660b4e55f8241158506ce12c80a9046e06b40d582d3001a01cc2438ab7156a040c48581b31572132c6ef42d387ea2b143a78973156e1154566425988de0b4c2a1823704b202a42e08ac885a711bc71785430b82150c11b825906b60d545bd8ed7169208ec59d80370526003416989a51be20b22237c54308de1ebc7178a5a8f5f150c23780a9158511be11b835508de0a4c16c893b0731129e125823f169111be0548237054e033c7108a43087211bc11c8245157d11be42d8abc854f091c1258abc819f2b241228b3a815308dc05482a70f5e129c71080cf08de3b6c05547af819e08dc05482a70f5e203c3dd868716a11eee11b80a9054e033c3d7880f04721a1c5a044a78152033c11b82a7094d1d3e0d78e508def2bd45c28455173512d627584e509be13a44648c3a894f103c209846f8006091c5c540cf81521bdc11b80cf096a11bc3a7854288df01b40f28e1506aa0d642378e011c1212a4253474f87fa33445ba8b6d0f760adc3a747bb80da33445ba81af01ea1d3e22a8af2896b160c2d885cd08222dba067c1af019e36ec57940cf846e02a415387af16e22d1437b835b035a06ac1aa81af01da033c035874f052a2b7408184b505922dd41548805121e200c0d9802900862bf225ac58309691d3e2c1835b06aa0b4c16c82c91d1e0e6225ac4130f75033e37b8b0706b20d5418d80ed015206ac0d780cf02062b74020829501c1033e0548237054e1ebc5b88583168a0d6c1aa891f0ff61ffc109831712362ddc16485ad1de502a65a980cf06b20d54054806d063600341cb84b51dee1bae2438b58896b2484195891e88df2dc45b683e116d507762c682970415033e03f804103ba100c11b846f035a06bc25a802903ca033c20985cc896b1bdc1aa83970ffe06ac37540a98dee0d541cb8237035a))) (q (ReplayFast.packedGroup 6 0x13ec2608aa68ceb1784536421f85c218dc38241b5836a2434487821f0be217ac2ec83650cea198c04084e5093a20141c7875b0fce111e34a84fb0f75087e4598365121e09d437b84210cea087c331808109b2138c272849d100a0e3c3ad875f0e2e1f9c37e84cb088e02f40ef87b6888f112420084469207189432286930ed213ec4e34675913a0e1448180810cea248e1c2884f02be0d640f1830492071394481490f870a399c35884e51bc6227448785eb0be2057a487ce67113a0e142728de30d6209d437b890f02bd24362318b1f121911de332847692231bb4555490f84ea080c14d82cb0b8e190c2ca84091d522762486c365093a20141c788c98eb61f9c425c6ed14651c1e16f8028836b0e142ff86090c0e06d438386a70d5623242ec85f1109602a400082cb13b1212e4278dd90a26212a464c8b3070a181c30488c90572240c1ac8b1b162e2c9c18e83131435240e44e884e91930e14303860904ea0a6c0fb8b1919ba127442788bb91ba0cac4584707836a1c1c2f888b38406171c32186ea8e0f181c3048ced05961c1a425c36510be140c3e44707870a2ca424e884f11ba22cc45843bf84ea06ac28980df1b960a7c17d81c6836b181c30485ff070a0d943b786a70d560efc2ec85f50aaa16241018305061612ec26084cb06b20b7c23681b50e0e145c0a88e8509d91c1e70284ef0f9106d6383804903690efe23185ff10960efc34085c7109e13a41ac86231cca0c121dfc275163e372c42782e105be080c321829f077e16541858707009a12ec265846d036b06d40a848b3865633e242dc6430d11213e6e58de305c215b2425c3650fb223ea409c7831ac51b8e37187608cdf06ac16e866d870a19bc336880f9bc6374c1ae480586ea286a334c3770cd1200e39b833e8cd30dd453b464b85c20d721dfc3bf0c961652184c6690611200607d8c290fe703c44fe47e5809a0f223e6c5131a3610f4702424f887a118a116c06d045907ae37e8735021a093c05e81eb053d1eee2608a388f7317fc35b47b7817a1edc06f89a08f6f1ccc7738a528f5f118c6b7477b85aa33b23b7c4631a351d962f08ce68e9f052c0e3474586ca1bb2399c6ed130d1cc6304856c8e4f03246b1461d8bca187237cc2d719d91bde3038eb08deb0d946c487cd0fe20d24378c6e5071d1bb62ef8dbe8dd70ef42ca46e98eca140c38e8ee08dcf0cdc19f42298ada1964114831c8cd30d5c14f42a185420a7c13a82d68cb31984334856c8c3b03241454619881e2f8a156c2ad0e821d62187c645061d16b62b986f0812315fc04845a38706384a2bdc0991d4115c60e68eec893f076c481427386d2127a0f0c1e104e5128e0c28570843f0b2c10f449586da10e20efc37103bd1236292848c819b00fc75b406780ce0332243c4fb1a15102e01e840a851f01ac147446f86de3662226c50f08990f1e03c8e7085ff0eac1e3406580ca1eda074c2ff01d102c62c780b0806b014c01a44558a2a1a82229c07b0fe5113e029857a843f0e14304821f1bd1112e0e38ec51b25110e279852c8873140477744058a020e3439b8eee87df05240e3430f85ba3a32180c3710a061c5c3f381b90e8a1da2169c4fb024e0dc40dc42a784363a620bdc52102f509fe1b0838884df13f477041878a02061a134c2df03e50956333831e8467146c3f2422586560cfa111c1d90a5d08661c0830e841318fc34f41f3858a0b1c05a86ec83bf140c0dd41dd80e63a220d3c5f302b1061e06381ba82cb18dc2b6415f8cc63bc208ac06d0e6500de022825d006d03fe2c482ba81e700c42bb87e081d3045430e40b180a209fa048c2f703e501fe2c58938805b0c4410c40078b0200b2000c0b1000201bc1fe807f1c3900060008ac116b20244002840516ae2d541f08006812302445ad407f801a010403f402d807e00b2058c00115810236716808c812313941aa867f0d0e1aca046c03f0b02395203ac01d1ce500b672c8df91ca90006409800080571c84784816480030014016800107be1964169400196b600b403e80a9000a06ac0d7807507560004015803300623c1c04680b101d2024414b82328123162c3bd4001805a0014000800d0dd500060008075012200141ad83551df237c41614091800201d4016807d01520d6c1aa82c516862d645b08091009609a41fa80ff0446291a048c4870009000603a800100f637c4578810516310006016807507563c1c0248afb015201d41d58f07005a012c03d8005035600043748e031c4e02440798b330006020c14080e681e701ec1d58f07009601f41ad83551be20b1c1378e5c80033bec00040b1966209b40ee407580ea00b2048c421023e023203acb5700ba00140d581af00ea0014375859d156202f405481a703560134025884b16aa2cb404880e70502020c39087271cae38a41e98e59082e147c75f4091800a10f45ac408d887a10fc5bc4075805600cc0188b55165a10fc14b80e8805b02c4016807f06b60d5403982c501f500b603a8eff016200142e7807f00e201cc03a80551dee02a404680f315c22d1c584802d01221b9c3b1844b1d9a0a8c0608b8881e702a477b807f00aa01d4058807300e200142e78187011a00340af80f30d4e2bb20afc0050b9e03b4054802d01221ba437387631cae057c581844b054603045888097160d057e2ce83d30a3e) (q (ReplayFast.packedGroup 6 0xd8c3f0c949065a26e238ac3650d2519c60558bda85ff19c435b429781f61fcc61b41eb8c8a051418541659182059418540f390261c6a04acecb038e0a5c352408f927607ac31f817f0d720e1410486a109b2144473386b30c0e118c38a808f012a17e42c684cb03460bfc75480031a0a344c0798bd28e2b18fc35c86a10a2213647338463070a1acc33286070c1213bc26d820908aa39243f085ef1352248c42f88ff120223ec0d4836308d2031c0c384170a3e2b9438a49c18c12181c42749b18c7e1ae43338eab0d4124ee49d813f1d9e07aa4d5c5d9051524ee0f586b912761dea047c30b060e16341a8808f0bf124ee0f5863f0d721a8428884d909b608243f085ef0bd226a449d885f90be21740af86af0d1215bc2d5856c93530a5c07183050042008c1a8815f0d65269632181ff061507ae0f58a40930f07f4181497388c633ca4b1c0c71b6924ee07d87f31466031c5fd48dd82860c0a3d8c363030d19be1098a1a83d724ec4b182dd0f6204fc181859111ba0e040f5889d12e6086c337831c92e7082c02589ed038e1bd42898a3292c724ec0f58365100a0e3c3ad87e713da362471e8a32927707ac49cc9ed0dd22682481c6e9137123be13d835c91930ecc215426986a20d5c13448bb83d21c1a3dbc6ed14a507ae0f588dd035612741b287b7100a0e3a3dbc1eb027e24341b288c883d71a34175800511ba07ac402849d08ca2c7a0f5c365071e1d6c0f582dd0f6d1b360ad831e83d70d941c7875b0fce23740f588b113721bb44e18cdd19c60cac36689a891631f9c38b850303be379434a41eb86ca0e3c3ad87e70e2e1d7c34682eb000a237413a82cb0ec204740a28dc9138e26fc4dc89a909f61704044832b0d2a17640f5476186ca240c16588c1060e0c2c0f482e105220a4c45886090c0e1d82458c36512060c1c0f4884b118209d437b89390cc6057c2e688ef117622c42e08cf49273020423284d9197124de58c849c836b1f9c38b8503060237240ef87690d2a0d5c08e80bd0c4a06d213cc27906b924c6101864306091b8e371810a922304746e4490f80d2029a486c0df1a6d06d62ec81b491bb1a34175800501f61fcc2328c2e918f0f2c68248c18406190c1854287850e071a459c4fb0fce1a5242dc1ad05be372a3f0c20102860c2a2f2cd5f196e0c446c343799b120de42f247bb828e3b8a3b5cec90ecb1cf438d475981f61fcc615472781b200a2389c139028e00a2353c0c71025179627f85e50e4d111e01180f6819b0ddc4fe4005819a283400284470cfa0d942d68669071e1d643a086a68df336dc37c46a78cd21fcc07d89fd1436181462382af0626315a2d6c2dd07060c7410887f313fa0ddc71886050eb21d0415744478fe603ec62c860513f900160668005032f15447854005941a033422386ad0d4e065c16a8def000a12ec2658764800b0b541ef830d05ba0c7c18e81e50b6e01dc11882370b9600146748ceb19ca18542cd8ea70b59087e18383050ed60d72002c3650c6e087c3f886e51c62295c46385e10ada00142ea835c832f1ab4353871306ca17fc334838f0eb21e243ad87e70f761bb43ae80fd0ebe1f2c25d84c109961d9416b81f70eae1c1418582df023a065c3f0829f0bb2183a0cbc36512221ccc54786f902ba065a3f0c0491e411eee31286450d26133c26684fb14f603c422c471385ba0c7c18e85b700ee08c43418756826716dc0f280ff0ada09e41ae829f009204ca37cc3650e660cb454744478ef6111c2e586f88b8f084c1958d52888f0a041b283df088e1a2433384c1099619a41c78ced0eb60b5c3f3823703ee1d5c376830b19920b7c51980071b6e39ac68144478cf212ec2658b291a5e33e42e382dd0706111c2db831c8b8f05dc3898ca0888f0b741c1835d04f2182a0dacdc3061503360668a0d036a111c2e3867d088d1ede18089a08e0b0d5c18245c788ee0e141b285c7100a0e3c3ad87e709821c142f089ec8ecb05dc66e8ceb19221c4e18a8a1a843f1894322821e8b8f0b7418f831d00ee1a0c2658e97060d111e1b286d9100a111c2e384c1071e34a4690875b0c1a1c4a223c3850d621b64402889d1cce139427183651bc60e3c0af875b04fa175c3f385d9088d15be1708622843f1a4434985e109f629c2066ca0d0c0e06d41b280cd0d4e087c2ec85f70b12163425d84c1099615bc402838f0eb61c4e3f387058d2a13ec51c45959352252419b8cdc8adf0c2c1c282dd063e0c741dec2271d2d087e5068705036a087c1de85c70c86165426581ff05b215ba12cc25908151866017819104961f8210fca0d019a181c30481b5070a186438984bb0996087c2f080051bc6339c159835d05c21d8644e856c8dbb0c14183804f0415087e531896d0dba29cc0ae8db3065a0b843ae80fd043e065a389c3650c4a18dc36e85e1000a1a446f187f10ada1b9446e8375071d1b7645f88c10ad9186635381b5070a0b7418e82b90436132c2b7c76512da291419b80850c32359210fc11d060d033638284210c0e06d41ef821f0bee15bc1de858d0b06033416c82b904d6103c68d40cd9a7635ac6b68d71019a00fc12386dc8dd71c4c3b0421f870a087c38286070c1206d43db85c70c86216c375866703fe132c16c8d751ad61784531832d12d91ede44e88990ad91c162ff81b506ca1f6453685e10f92) (ReplayFast.packedGroup 6 0x1448880e6930b049c5d8493b86fa1af20f7c8ef03dd24e61b082888e63181c39848f786c20a2a46ec00d02a11b3636686a4916703ac49d4639802a18e4183804f060907be78681ee8cdf0b1c16280731cf1184e00b800d01c915be49c80e1035e0d720fec1fd11b9139e285844909ce1242146ca410f6e15bc1c0828d0436112a146c66f0c261edc2b7800507020b7416c844b044e06dc58c87b7000a0a3432d8985179622cc673466f8cde184e2b787b707020e6419d82dd0c2623dc33e831c91ef06ac15a48b38bc223da375c13f03de37aa32fc6eb033115be00289350cbe298c546836f100a17842b7838f089a1d6c4598a928cbf24d44c3865f06de184c2268a2712be28e4402832d0bc213ec1c549878cde24d63db83851269261610286cc92fb09ec06a80ba92df03940e3496d82ba28f2102c5890bed051e0a382050615259e0f381e50589252674f869092770c0c2c8820a8c6f0b743218637045124e61ab827b01c201244c349118a22240e31f8ba891f72f545e4823d178d200640089ad018e29b247bc96d010a29120a6c63f029920060628e908f77144c3dd47e186c20e3a3dbc0050f6e1b043f047eb91ee23ec01441ef8b2207bc18147e1800a284c3dbc2d510011d5e1c18dae8b230c0c2c883068d2f0dbc1458e9f0d2d1c1631f84548dbb047476746cd860a163436e466980d2028a237c36f08de3a7c30e465f800a27b2309c005036d15be4818a628a03091c6aa41b7927229020bec6f9179a33341218cf48153069425e817c800b001405487b7029b1ae422a40f38fc633b2054c00501e61edc1a986cd0ade26ec054875705ba1f844b940f3800a1c142f787b706a602a407981b704ea07dc16582990eae05341a882e11cfa038c32f8e0e836f03cc05482cb04ea07dc14c87b70d9a07dc3ab830b05be1faa079c00501e60d8c3db835301521d5c16e8669071e1d6c38b861281e7001438285d90f6e0d4c2b780a903ee2a6c28080c701e606dc08e830a8e0b00143db86cd01521a9428681f70eae0c2c38282df053e1fae02481508e67119c68d410981e2042237dc27505960a6a309c363030e28ca2cac6fb0219129e27e8910843f087c69c8a4917c9087e3098243049234c2054c0050ade1ccc49d86cd0152001431f835312e502a610f85950152293210fc63f04ea0b741c08305043e0a4c66b40a99302129c526849d09be1fac054493b8e6615bc16b493789fa0d8c488c1270371204e14883028fd7176431f86a48fa7118c67147b78c7e00123b0c16b1a811cce2b78cdd0d9a289c4af833713b11b362b7866f811e289a32fc2c300460aea309cbdd047a2f822ddc201122116c600a802702a116b60808c088adf0014363856f000a0e641a8863f04120a4c182456f9a1200120dbc0c7036d08be1b88186800b0014117837f144d129e1978a8c88d70dc46e4440388d6197c31b856e8427084c66d422f845e16b21dbccdb062633e21cbc3e117d908be36a822e86370b7418d428f828e03640df428d8146353402181be845f00141178397144d08c602080a4845f184c366828f045e27641cc82dd12620a3418f85bb0cc219ec118806d00ea09e42538aba851b0b7403b8e3f0462100c1db828c8807157c16e85b1051b3aa4100828d08060d722d8c19d06060a345b4835c845f184c1478e1713b208bc2d8822d0eb21fcc5d5824b18610a3e2258613051e276450d89fd0cde3334197895e8e4f11b4276428f8d9a184c1cc89d9097a27f450d828f04262c5a147c28f1436084c6668c8f062a19f466c428f8e4e1d8414787331c9a08fa3b0ce4d06051c9e16f817d00d61c9c399c66f19991c9e34386f8847f1c9c122823f19751c9e5e48239178d1be637c8241047e2f5237cccd504962f2217dc2fb06b91b3630982d6876f0edc10088128c270b442d6c005144d112e16e8667063905e60358178836b0dc40da4269974e38ac358419580da1f4a0a5c0d30e4d00161c38005148104ce1c289c0800b023c1758005029609d409981ab032a07dc165829b1bb6037c06c8e530b0617d42b285670b9e09a41dfc3851b9506560a581330356023c0ca87f10dca0efc19f4195811e052c09981ab032a0efe24e8594832b023c09982eb000a02ac0a58365067e1d7c3ae87cb01fa06543b087b6832b259c3998985070a0efc2e085d90c25052e099808f05d600142d681f70df20b743ab8303023a052c1b2844b0fd61fc407e86e51c620e3c4b78a7906e6021c33386cd0329112e31286930d2213bc27f84fb0bb22a9c06f844a8df3023c1b281330cd224dc1c7875b0fce1bb437c493785d600140998db708ce33ca2d6c08f126e165433385ac926f0b5c66e47b78f6e29444868087124704740cd491181b20a6242fc15b1ba91d3e287874e9027010c18145958b2a0cdc1968a4a8b2b25f41958966826704cc1c2859505ba127449b84e50cce020415c831c8b2b04cc04782eb100a204c3ad8a41000a16544a489bf0fc2021c66e8bcd059602aa2caca4106ca1f9c38b859511611d860428bcc8b2b0d8c175800512221d82099c08f019a16540fb885f05ba199c1c189310eae0c0c18f831d0c8a18dc089807702a205d400a852302661ada42fc0cd011e204c3ad8a4106ca06d44d0459585ae33742ca8363071e1d6c0da898d066e2952409c33f071e))))) (q (q (q (ReplayFast.packedGroup 6 0xadc102423f942601d4159823f01ce16b410281ab05ae09d41ae82a70b5a36dc5098a27141a0d7c19f875b0fce212c52042a788aa03a4153423f8b5a081411f82b79b6e1f4a11fca1300ea0b5c36c86090c0e0ae47748667040a08fc159c07513b1081603a8a130b5a081416c8a0d13b227b40f68d3a84c705ac1138320840b17f419c81be83bb160c2c4868882331edc50d407580ea0e6c08c8e8109961aa208cc07519d9040e07d87f3188501d62d68a1300ea04641c282cb05923a0408186b10d660acc15c82bd0c0e13642718dc508ce286c223813d03ba172c131846507ee04145fa41dd8d12132c10286f908ca3b442204103913a3a0416585ad03ba19fc2238e3d056e113c08189ed144e290419d85e11b0e306c21e8d8a889f132c2328c50856f144c16583851dd20adc22784e30d69111e22384630bf6369a0eec6630cba0e140a681dc889f132c09e8dc508ca113c2b4826a889f113c107858d088115a604c8f191cf2071a164c119070a0b2c03a8a130b5a001416486b10bfe0acc23389ed144e2974402838f0ebe1f2c52084fd8bc2183a233c3850356115431d86331bc60d7427e873087ef11942f242c982320e1474d8a1300ea0b2c2d680050cba198c44e81dd14360fdc5138a5d100a0e3c3ad87e705922904243875887ef05dc3db8ca083bb06ac28a84550c76378c0ac880f0c4203a400f801112dd046603a8a1302321fcc0ee82d50b5a36dc74084bd0996286c2338d8718a236a41fb85688bcb313c33a8c4483bb1fcc3328e8105aa16b46db84cb08ce286c62881dd07ee179233ac313187d0a9e28a86751da5046650982d50b5a03ec3f9869880eb16b43a583830cce1b64755885d05723a0c18e844b023207a41728075033e0e4203ac6090c0e05d41c8801d001a01d40aa85c9054e1a2242ec6d91dd2284c2d682d50fe636dc409c46318a11a666db86988f6f25b44af46f99d7a1a1413545ad8092284c366458790ba073c47342978c5a04bc5df404999da012411b829705ae0e1400287b711621ac415c82bd0c0e1824409823f9d36001418e832103d20b941718b39046e08fc14885ad0df2161c2b68015041916b661585ad179908fe11f8ccd197e08ec59c8bcc9163012414b80050cce204e0738cf8852f1edc166829690070ba41ae48018bde18ec34f47b794261edc16c86cd19d91ede50982370d9a0122310c62105d11d662618a388e57162432647058996150a09ec513027a3b8a366ca27039e268235ec365064a121c6e38e5a8b2b04fc4098dea87df143c06c83ee86cf031c2ca8186864f049c639428386ce0a0c17982ed064d19d614a81c685f30d7c17c464986ca1a5231ccecf1dd605522f6c4bb08cd111e2238aad0bc629d2223c5df0ce9012602489d883f70ccc40182728093012431c864903f60b2c5138a1b05920c9466e41f983f217b20fdc2cb070a09d410d82190bce199c18e832103d201c422382cb070a09d410d8219063a0c8417280710e6239e40fd82988d5311946b746a78532173c2c685f48c9319243f980fb0d33118c61740f58042006c07a464980921924339c6b9034d19264d08a41000a28341b88649019a0e3c3ad812b0eb119b633386b68c93289c31cc63913b1190636082a48c73012431ac2d1073507be1b881ee8bdb037414c45e78596086c1c08de88adf119468d4569862a32da288cf1704c90b9e173835c89fb15a401382e8891f18b427d8129091d13ae1b586ec88730a3438e848684cf078c0f282668833143420c41b785c60c7a024c9ed00921ae40db404980922682164c00514190ad62888438809300145068049036d055e2ff82c88093031400282b5182a33e402482f505e234b4664863b09d5012660a8c730092038400f84c302ad0ad60628005182a33e415a8c73025e049417a898b0c7a34b2275c04b041d10e62f6863b0d390bfe1c182fe82b314440ac86a10bce17b4708441d9a461d9421c433b941a0c9450d42b580921caa095c37105690486090812b0db50c9e3aa87f10d210ac611382c2855f1a9c3f6410f8562043a155c2af06920aaa15ac7170fce372417a8768854f190431a8730851b0da427e812f037108be1ba838c83fb0dc445841ef845e1c7437640e781ce2a041988a8c81cf0c9c1958a84811f008400980e2800b0a3404785150f6e039c1c082dd0356001410d831d0e0a18fc18281ff03f90016002828d011e145407382dd0c7e1b32047c7b701ce0e0416e808f04360c7433e81ee83fb1aa46ec866c83df0a340fe85110839023e00287b7051a039c16e838103de023c16c8c07100218fc28886cc811f023c00287b7051a039c16e838103de0cec1cc81fd0a221b343248699054e06b42758449006a39ac18142a785ba144436686490702378c32d82b5063a0c6c4598011001a18e4339817483fb1edc0738381000a0b740f78972811f00143db80e705ba0e040f7856f1bda0a9c0fe808f02d605a447588e7126a00a456a88ee8adf00143db828d01ce0b741c081ef0d7a001416c808f126a301a0f7c98701c215bc0d781ee930f012c024830292e700144b940e7851a039c6fb8005120614444b9c80108c6303249aca69018a26ea073ca1b126a0a3407385150c7e1a944b9843d130e26346794935926a289a4b9c935130e289c50d8973131b0cb44af40e7851a) (q (ReplayFast.packedGroup 6 0xf945e781b105d610e447f80490072319a024c027002a068c0a74039824a130c420402381de05f41ef801d03c20f8c1f08bd519ea008c05e81df1e321c5c38f8c6d0f521fc4297876905ea2352011c0ef03c20f840be83df07c62f5467a868d004e007400a8023181e00e41218f19166a02946368c9b02fe044412c87a90a5e235440e87eb0872012447f4259948a04ac3b687e7148a1da42be83b8848715942ab8421084a17d468e41e181de0f7c1d5817d1a0e34441f38bd10756007400a867d0d06343c6788d0d014e18542ba81b1075608dc0f08cc104ba33820f0c3ab004e005401f82f31d6a1c943e88f2d0c623704634417d875605f43438d1082fb05f41ef855f0aae0f8c3438bdb0cfe1a146978d2d0b9a33e411b826104b6332466d83b7007e1e5c6de8eb482fb0ea43438d0282430f9c1cb404983620484341804882430eb41d483af0a161244224811d0bb21c7423540ef81de049c09088ff08722352093ca13163e14d468d41218982220a077c5030726108c0be8127073e0eb41d487a70f521eb43d987410f121c5c3f38a450dfa1f2c23581df0ed23c0408e80bd0af218942ec87670ee2139c22487f509be205c37485db017e147445e80ef0c52185c4688309115e048407886050556042c1218610824322f41b881a90d1623140f082cd093a1d54472837511b103be2be82590f6a048430180ef07a2116a211c12708461ea438b87e703be109478044238a060e4a0bec52f024e220c3d48a45148d049e44184c1024e108c29b842711fd049e29d888308460dc428181b10abe009c00e8015075a0ea4207840d09961304093852f02a220fc40b851d0f521ba40d988bb0e2e22f42ec862503be09cc05e88d108920c2426f817d115d108e29d85371106140c2af801d075a0ea421c842311aa147429687a90e2e1f9c23581df05a61da4780811d017a18942ec844909be103c20684cb10661fe4374882d061220a40bece6102f9108e441850303521a2c29e851d0a5a1e9c3d487170fce11ac0ef87691e0211d43cd84231075109e21388f48a7b220c1b88503024d109e1b88503131a1bb42ef84d3084d14de29d89cd075214dc29e8b1d1bb114ee1d48cfc824f12ec26284cb0982240442088ff08d2049a29ac53b0a6a3762093c4a7024e1c643c8847c90770b4c265883a948f130447a48d5903a001446a471d8e3a3c02522c7170fce11ac23c8768948714846ec4a138a7e2ca429985391bb127361d48d02939311e41dc43b58aa20ed24d3c129024a269a4e0c36f0bc213d434a42cd859a07f24a5c1cb129515e62bc89c0888f0fe422349c18072270202ecdff0a5100be02e802f0322024a4e3c4c50842118a34ccc270d3224aa4e2c2051d0224aa4e1c07b1665102e1f0840a9383109472c49bf966e262a4dcc48b1a8d26b61fb86cd125526a621e895f144e072c4d042c189520b02129c06d008a094c053498d8bbe06ca4c5c57507c23a72124c8fb0492090c65d4973839e061a4b7c36f0bc206ca4b6c5071aa115fe09381cd08d61e2c11941f5807615fc0fa42bd857a27624b3ce4b0f2d22a645488ab064a229a49ac2391ab110462088f2e8b5316a47374195861a0652484c03f03e923be16e893091d71c5c3d4839291bb006446e48e789e2146c6eb8319863214a2184c1f7061122ee28185271bfa1da2384c2dd0e1122ce1b285e118aa1f82458cc330a5d21761c286b08b5f16bc1ea4713890e18b46a546f78dca0cfa0e2c1ab038915c61b1871284fb09f437b409180760242255c3690ae10d6e1ad84ab000107ce4b381f28ea70d943a941b389ea06ca173c1ad05cd212e1b786928e270db438947f380ee3a5a3f2c30103be0d5c6dc444f802e0034070443f887e113a029c05307851ede29787af98660cfa3a5c01f0022039239bc11702a11b8e0f186e28e4f1454352471386e229aa222c087033110161b6840481bb037402984448e0f05f44a546f986c606ea371c1e705351aa627984f1152d0ace15989188b0b1614788441d89ea13c4550405380a6107234cc525184e24140e6890a85bf0b7c17087268ceb22ec183830503c61c4a310c1e303ca09aa2f2c5e51231127e0f1849e8bcb242c24a89248b5b031c4c845959442278c24a89988ad313d427b84f31389138e27a84f709e2272224fc1e504c9119e2c583c0889f162c3f24101985e30340808bd2888f01bc02280a688830324062899a887b149424f8c21122a0734484441d809a0144184431b80e201cc18d43f79b3624840e9890a867708e465e433989ea13cc51a42e389ea13cc54e42c98356378c383835c857b274c0ed8916856f273419589f28567362449642a786ee38c43f089ee847f13d427984f1155108162928e81120a076449041658dc60cfa0a5c51b0931040e24a87370fc1039e06585e3083901d60738a13000a3a042d68e3d0f5e039c50980051d0216b46e284d9027e37ac03a889d05ae0b642ca82911cce07a4303860902c9039e073838500ea284c16b810281cf16b41028db70f5e284c03a89d90296039c10285ad1b6e28343f18a13144e0d7c4028a410dfe212a0a5c2a7142608fc44e8e810b5a06ac1028de30cce3aac0818391026a052a153c2050b5a08fc5098e8100ea22740d58de305ae09d41ae82e30297199c75582630296381211fc23f0b5a) (ReplayFast.packedGroup 6 0x12c4009801b0a02117405281250cfe1882092c5670ac20492280c4c508c112c60128013029e078c4138501114d028e2b08559046e028c26285cc81471324009801b046e028c0f281e31cfe0922092c6b3024a1aba132c26510f910ae37688848493092447d8cd504763312208c5610ab207940f18cc919b608f411d8d2119da10445ed435d8ace15646db85f50dc50cee0f281e3014233b466e8ccb197a1a0433d8ce9117233aa132c1cf108905ce43085e1109905b60f280130036078c288826682a3227c31681e518f205fc00d80250d7e05ec0b9887718be057418b88910cca3232092c3850c15041e2438dc70855001e25f855900261314788802509920554362801b03c6029431c808f020e20dc092880d10b207246338bfd1762318406380c5010a001a083c6c50992009425f8639011e1314009801b014a05442b084b707b61564788815503c605b441887f7103e04bc132833b07c6319c0838bfe867731a40838c0082db078c0b6812904ca0cec634819318fd0cee1f18c67032631f2132cbb9176e2ecc1f08bbd0d0a2ed41798bbe82db201c4288087039226120a8c4bf1115023e009802101c2069c04740f5802600940f481e3060a0c0c3228150814307a40f1816d0c4a0c14438826502da0cec35881e305d60d7405086a301ea004c01284b102aa1c4a07ac26506760d74050801b004a05d407a46c38356378a351cc0305e630221aec26500262cd407ac1e302da07940f48e9901ea0d74078886c86bb30ac1798c2484cb0cec0f181e504ca09ac0f486a305aa0e041ae46a383ca07a41bd835d8cfe0c720b6c33b03ca078c351837b07021bfc19d835d0d460dec1c081e502da0c8433b870082db1c2c009801b014a05fc18686b1067608dc2b081e903c606740b6830307b61b0c3898c0917fa302c60182f112cd1c4e009802101c2373407246c383ca078c6668cbb0d86318a385c6a306f60e0419d85cb0e030b5413346ff85aa0992361c2f110e11a8e1ae81e503d219e418e435d99d2008400986b11822038435182d5164a079c0f4838106b91a8e0d586a28677218c358801300421b0c07081ab06761a8c16c433b86763372361c1e503c6300c602823918111ac643480c5019202f44228dfb11091a962f088428d470dec6f142c7817a0b1c6fd8838867707940f1833b19950b1e40f80c51055086e10d8e3685770b1c15d82c28217042c380852c80cb0c5403246758d1613ec36944d58852135423e40278a42009a00fc51b094d005600f8019002905e60bc8011166919661b28c55071d18f629086c306fe1aca31bc5210a0e1acc0a986b48c630c541888d568c2f32a41898ca48ba301d440c450d85e2143226fc6a109b2137c3598de302bd0496465812510b108a62ad82dd0aba15441144035861600d427345cf969a200435185e9015d054e2d986a30b9e054a0bdc66702f516c62e785b5015d019603284971ced15f6026843f0792163c352441f8ba202e420f4015802a19d2164c0150591056600a81588adb005431b4565802a1cc2099c0150265157e00a884e8aaf005440741f3802a07ca0afc01502bd0aee00a82ba81ff005407f4229802a08a229ec0150cb109de00a8ba284a3005413b4245802a39a20a9c01502a502be00a856c8053005401440938b3e016c2bb8245006209442a2853d01260ca405781668a7b15dc3ba42518b3e15dc122870a833f148c33286ae80f3067c25480791d2d027e128809e888f0974223453b808e0f0a29bc325045d14d616580a684b701b412d8f268a1b06144a84043808601ac0ce80a4863701b412b8f26856300541c0827505ba127442d81af06b6261c014831b056106060c08c93179a060c632418198ba2ed40c08bc28a03269c6308c6f05e63192255c0111d75129e278852c89231e443c0402389ea008a225c36309ee37d2215c35f06660e32212c5210d5d0ede1bd874c8553336469382a918690eae28e896e86db0db4253417d949e05f411c850087530dfc358432789f611a4094871282fb354c11e8d668093090c25540278d7e150200ac979002a009c02484c91c322122093c377071d005600a81271139039e1b680e6804f005444e402386ca37d200ec3330f5e088a00ac3ab075225e44408015003a1ae445183650a3a26344b788891b6e21aa00ec3ab104a009c00e8d1b02fa220c25d840f0a5e05d45ed87b31942062c37b4015875620944248023076e228c00a85b1064e223a1d4c82503ae1ffa0bec3a902fa340a1dbc6b90046228a1d7c3e517d50eae1d5897911010eae265852508ca12f41d58425112a231c4414015804e00541d483af0a1a18f41db44278f061eb2212c1db0ffd108e619838c87a31f3476943b98c7e1b1c22a43b79c92053c24843ad83da34d21cfc62d18dd07ee0e581fa872f1bb42ef87ed0f0610aa12ac2dd07060952166ccf1179a0f9467a42ab86ca322a130c36b0dfe121a0bec3ab1a2205f41f08d2084b307dc18542438f1614ba0f0c7a90fce121a077c383089501260d58509148500e6699811e8047049c07783df0756007400a83a902fa008c67d8cff07ca2f3c05383a900460eac67d80ef02fa33fc01c852f0f521c5c23583e5179e0f7c3f38769009233bc0d08c950946333c12b8cde8093007400a80a48073235401183a9075633ec077817d19fe))) (q (ReplayFast.packedGroup 6 0x1661f28d0f13863462026c48b001d011e4dc800e805f00b4007831b19d500b60078ec51a5633dc2b98cd90916351c6638047005a024c64f8bd9033a00ba023c00f0916351c6638cd919ee00ac7628d2b008e2f641f280311a1e3ad403c8721193e1d8c6ae404799b2003c2458cf7034600bc64f8d5d0e5a389c023402f80a23c442ac811300d600bc0144047801e122c6a38cc700a2328c00586d1005607c40268c12805f014436881c501d500ae67b8237001e0144125824704822f646638cd9093e164c6a381450419003e2588d1f19d633dc015800f046e092c123824117b2331c66c80471da2127c2c98d470416083403685350e1208b2007c00f1a1e00ac02c8c9f00fe33dc67584b11a3e31c40178d2b0c32128c5ec8cd9008e0452017c02b001e343c67b84b11a3e31c4768848917b2351c1f2802f0e46331a015c00f1a1e00ac67b84b11a3e31c41ef840917b2092c0178ec10f86351469586831a5d016602c807f8962347c2bb8573198e1334695405999ee12c468f8c71001e343c30c8bd9008e2cd2007ccf719d612c468f8c71164e0fc40078cc7013e351c66c84891a56128c01dc2c1193d003e1f88cf719d612c468f8c710076091c0078bd9008e3b446958b35193e128c0c28cd9037a16f412b8194801f00ac67b84b11a3e016466c800f012501661f88ed6805733dc67584b11a3e31c4593859d0b3e16646878cd91a4e0fc404f83c708a6334415c8cc7193e124c5ec86ef0eee01640c18111061a00aa02dc4011a31013621d8d18801f0f7c2588d1f047a084402d83e51a1e346404e800f001a01345998c1300fe1c843b18217054603e4154407f98e202440f88d2b00fe002a04ecb27013a002c21b8281050a304c191843b0aa236b43098711090a11441ed4437813a002c2588d1f047a31c401d8b2701061c843b18217054610dc2da860b07aa154c25283c48a23091c32b44cf9dae3362266c4891a8d12c63438d2e8903103c68c44378c1a349a05cc0b908661ca21e2c3c51e2210dc218848109d9127e0228d48891f263c4a589d280c7148c33286b9070a1aca016c06300590d76047835c88df0734119403d807a27220f4c66703d1005600880148827072c49b437b86f638da12dc41304b510d62c0890885ef0d8c4b941f585ee07d20bdc6bf02f5107e21a841e87f30fe43874283850a0a0a016c2410059119e1c0856c80a7119c02942df86b20b7a22ec36f0c3911666cd86cc88471ae420c4405828224321eec37f0d823a6a1cfc377099a133c22c83dd0f1a0d043784311884614aa17cc6bb0c6d028e05182c685b70a8c2b38561059b182c3028d28811f1fec1cf8da106220b1c0474109864a0b6c17c40c79bba3362047c0c71bee02f4361810906c2031c3618311011e21a46db82cd0fa504261b9838f0ebe1bf40848395870a21b21b4c4f706d20d4e1ba851d1be9031e0638844861718fc1a940c7873e0e546d08311071a13dc1b180c711d606ea063c1e703c602f406380c5061622121cfcda110f90c2e1858868872b0c4435c85d0871b161c0ed880a81e70c94202408f9bee159c2ac808f01e61f342fc408f9da6023a1b4c853018a22d21a7c369030d0d1e236834e8677258c3d8431192da001a185c5f3053d0b361ca82c706e622641c286b910fa079c0f1886d113e0d9471884f50eb619643f385d908560a7c6db80bd04ce2112163c87d0ff6076c44c426786c60e3c3ad8717037613dc44c416d86e2074c195838c81eb0e1c051c0a3099203d2094ca87067d038e11b85590026006c0f1816d02fe099c24f85cb01c60bac0f58f1102523c64185412983ca078c34086771ab234ec6b58d791ada0c4c2c0803f0e05038e133867f0736028c0b68267093e0794094819d0642038c40488db03b60cea094c16d04ce127c11b823b02fe0684094429789ea2a1a083c107068e123a124c2db091d08ee343826683d307940f483830639055627a871482a30dd443b414f8a2a071a094cd6b03ca078c6558d591a7631ec031831105e200ec79581bd1af219dc6bb412586de2632071c0e3024a185c6534125862e18c46a940e39ad218c4654402583ca078c69d89351ad5001e26480a30ab215ac00384bf0c9a0494009802502aa038c4188843107a18b427d8129104e127c16782d10fee20bc41582710d4a11bc16386968253210c31681e503c604a42828391103e0a5c0978c77047631e2094c8430ace15640f281e30bea20e42ef8d611a9e08ec5fb41258026006c26280a481c7004c264801b098a029426480e3097e004c0128155096e092462e8181031204060c78bae81c713240098025020214240714101804a1324009814f01461b240038559003615ac0f184bf098a19340808f11014a04943fd80871d4a20c2051c013004a132425f81550ab215ac003864d059a028c3fb881502520542166c0a3100d092600d802502e904960f18bcf17623a8c5eb847911990406009802502aa15642b5864d106e23c446588ed02520e7a051c0a309922084264856103ca004c00d802503c612dc262867d0d0e05d405283db0642092431088ad11520b3207bc8df03aa20e2051c0a30a121324009802501c712fc0aa83908147132473f80130036008429080a30a82131428280a501c603dc08040a38992028c73f8521097e15642b580070c9a) (q (ReplayFast.packedGroup 6 0x4460df80bd07420e9408940a3914204541d083a5023a050405180bd023e146c088811311e504ee3bf8f368223047c28d81150221047e05788fd01d623e2088c3a1074e3cea051c8a1027e05040578111014623f2088c1410a3604444464115815e13d427f88f881c302bc07088fd09f223e2051c0a311a5038627884f311e5024e04180930386038444640f983b6381c1a58df481c3228471e80e0814713ec05140938106024c0e18ecf023a03e428d83a1074e22342788f3a81f302bc40d86c700e9024e04980af1036027e35c80748127020c0bf80f9012613c428d83a1074e149c3d486b9046a027c22a40f9810604540e180f8822b076c3fe40f98a3603e41d383a506960d3470384f1111903e628d83a707460e943db852f0f4e1ecc3ca86e50296126c1c7815b062a0d141a1835f0f3613c446b8255119d020e4118083108d02861d383a50a5604543d3834506861e6a041c0f501f202840414115874e0e94188834b069a381a041c0830722143c4464083822a020a089c1130a4d04560a4888c810704740ad815d0a3622343fe88790a1e113409d81d71c0a21cc05e8115110e0354009852f03ae0e9c1d187a70f561e5407e814b0106193c1108864822b0e841d284f30a56044e213842881f303d407c80f50a360e8c1d3849b0dbe1eac29740b18a2a15f40a7805101620f242c58726822313c41d083a7037e047479d40a1815e028444d80f983ae1ff2050c8470142228427d80af074e0e8c44d851b0146007c43987a70f2a126c0ad815d04aa21e2050c3a1074e145407a851b09e20c6405040f5815e226a075c3a1074e0e9407540af81ea02bc217863d0bfe193c1d383a3074a147c22b86e1093103de299850907221dcc0d5842f0172120a07ac4b7112503ae27c80e38852124423e40af815e21fa070c4fb014621ca057c0af0ff9031e36281a6815f132429086bf0eae12dc43c8177015e075441140af9046224c196815d1925028e1d083a7090e18b472f4059870a0162050cd73072102761b284ff0139027e312847a813b0e841d285df1839025e16e85a2812720d447181c310ad024627f85df0cb1023e2ef8f008107021419a819a80ff03c41bb81db0a3a0e7c6fa8393068236ac3d3407b86e206ca03cc239012d01be2b9861880db0b2c10c406b84860b4a033c6c10751018635f8424800f001c2d8405f800e054a02dc0070b9d016600382f8809b001c1144047800e0ac2022c00702b100fe00384668077001c2b24037800e057a014c0070a79009600382768037001c05740138052001e00381e50026078c0be86870026001c0124013800e004c1ae88630036038c43e401b800e0e6a009c8630036001c11d8012805f032c3b58494804313d42dc8486800f001c047889e800f0084003802f006e07a4422850301ea079c0f181510cb2099c2ec80bd053d00de4bc887c8063046c276402192f221f40178db70356001c1b28de306e60e3c3ad87e70855001e00389790d7e0b1a00dc9790145001e01789790ff6001c00d80f504ca159c2b08d1b082222ac16582cd1185006e1c680139652006a003c08f0ff625e401785670ab206ac6db85f5000e01d400981db00370b6c1ca8de28027237c2ef8030800f15642b385f50026079c00d8021000e391c01d85df01ee0b6c01b403b9042349201bc395059100c61638d24805f00bc4bc82d503560e146f1402f92f2023c3fd80130042038401786bf071a07a401888b70dd22152018c365108a140c37488bf06a622d2017c03106ca03d401740318ab2159c2fb88b710aa17840628c1e805f15642b385f700ea0e340508d25182a17840b98369116d00b65d38e2b0d5d00ae2e0808907d9003e088805f0d95002e0078d010962347c00583df07c20f9c6878d1917b200ac6758ed7088e031a015c4b11a3e003c680800b07ce2f6468c83e11a1e00ac663844719d500ae67b800b07be003c68084b11a3e0f84687802b07ce2f640378ed719b23c6463887770e421d8c4b2803a801734640078d01005e12c468f85750062343c2ce8df3005a2f640078d01006612c468f800b138e047a018c3f5001500be0178bd9005b1204005c00b17b200b4017c4b11a3e092c67b402d805a34642588d1f001e34040058bd900661efc70183f3023d00b60078d010962347c2ba8e9d0b86343c015c4b11a3e167c267400b99d612c468f800b19b200ac6878253198e095c2ce806d1e4e31c42888cf68057133c005c4b11a3e002c1208cf6801700ac663802d001600dc675402d8056331c022800f1a0233ac68c825d088e02ac4878d0f125e029c61a802d1c0615e460982910c26113c71e8206805b1cb40788066805712c468f823d00561efc017402b805a343c0078d01007e12c468f823d1c06389c08f808308420a0401887bd0ec6011c00583b51a3208441fc878f186a018401540478962347c11e800f1a0200fc71380831c06178c08f40318962347c017c00f1a0215d40b3402d801e34042588d1f047a26fc2d484930962347c11e800f1a0233dc01f802d0e5a380c08f842108c23462016c4b11a3e1e5c6ae830d193e06840bc402b99b2349c1548eae801f003c0158e631a3d00ae02d800f00a23b146958573005633dc016802f17b2011c66380311d6a389c3df804d1946002c3068d2700b23a74687807b0959) (ReplayFast.packedGroup 6 0xf8403241a18a4619940d084ae83470d940acc37502b1068626d8e04833f17c42f5801a817702ec009419d8d060c1a090cbf102420ebc6c640bb84a202ea0abc21102ad065613a82cb1bb602642dd819481330b2c0fb80991d59066e1af853681b3034c06c419581a6004a0c1ca9d152e121c5414129866604a20bcc5ed1a35056628e8149865a0c4209dc4f109e628ba07bc3dd01e712f410240e986520922062c13b0c8d02c6058800f0a4a069c23180b100b624a41ff80c501f630ba058c00f0d8e016a051c00f1b42016a046c51501d1016e02d80a3125228940ea84c912b9016e0468a251252016c051800f0d76069c4b6817b029203dc4cf80f30712106405840f394160c9450c40b18eb61c5c4f5826f146d023602d80a3001e1b141e8405b9462028c0078929144a016c058850702fa05ec4b6814902b20234264894712ee25ec079896a811b05ec0a4808d07121d6c38b82f7133d05661a48375136e298417b876502b102c651880c50676267a02dc00f01460164494800f01461b1406280fb1db202c4769850700b50236196833314fd016e6248c4318a20b5416b84610502016c149823707be17142cb8c3d18a616040464173900200da0b3c03710b9028e0518a3c81b3036400940a39252028c0ed8a2482930d8c1af89b2812b145409f863f0129028e0b389290292028c4cf40e982fa03a20b3c00f02ce05cc074c3850356053435c817908aa3b4c319863b076a00ec2ab86d901d20ba43a5814e82f31ae422a82b5008a18cc0bc4173925205cc5124167801e059c28a817d8d72200402d8b4d02f300ec331885c82e701fc4fd4167801e24a435c81a7018a03ec40941118c0a04420b1c65d0075057e1b084f30192178c0b1844309a610b43c386e50e7e057a0b1c3610f521ecc39d86e502bf05641a487e082b303242f1828a8293052400741538bde17a400d41498d72069c3b7412b8a3a03c4302874281473b944f5400f947e003c26480a2815f0dc428185df055e1bb2051c979147a028c512892903b613d409580f7133e0e4c3d487b30e2e1f9c372846b02aa0cfc08e862505ea330c50540a3944a24a40ed80a31b6e02ba051c1db06ca028c518412b86ca0a5c1c7410d9d3e1f1a07fc10d0291032e38b87e4818b03c44fd400f947e257407f800f018a24a406589eb06ca0754095875f0f96148435f8e670bfe13f2095c38f02f603da07fc0cb018a003c49481d50d7e13140bd8177194233b469f82cb010e19c202ec7a10255003e00780c5019624a41c382d503aa0172007c0ff018a032c4fd892903aa38c43ad8717001e104c25f8a36801f36dc4cf4007800e003a0a8c0070db50526003879e8283001c2a7412b800e1e7208ac0070f69043600386d681ff031406589290a42075435f8a3106ca13fc2ef87d90cb217fc1b986b4818b257408a8a25133e031449480ff0daa27aa062c99f019624a40e4842f0c7a13142d980c1018a077c38d86fd021903162a98929018a03ec49489fb145627ac04380f10c6a275c2e680ab0b822eb2086c10d1455047e138845c821b021c0864115944a0284065411393821fbc3c2809280ff181403f411186ee09c4156827e82071ea43d9812b0ded03fe0e486e881f302145f340f586d62632065ca3d019624a474080f5147e3a04512895d015e14741b2838509ea37d44c6852d06ea28c43d98a191b6e1b94333899f067e07ec19b8a0b0436275a057c51d015d03de1ba8a1881eb28fc51289fb052e38c2065ca3d125203dc07a8a3f0daa032a07bc1d712b903d651f80cb07360b444eb89fb06fe1b04152826904262862065c6c10195038616e8300819713d405789eb0a320dbc2f08c2d0bfe1f22057c96f13d502861fd87730a1206ac290842f0c7a1d4405c80f71b6213b204ec3b70fe60dea033c1030bc6032c24a83490eca23da02ec6bf19d900261bb8df4800f001c03380f509ee06a41d383a50012224c05788a10d160382004c00700ba21fc03380f509ee153400483a70a960e8c28d823301421e9c3d487950e2e126c0a58531062a02740b140af89661ae4033888d01ea02bc075c51d094d02be02e887f00ce02bc439800701ea13dc1d083a70f521c5c11a853108f60474312830706a23a6a02ec38700ce0f7402e8892814714744c64067800e03d40e887fc80bb21fc075800701ea13dc02e85290c9e1e9c03387890145017600380f509ee0e9c1d1805d029503ae28e80f481b70b9456b40af81ea001c146812f0e321e44057409b813637dc06ac0d501b6004a057c3a1074e13c423e40a38bfe028a041c3750621001e4238083000e02bc44983dd10fd02be45087fd01ea13d405783650d160e9c1d280930f661b941c7834b01c3147470340af815e076c44d40078d72224c22a8ed30832001c21f8df6800f18cc2c4854d074200242a583a30cca3a6c0cf8385000e03fc6e78d911ab6363c32987df1af611cc18982410a89028e1d183a508ad020e0418846813b1c343ee86548127076c297408381ea020c049809d01463b3c28d83a1074e04740a080e11e7623ca051c08301260274767811d028237dc05e80eb111902764508115014625e404e851b01f2044440840f98a3604541d083a501f2238429387a90efe389421440f98a361a2c1d383a506ca03e204ec979114202bc47c809d11d1)))) (q (q (ReplayFast.packedGroup 6 0x4dc0a1801281b705f426c8e670d66181c0b9401b8eae199c36c84e109b2182430380db003618ec0ee869c82a7136c2f481530d3605cc311408f92f2023a0ecc0f1129d03de1008012811f257c07b808e839b147c74a40f784be14242808026811f023c4af40c18cf2109205cc0671299023e04785011c89023e4af86cf011d028631e8521085e06ac284877301421d4405c84a0811f25844af895512b205ec10689528107020c047814d039a023e060808f009e25e40ec8a310a36288410c8a15065a03dc51a4147950e08ba041c0c1011e013c0518083043a1ae40bb82268107013c051851b0182023c11481d9028e29f45448a8309ea0d94041414783b2028c0a3815d065207c4458819a83e3076405182e303e225040f387ab01fa11142608a94828f076454581470f6d08a602780a30182023c0bb820f140e1b0450a83291959020e0a38082839b03040278177011e073435c8a31044f3284107c15d142907c654c8a9d15060c9c54b410f89ea1922060c08f018207640f8820f029a03040f8820f0356023c0278a31144228d419c81e70f521ecc3f386e5138238c44f3849d13ed03060f8820f03560f64360866707361b6408785d5018107c604781f1011e1904503801d1441083e04781cd041e26c4047899b011e013c27b8226841f023c107899a81ff0f341e780fe841f15a4027808f1462079c3d48717041e038451a42279462079c3d48717041d07660ec8a20843b023c0f8421b82de276a047c08f03b213cc29284631a36088c34386830cfa1ea46798d131a2e002c3f38333065a15cc30a859b0caa1f5c3e780df0c5d079e28d852a8183030430585b706f5023e29281e703ae023c109c4630d72346a047c1e70426085c28d81d709e6023a10bc04f0145084e0eb85250d821dba108c52b0f521c5c2f241e792f224820b8c6b90c7e082440085e902e1078e13d8206833324cc24a891482df05740cc410b80ee05d2031c0ed0215013e0f3895903ce013c10981d90072018c0f1816f04220cb4458822e842324f452f8113152105be0278213042e079c03181d900aa12cc51a8a2f020e281a0a3c3330421015633583810356013416e84030f8a015432d801b02de00fc2c8814700260c1413d82fa84330dd450a421783ce266c0f38039124a3b944f3421387ba079c5104211865a29f20ccc085065e0662107c99b04e6281a106c3750121082e27985b901bd079e0f383dd0409079e01c804f0a4a018c23185fb03ce3452103c3811cd907e628e852683eb0d844c8404f87ba013a0e6c959039a266a0f8c92503ae25620f4c78b06d9032606485ac83cf177c2f189ee83cb147422141e386c20d94537406b839a01aa083c333020d05ce35c8172816300e405840db8cc2036a036c27500d907261c0821a809b0e0402641718d72137a0b6c68b0505053e1ba816c81ef13d41b28310811f28a434584170a5a1ea43f3877f0bbe1bb404780f50c8e2fe434783431332280c05e86d30e9e11c4511404f8072013a06ec3770fc1035e1b08e5a809f149423182d5040a338a025c20f009e012c0a740cb8fce1f6c06540bb84ea07e413a87a3043a00ec17380ba815b062c5d8406980e601a4136407989ea13cc4c4403987ba00e2032c29d0b1a0a6202ac22702e23c4a029c0ad1a4100e601c81c8807b074461b4039896612ec01e806508ee100c01d8643040619941c2885b04ea03dc249852508ca000c01c85f10f460374150829b01ae0ae400980550016345c66986150b4e194c3ef847300f233ca01cc66505d60a0424980530016345c67e8615086a1c843ea86530b361a1c6894033806600e2032c065124212ec292806501ee03ec2328c2f03a303c44fa41c981ee12ec292856e80cb12ec01e84bd0806019407b85250a46119458f8cf3120a0cb448f82dd05fe0e0c077893104f209120dec365131906ce292876e80a70f042c7805280cb12cc0d98065007a100c13a80f709ee11dc01d8203037a17c414f80bd038b23ac37c41bd89ee0d8c2928463163e127428e83930f521c5c17b8a1506ea37d20d9c0f700ca0d8c01e81b3024e0e3c4fc837513e626c404b89ff00d6253a0d9c06501ee13dc5434065807a019407b81b3037a100c18584e307261ecc4d186e506ca0e3c23b8375007623bc4cb41bd80fe264a0d9c065007a03dc4cd852508c62c7c68d807f13261ae424e89a306ca02443ec837506ee17fc23b89ae807b12ec01e41a19446280c1468998807b12cc01e417989ea13dc4de40ad87c2344201ec52500ca03dc140849308ca346c332800b02f2108425e86870d0602b46898d1718d615cc2cd86150ca61f5c7018e27007a07d467e8d47000505e6292806501ee119468d866500160a0424984bd0d0e1a0c0568d131a2e33cc635859b0c2a0bd432987d71c4e1f3c0fa8f2d00060f5c67e40bb8176035c00940df8bbe1922032c4b30cca03dc2928493097601942548db70016117c68d8d050d061a1c2d28d171a26185432987d70fba1e8470187790f82037c67e86d11b5a06fa06fc3e11316102c1e988a5046e31ac02a8f2717a5019625d866501ee149424980651dae36dc005845f19a6346c64c83170d0e15246898cf30fbe11cc6ae4065897603dc0d080df1b5a149425d845f0cca05e464c8cfd1a0a002c34186870b4a345c6898cf30c2a) (q (ReplayFast.packedGroup 6 0x1f841ba808b143901e600a89ef123227841ba8e4300d712f44f5402b802a001c75c806b1bda00aa035c14513c5013609f81ab05ba0e0411d8cc2805704fc0df8e3d0c261d2c0b980a90082132c053400f897a0052003c007002a149435c804509961cca003c4e3001e00ac4f489ef0a3a26441b881a910ce00544c683930f4e1ea403d87890f2a1c5c3f385dd0bb606e40dd806b025a048c23a8627097a19d44f580b301fe034424d86f3000e0454301845a80570eac496800f801e09144d1400f89c6003c0da8ee5002a27a429787a90f5a1c5c3f3877d08d601ac23c8ded139600ac037400f9dca15c44f1804d002a138c0b889e106ea390425e800e809b278c4e5804d13c20cac3db404d802a0b743b0804d012e383400782d919c20f2c037c4cb13c901ae3b4884b13210156064844113cd011e16e8761026e00d60d781e2805f06644a04015802a0bac0178035093a011c27280ef057205f201ac2eb005e005436a80b10a3600fc02a803500f214b43d487e712aa01964ac80df12c10156175802f002a1b54058851b007e36dc4aa890512a6089c4a2403f802a0bac0178039007e0b7424e8b2904aa03bc1de819c807f00540418db705d600bc00a86d5006a02c401f82cb02a6079c3d587b301fa1b9402a8a11124205bc4e94055867e36cc19b89d0807f005401c817701620bac01786d5006a020c02a80bd02a6079c3d48717007e1be44d18149132d01561c2827506b6376c14e806505320efc325819f041a082410082fd05f6386c334822b026201ba01fc99903fa28a201ac01505d6036c017402982ee328200ac0b9002a085c28d808312b22584092894c802b02e40c38035002a373408e80b9089a052c0d582eb005e00fc02a851d04821ea43d982350fce1b944e081e913d6278c0a48dd70dce278431289cb07020b740e4865b060a07fc014405585d600bc02a83ab13c6068c4f0403f806a00546e68139017211340a58a2913de0d8401f851d1bea0dd450e8255021603ba01fc2eb005e01540ac8a1c802b02e40c380350f7602e4175802f007e13d41ee80a303ce1e9c3d487ab0f2a1f9c07e89c112320054045816f1bda272a00ac51b06fa06ac16e830f0cb600540f4403f8f760bac017892d07ba28fc28d852f0f4e1eac3ca80fd007e28746f6821a807f28fc1be81ab05ba0c3c32d8a3b002b00fc6618207002a027413d80130c9e217c6a040358172061c175802f12f201ac28e80b902a6091c12189eb13c62644237857f02921ea44f489e10c8a199c0e48034848f02e4175802f147e268c514851b08de1ecc22586e506ea1b9c50e89db02e3199c0e4406b82e212cc035824587562642035c3ab00d627a20b8c0b902a6268c4f784b302e1090e70589c081730534175802f12762444041895912aa02e44a24241894e079c51b4187830e253211dc65b007d01be0c0806f015b0614056406f993a326c64b8bc100de316a111ccb71b0e0614644420986ae0b8401d82c483eb00bc4bc820483b30764482402f92f200ba0f4c9c113d1022e4e089e0805f00cc0a0802f03ea022c4aa83770a36008c4b0408b811607a428d815303ce1ecc37283771c62112c4d1408b810607a40bc81e7145226643d487ad0afe0dc438b87e70efa288c0dc81bb0d2a1a4c08e80bd0bb2189418484e713a60ec41dd8a1f011617041f641f5828207d40a68955046625120fac02f0616020a0f4cdb7010500be0198141005e07d40a981e883eb07a4226814a83d3079c3d487b30fce1b9415389e303a72704514402f82820534488863f0d72020c34f85d912b225544a6802f128900ce01980a2836b24b44f7823b134500ce1ee8032830f0eac4b0417187560e4c0f48a3a821b09c408689c082a713d427b89a2828f37d40e981f48067016c0278147006505464c889c1134500ce2108032829713d42788a3a8067149401c82d50066338a0a3c2051c7a0fda027c4bd009d05161d58a28828327c4070c05712f227d40ed891a80af25e402b409388d2048c31380ff02a2052c328814080af015c04980e113ea0d9427a815313f20514322870904b227cc15b814682a727d41b284bd13f6146c00f898d0f5227dc0da8db7132503861218092812b18fc35c890302e2082440084d906a217a40a980370d1216ac357409381c202544fa89ff1236264c185836313ee061c3c58092812b038402b809513fd03864fa89ff12362774488815f13ed015e4f88979129e0904122843d132627fc4fa80570162052411189f301c21ea2122c9110105090e1d589dc8483020c4888db700af27d448d89ff02262772019c0fb08ca30a41ef840f07ea10342008bcb19c2339466f80570b3a00ca11ec51705bd00d63f3871706e2077c2358695017a04742ec80348477090c3cc423989e200220e9c1d3089508ce1b181d309ee08ca11bc4f509ee26d2119c51d001108b624b8d1084530b5c08e862504b1089e1ba821d89ee0d8c71c41498a360dd41b284f5029106de1c1866702d305a40db42198a0622ca0b6c2710bc21a2c10c82ed02da151a10cc68b0e720bbc4a4828882cf176449c40458d720ad4022855b0c12059a025c5151b4a012a106c35705c20aea0f8c2eb075a17f460c41dd8e8e1d6c06b401b8d72006a0bec3830cd905ce16e86ea81b70e1435c80da82870ecc2658a2c826f) (ReplayFast.packedGroup 6 0x249c08989e880cf25e402d8021012e019a05cc0bb029604a204bc9790d72023406e4067803e019c041c00312c224b4199808280cf25e402d80579b6e008600f806b0042000c482894d00962562010c51b003e149402b81db124e008449686b901721f8c6b740578a36007c1af805700ce01cc04b40678a3608fc29687a706be24b451a8a3b1c72105c1a580d480af1494109401f92f2007c079897900b6146c00f8205000636dc0e186a9144611a4010852714521ea435c8066803f015c2598979003e015c21180d701be36dc514896f13c5035e4bc801f00ae108c001840501ad037e035897f01ea260a06bca2901ea288202bc97901ae037c01c841d00ae0e4c3d487e7090e28a206fc97901ae037c02d8db700ae01cc51440e19b6e000a06fc97905d61074027801f0a5a1ea43f3818301ea28a206ec6730ef5035e4bc808d01f61ae401ec03d124103561a681cc81a305a406c816b04410326171841d080a05e2062c003000e254205dc003030d019e22a82350c4a019a05cced3049e37da05bcc4f1846125c62540b381e227e204ec4f70a3614a43d487170342244404a80c880df01bc4a8409b8bae00da04bc98d145d022e0ea86e68107076c3db403f82fe00fa037c2eb03e901ae0bf8082809b0afc05d402b88020f1200dc153134623ac0dc400392f2006c00189e2803f146c5124003897a006c512851b0036000c00f87a51451007e001802b00363b3c6fb80bd023a070c511801f0996287a001c01b0006288200dc02b0036000c4f3804d00d6001c4ef835f0a3601bc4c689ee80df070c7678df713d2047405e801f00dd013600d808b13de001c4ef835f0006279c27986ed009a1fba045c02b0036000c4f381c31d9e37dc4f4811d017a007c382404b83b6057a00fc4f30766007c3d4852709a61344071401f8efe08d426a401b897a130c00180070036007c02d851b013604940af892c803f281c5188a2f0096007c3d986e501ba066c05c89f6803714740038003011600ac09d8a0b003628fc3d28a30803728c428a8ecf0d7237dc350811d1da602f431284170bb210b43c087870e921cfc0848ec91432006c4fd408b83b6000c09d802b000e146c04b891d124e022c35c8df71da602f42ec80c48137000c0158df7017a1ae476985d90a3604ec06240978a36000c09d802b000e281c5178469012e008451a40979d9e1ae408e84550c4a3ce423f408b804224b2025ca07145e01cc51a40038096000c4f1405d80ba1952001c04b00060514045804b008a1ae416a80fb03a2310a045c9210097130c02580030056022c3d986e50f521f9c00389df13d20d7c243812713de02344ee408b81d627a2039c1e1003d019e36e847e8097000c02580670a3a25bc0398079898628ea039c4c300fe01144fc4067800e000c033807300560d8427885130a3a14b46fa808b06ee00844ff8667036e098c06a8e0480e70eac5074067800600ac025851300ce12f427883610a3a016c2968df50f521ecc1a4873b0dca0cfc03988e7023a0bc414340738c4a0bcc0b3872680cf01fc04b404b86c214744b7892d0986011449382391235000e001809d13c5000e0338003016628a2001c067008a27d416a802b1bee3b3c09a80d5000e012c4908a030356149407d800303a218142bd8c4318821ab419e80b71005000e6fb8ecf026a035416c82bd03da000c232809b17ba041461c8073081a087a033c02b000e076c1b0891d01a20b5448d837704e2019c49684f51382178408687ed071602f439e816d038224e45ae82f30ac62d8a033c1db01a2246c16a8007123a00ac7678df70096047409a80bd01aa01e448f857b00cd03460ed8045125a02ce4e087ef0f0a13d40fc40678a4a0b6415e833103e1015e55083ab14cd01560228212809b1e140fc402f8bfe05f2015c3f70056015428e899909ee14b43d48717005e3b84026834f14c9015601583f700ce0fdc27b80550a3a084202ac05503890136003804c805700ac059899900570fdc01584f7000e03444ef83930f521c5c146805681a33b941d58233125a011448d402b87ee242c4c8851d00fe00ac02289928167278c77289208027199c0094067800e02cc03340c99332278c51080e713e902e600d8a1480cf277c5038067132902ce4cd81e513221ea43d987e70dca05440cd80dd132e006c4c94097808a0502009c263070205a4009407984e20d7c19281dd01ae04243ad86250e7626ac393404d9dca2962003c007009a13c403c8097089a256c0eb892680f301e402640a989862672026c00712f208144bc800705d6123404b8eb91c7a029c02080e10066146c79b873b0fce0acc0ed8a29023e278a020ce3d1bd6184c3a58dc509b204fc1c2804d01520104072891304f62694325803b1cce19f435b40a79442076c492409d83b6246204bc97907ee001e00a800700f313bc48183391c7a054a02bc4c313d1001e04b897905d6001c02b80790066146c29587a90f661f9c37280dd03a5025e4bc807905d6001c019851b00ae24440a6852b0f521ecc38b86e501ba165203cc2eb000e25e44f1807913de0d9402b83770066146c6fa407985d6001c02b897913c60ddc019851b029a051a003c0150986001a015c96f1345003e1ba8a1c800f00ac00a80071d72052c0268079001e028c28d852d01171ea43d987e70dca))) (q (q (ReplayFast.packedGroup 6 0x4c22c8079807a01240f780790a16011a02ac04b064e0154287850b007a30840f7804680ff012433287b90fb101ee6be8d8107c62fa2031c04100920154074806280f3010401e80550872012203ac3fd18e901ce1078a3080e30f5426b85b500c101be00386c10041005616786cf002901b60c0806d02022f02036c19118ba316a035c1b1135a001c0028439003d0006000808e80d3000408c400580020012033c00112bd0196000894280c700045464057800228e202ac001153d013e0008aa2809b000444b404b80022602024c0011549011e0008a9a80830004542403d800226ea01dc03d0bce0b2c01d403f800228ca01ec2cb00da39e403880690cfe3a0a01dc2750d4e378201bc6bf006e00e61c28406806f058c73a4035800227b2019c001134100be21d8dac804700045164013801e12f4051400f8026003c01181ab0081008e009800f027e06ac4608deb1b8a0a3c26c84dd04ea0e14099885b03e6020414a809a802713240008a0d12f2004a010c00100e9004e0098003004200044028a1b064a09843ac4013801e008c09e8513002625f405a8e048047003c0018021000e06dc333826308c6008c00089ed06f228ca011c00107021a340d5827501b238ec0e08a33147213fc2ef851f082e11a43a98b8d0e5618b45c9402180022904046800f899225e4000800f003e37ac05e8e3d038600840018a39146600041b28143072d00860008eb91481007e0008a0c801f130c007801f099200041c3836b0d1a0bac0668a3913fa18b427d82ab0d7a0cc450d89d9004227b416a816d0bc22d8c2b18b5c8043000433383831b6e03445198e050fb21364017401f899200044bc8a26801f003c264801d8002290200ac00113f9003e26480098002027c4954007800224aa001ca2700030004001800712f2149401c89ad040a016c6db8eb90012146c0ed80a7041624b2004c525135a001c1028deb017a00e402d851b1d7236dc027823f1452288c51085df0a4e1ea43bf88c90e09000e00489791406076c48e40018a5e008402a8001001e000c00a801d000e0e1442d80230162146c3d4801f006600d41ba8e43007900d63f38717002a001c1c2885b0046287443a8997021e055418085310bb217742ed8359023a09f446080370abe002c2cb861500b900ce3d986e50a36247c1ba803d1216053c48b402180aa00040078003002a0074003838510b6008c058851b04ea06ac6db813f0c96230401d801f0a5a13bc11f81c703d60a44337401f8f521ecc3f386e5003e00841ba82251c86276a010ca150e8a287200fc7b30dca1ea43f3801f044a245a00fc93f0e8a24f2000c00f00060054003803904ea0e1442d852503ee02640ca82cb1bb61bec00f81eb1cf219bc2ec841f05861aac000804d047a372a00fc003002a003c0038275070a02641658ddb0cde39e40d9804d058500760078003000e0e1442d8015004625e4058851b0042015406483930f4e1ea43ca87170fce21ec4cc89211452284403d81df08d61da42ee85db018602fc00e801e804700d402382dd1bce1d8407b40218006001c4bc80150162146c6db8055019214b43d387a90efe28a43458a210bbe263420b86470686073405e81c11445000e0048003004200cc0048003004608dc058851b001e008429687b30dca1ea438b8995123a283c03d8531043a17742ed833f06ea280401f89510dce064402b89ce807f00840048003046e146c29687a90fce283c0aa8717132a14c448e81df017e030c3d6877d0f4e1e54333800b0c2a00fc2618a08807f0474437851b08d2048c23c80ff0936056c0d284cb00fa0fa45024023800600840048023006724744ef8113141d008e0018021001202c428d8db7140e06f45074003801e0114010800f0012036c035800312d2241c0258974804300244bc8a02803b14742348093079e058424d400f801e00240a08021007e0072010c009001e050403780030162008403f851b06ee008c4964021801201bc001800f0282025400ec07f1239003e0048979001e00fc501400f801225e400e851b004203140198a29140614b43d487170fce01240078999019611ac11487688093007428d8979004200240628033124214b43d38789028204ac510403389ea03244c140218d7225e4010401d801225e401980b1000625c2007c00901c201ba004c00f02fe00244bc85251352003c024800f003a25e40048998801f00244bc8525135a003a00dc0b3124d003e00d868d001e02c405d400f8036003c004851b00ca146c0318073001202a2032c94500c713d4081852c80370024007805512c20d7c4d1801b025e01e202bc06300d901564bc86b9036619cc022877a807b268c10e892c804303ec01e400f92f2003c058800312a9003e007807312f2255400fc4c31445003e4bc800f1452149402a400f92f228a407d897900121ae461b841903a2027448a40098042108c00f89790012000c102800f01760ccc14b833e801f007c0108423010600260108423003e25e401c8db700b601ac28d804f001213d429687a90fce130c032400992f20084027803900b6146c6db806b07de108c00f835f0672258449680091c7207044ff800f01a6004a027c1c3040900864bc80210072000c102804f003e025c05c402192f2016c010805701c2081202bc97900b6007c033807300ae) (ReplayFast.packedGroup 6 0x1240c584970045004608e801e801b00740058033004200cc005801d008a001c01f80010312004a003c01d007e00cc00780550066001c005c077001a25e4019800f007e00240138067005e00ac02d81bf008200c402380110cfe002c1168ca0808f000429d80468023009c02e806d00ce01dc0078009086213b4041801108da187c30d86888107009c03b806d00ba10c42768009007e003c019803100563c442aa846d0032029402bc047002900c602e806d09563c441e18555086200c2013c05700b2009a02bc03f12f20104007805b001a015c33e80710016326424b8d0480af00fc4bc8041001e016c006803300ad01de03b803f096a06ac01980091a8e25e4007804102ee0d641818b0115f22c542868b1a80ef06b40d5835506b200cc0048d4712f2003c01f808309562f7c0ba8585019e01dc135831d091e19f45944083807e06ac1aa835912f20c7c33e804116510036007800900660032028c00f006616ba025c00100a2012a038c071001e00fc0bb406b978a32d40418cae80d301ac58d404b97d2012c5e9405180a232040c98c6a80a306340c88cf2805701740368ed500a2122c21d8431005613b42aa8087022e01a4236408780a2381439b400d9c3e0f542a8800c810b0d541cc806a80ff16ac2c180371dbd00e603f803906790206004800f09d201ec08d80468097063c5dd40418082097a001c04b000501ee03d8002806f00dc00140398072000a030c0610005009e013800280ff10940014079880e000a038c17b000501be3b9800280db14cc00140698972000a033c53f0005017629c800280b31424001404d8a0a000a01fc4c9000500d66ca8bf30106368a019c4c50005001e003804e803f0fec001401d8a02000a009ccaf196201c465a4009897e000a003c6870035000e0378002800b2f4c0c48be8800700cc0038059000a004c033800f0012000c026801d003e0d94199833f0eb61f9c275803f1b6e00d42f086910c5218ac02e817700d2324a02ec33f0ebe1f2c18686670016183c2d0860100b9010e0c9818f03122fbc64380431965017e46e8f1880b3001c22c80131389012e2d585cd0d7e19fc025401b8036365a02ac4ab1669012e2128039032d00f66be8be901063612019c0330012130c02a403380060024033803d0066007428181fb003d01166c28d7d00e2360201dce4f0d1100866828cfd00e2344a00dcbf500fe367a00ac067001e131435f801500b2008403683ff0096015a00ac0150142016473a85ff0002011425f8955129a006c4b085e109f60d843e44015802a25e412f401580b20004022817b00be016401d867f1cea0a8c35f84c5073a005415c80ab0e0d017e4aa8961129a254c4a283750431016600780210d7e131407d81d900b1015e0318d10809700046db825e809336546ce807f17e500ee35f8038801b0034788402d8052009600d89791445006e493809312b6026c03c801b14760d94049895b005a015c0bd800f142e28dc196822f02ba197a00dc0250126256c01680570d8a012c0d382b5141227a4199803713f2006c0884025924e026c049895b00f200b45178025009628241af8367133a015c3628507012605ec0078049011a01b40bb8a3700be118407d801b016d0096517802d004a249c51d80910dea0dd41bb89e9142e00ec4fc405980da018c626402d924e073c0ea899d0026256a012c09913d2025c02b8a2313aa148404080250d76016450b802d13f20b5c2e34081812e288c4ea89270102004c4ad8337010a075404c89e914760d94045875b0eba1f9c07e86ed145e248c4864081813227a449389d5012e288c02b899d011e0d8c04a808112b602141b38a2f018e28ec281808b03f61d6c50487170fce06ec78080bd0bb20a840b28203006e006a040c92713aa025c511899d011e020404c89e9012a0cfc3af87350f960594076801b04ea0e1404d80870c22055c126409b898a015a040c9d500ae249c263808081330a0404b8a2305b202644ad89d5012a025c009899d011e337204cc0570d7e025c493817f05020b644ea805701f2131405540978d9e015a04ac057065605ec50b40938992015a047c927039e288a011c3eb004502261f68022810f1704011408387ce008a040c089004501fe1f1802280e30f84011406d801e01c2035c17f00d9012e4b6804a80431b3c02d400f896e12cc03f80070042003c1ee806b138a007c00e8067020e015a035c00700420f740098055803a00cc0358056801f12dc02583dd00aa001c01e80050722144c00781d50026000203fc3dd0005015625b83dd007a04fc02a8006807b001c22c803c80f712fc29c85330e5d01e6043802280db06ac020ce7f00822482032c07b0045014e01180531a05018e1e58022809f105409080228097012c0038005138a0ee434c404b800e001475c8979135900a61d980238046150c264802912ad008635c802080931b140608454802f0f542ae855b1c3e005c00c8346808f06040368189015900a635f84c902f612dc69f80288083072c485403d800a001a007c4d900ca003c01e850f0a26013c0258055008e0124020806306d60e0c03f40559d020012027c065002600f622c800500f1003e032804f00aa0104002800f0a261162007c065009e01540208005007a003c740403d808e0124057803c80ab019402482eb00aa)) (q (ReplayFast.packedGroup 4 0x1ac0278453007a135c01a83211a79001e00780750066001c00580710025001e01f8015001600cc0078075008a06240104001801600cc007803f0002001c0138011001a01740128075000b00f40c58004801b001c0078075001a01b403380270022001c01f800112f200cc0078009002e01a4042818b157500360038033001e135c0118027002200cc007800708a600fc000800b0012003401e818b064201cc0168bea804f00cc1608006804b00cc00780070fd2085401f800900b2017446e804a8023003c00880330b5e001a011c051000d0046003803f0002002c019800f00120034035806700da01740088016803b01ec08b861f007500460428b00801b001c0078074800f001c00e8011001a1a1c65b4011801a00cc005801d0d0e006c006803f00020044343801d000e00cc004805f0445004600686870cfe1a1400e8007007e000400589790066003c004845500b60094008802900e628d4190801b064e096c6618a0680230034343801d001200fc000800f12f2016c012868508aa19fc003800b0066008c0398a3509f60042011c00b0cfe003c4bc805b004e0474004802508d216fc01984f908fa1e4c3be802300fa0222013c027092e35ec0c28c82804f35fc0c28c84802311a42df8321002211f43c9877d0046096c00f402380ca) (ReplayFast.packedGroup 3 0x66002c00280670006001c029800f0066000401f800900ea0b0470f88dd00ad000600f8001000a06ac006843300dd0036002806d00020134276800300ce003c004801c800f25e4007805b0066018c0038033000a019c004803f001e25e4000800d0086360a006c06d009a387c1ea8041003215740d58e0508da10cc2764007807e0052001c67f00c200cc000800500fe000c2e485ab0cfe01b4033804d0016003c01f8009006e01e401c80150c160d5420d85d308920204236801904610016007803f006600142d786870016006c6a18d6e800b002c0198007009e0b0403580050066003c0058007007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24725 : (runProg 6 (evenMask 217) (s24725,get4 s24725 0) p24725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h40 h56 h64 h72 h79 h80 h92 h94 h103 h108 h120 h124 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s24725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3986 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,(R (R Z5235 u15 15) u79 79),Z926,Z926⟩,⟨(R u108 Z1855 108),Z6908,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u56 (R u39 Z2790 39) 56)⟩,⟨⟨Z147,(R (R Z4212 u15 15) u79 79),Z147,Z147⟩,⟨Z1095,Z5593,Z1095,Z1095⟩,⟨(R u108 Z2164 108),(R (R Z7240 u40 40) u92 92),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u124 Z3089 124)⟩,⟨⟨Z354,Z4676,Z354,Z354⟩,⟨Z1353,(R Z6234 u80 80),Z1353,Z1353⟩,⟨(R u45 Z2338 45),(R Z7451 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3399⟩,⟨⟨Z566,Z5007,Z566,Z566⟩,⟨(R u93 Z1590 93),Z6562,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R (R Z7697 u40 40) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4054 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R Z5259 u15 15) u79 79),Z970,Z970⟩,⟨Z1924,(R Z7053 u80 80),Z1924,Z1924⟩,(R u113 Z2934 113)⟩,⟨⟨Z187,(R (R Z4247 u15 15) u79 79),Z187,Z187⟩,⟨(R Z1147 u94 94),Z5736,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2218 108),(R (R Z7306 u64 64) u80 80),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R (R Z3207 u94 94) u125 125)⟩,⟨⟨Z465,(R (R (R Z4773 u15 15) u72 72) u79 79),Z465,Z465⟩,⟨(R Z1410 u92 92),(R Z6326 u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7478 u64 64) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3488⟩,⟨⟨(R u108 Z600 108),(R (R Z5068 u15 15) u79 79),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6678,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),Z7789,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4104,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,(R (R Z5305 u15 15) u79 79),Z998,Z998⟩,⟨Z1971,(R Z7114 u24 24),Z1971,Z1971⟩,(R u124 Z2986 124)⟩,⟨⟨Z251,Z4352,Z251,Z251⟩,⟨Z1194,(R Z5982 u24 24),Z1194,Z1194⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z7402 u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z498,(R Z4850 u72 72),Z498,Z498⟩,⟨(R u29 Z1470 29),(R Z6398 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2485 u80 80),(R Z7531 u40 40),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3536⟩,⟨⟨(R Z719 u80 80),Z5158,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1759,(R Z6764 u80 80),Z1759,Z1759⟩,(R u56 Z2647 56),Z3797⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4182,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1031,Z5448,Z1031,Z1031⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7188 u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z294 u72 72),Z4519,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1287 93),Z6066,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2318 109),(R (R Z7425 u24 24) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3335⟩,⟨⟨Z532,(R (R Z4935 u15 15) u79 79),Z532,Z532⟩,⟨(R u29 Z1502 29),(R Z6478 u24 24),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),Z7624,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5210 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1821,(R Z6806 u24 24),Z1821,Z1821⟩,(R u56 Z2749 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4002 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z931,(R (R Z5240 u15 15) u79 79),Z931,Z931⟩,⟨(R u108 Z1859 108),(R (R Z6935 u80 80) u92 92),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u127 Z2831 127)⟩,⟨⟨Z160,(R (R Z4220 u15 15) u79 79),Z160,Z160⟩,⟨(R Z1117 u24 24),Z5623,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z2176 108),(R (R Z7271 u40 40) u64 64),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4740 u72 72),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1358 u94 94),Z6258,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2359 109),(R Z7456 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3424⟩,⟨⟨Z571,Z5027,Z571,Z571⟩,⟨(R Z1627 u24 24),Z6594,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2553 113),(R Z7725 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4060,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,(R (R Z5266 u15 15) u79 79),Z980,Z980⟩,⟨(R Z1946 u40 40),(R (R Z7070 u24 24) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2953⟩,⟨⟨Z191,Z4266,Z191,Z191⟩,⟨Z1167,Z5800,Z1167,Z1167⟩,⟨(R u108 Z2224 108),(R Z7341 u24 24),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3243 127)⟩,⟨⟨Z475,(R (R (R Z4778 u15 15) u72 72) u79 79),Z475,Z475⟩,⟨Z1416,(R (R Z6346 u64 64) u80 80),Z1416,Z1416⟩,⟨(R (R Z2457 u40 40) u44 44),(R (R Z7485 u64 64) u80 80),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,Z3496⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5083,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6694,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7817 u40 40) u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4124 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,Z5353,Z1005,Z1005⟩,⟨Z1975,(R Z7136 u64 64),Z1975,Z1975⟩,Z2991⟩,⟨⟨Z263,Z4422,Z263,Z263⟩,⟨Z1200,Z6006,Z1200,Z1200⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z7410 u64 64) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,(R u124 Z3309 124)⟩,⟨⟨Z503,Z4916,Z503,Z503⟩,⟨(R u29 Z1474 29),Z6426,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2496 49),(R Z7543 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3566⟩,⟨⟨Z788,Z5176,Z788,Z788⟩,⟨Z1763,(R Z6780 u80 80),Z1763,Z1763⟩,(R u124 Z2669 124),Z3827⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4194 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,Z5459,Z1038,Z1038⟩,⟨(R u45 Z2084 45),(R Z7193 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3034 124)⟩,⟨⟨Z298,Z4535,Z298,Z298⟩,⟨Z1304,Z6082,Z1304,Z1304⟩,⟨(R u109 Z2324 109),(R (R Z7431 u24 24) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3352⟩,⟨⟨Z541,Z4953,Z541,Z541⟩,⟨(R u29 Z1506 29),(R (R Z6490 u24 24) u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2518 113),(R (R Z7641 u24 24) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5215 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z6831 u40 40) u92 92),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,Z2769,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4015 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R (R Z5247 u15 15) u79 79),Z936,Z936⟩,⟨Z1863,(R Z6943 u80 80),Z1863,Z1863⟩,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩,⟨⟨Z164,(R (R Z4230 u15 15) u79 79),Z164,Z164⟩,⟨Z1133,Z5678,Z1133,Z1133⟩,⟨Z2187,(R (R Z7295 u24 24) u80 80),Z2187,Z2187⟩,(R Z3180 u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4755 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z6286,Z1368,Z1368⟩,⟨(R u109 Z2363 109),(R (R Z7460 u64 64) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3434⟩,⟨⟨Z579,(R (R Z5058 u15 15) u79 79),Z579,Z579⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z6614 u40 40),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2557 113),Z7739,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4070,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,(R (R Z5279 u15 15) u79 79),Z985,Z985⟩,⟨Z1951,(R Z7076 u80 80),Z1951,Z1951⟩,(R Z2970 u60 60)⟩,⟨⟨(R u1 Z195 1),Z4296,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1175,(R Z5907 u24 24),Z1175,Z1175⟩,⟨(R u108 Z2270 108),(R Z7362 u40 40),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z480,(R Z4800 u72 72),Z480,Z480⟩,⟨Z1424,Z6362,Z1424,Z1424⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R Z7489 u24 24),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,Z3505⟩,⟨⟨Z671,Z5120,Z671,Z671⟩,⟨Z1712,(R Z6749 u80 80),Z1712,Z1712⟩,⟨(R u113 Z2605 113),(R Z7848 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4138,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1016,Z5377,Z1016,Z1016⟩,⟨(R u39 Z1994 39),(R (R Z7151 u40 40) u64 64),(R u39 Z1994 39),(R u39 Z1994 39)⟩,Z3019⟩,⟨⟨Z270,Z4444,Z270,Z270⟩,⟨Z1238,Z6034,Z1238,Z1238⟩,⟨(R u45 Z2302 45),(R Z7414 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3320⟩,⟨⟨Z507,(R (R Z4924 u15 15) u79 79),Z507,Z507⟩,⟨(R u93 Z1489 93),(R Z6446 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),Z7559,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3589⟩,⟨⟨Z792,(R (R Z5196 u15 15) u79 79),Z792,Z792⟩,⟨(R u39 Z1784 39),(R Z6784 u80 80),(R u39 Z1784 39),(R u39 Z1784 39)⟩,(R u113 Z2713 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4202 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),Z5489,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2144,(R Z7200 u80 80),Z2144,Z2144⟩,(R u127 Z3044 127)⟩,⟨⟨(R u39 Z310 39),Z4582,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1321,(R Z6122 u24 24),Z1321,Z1321⟩,⟨(R u45 Z2330 45),(R (R Z7435 u80 80) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3359⟩,⟨⟨Z558,Z4980,Z558,Z558⟩,⟨(R u29 Z1510 29),(R Z6510 u92 92),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2523 49),(R (R Z7677 u24 24) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩,⟨⟨Z906,(R (R Z5222 u15 15) u79 79),Z906,Z906⟩,⟨(R u108 Z1846 108),(R Z6857 u40 40),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2779,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R (R Z5252 u15 15) u79 79),Z960,Z960⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6971 u24 24) u92 92),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u113 Z2921 113)⟩,⟨⟨Z175,(R (R Z4234 u15 15) u79 79),Z175,Z175⟩,⟨(R Z1142 u94 94),Z5719,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2210 u44 44),(R (R Z7299 u40 40) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3195⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4769 u15 15) u72 72) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R (R Z6302 u24 24) u80 80),Z1406,Z1406⟩,⟨Z2382,(R (R Z7466 u40 40) u80 80),Z2382,Z2382⟩,Z3454⟩,⟨⟨(R Z590 u44 44),(R (R Z5062 u15 15) u79 79),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),Z6654,(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2576 49),Z7761,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4086,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,(R (R Z5293 u15 15) u79 79),Z991,Z991⟩,⟨Z1962,(R Z7083 u24 24),Z1962,Z1962⟩,Z2979⟩,⟨⟨(R u65 Z227 65),Z4334,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,Z5962,Z1181,Z1181⟩,⟨(R u108 Z2275 108),Z7390,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨Z491,(R Z4831 u72 72),Z491,Z491⟩,⟨(R Z1437 u60 60),(R Z6371 u40 40),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2472 108),(R Z7506 u24 24),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3527⟩,⟨⟨Z694,Z5133,Z694,Z694⟩,⟨Z1737,Z6755,Z1737,Z1737⟩,(R u113 Z2615 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4150,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1022,Z5432,Z1022,Z1022⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z7169 u64 64),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R Z3023 u60 60)⟩,⟨⟨Z290,Z4488,Z290,Z290⟩,⟨(R (R Z1253 u72 72) u120 120),Z6050,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u109 Z2313 109),(R Z7421 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3326⟩,⟨⟨Z511,(R (R Z4928 u15 15) u79 79),Z511,Z511⟩,⟨(R u93 Z1494 93),(R (R Z6462 u24 24) u40 40),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),(R (R Z7577 u24 24) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3614⟩,⟨⟨Z796,(R (R Z5203 u15 15) u79 79),Z796,Z796⟩,⟨(R Z1814 u103 103),(R Z6791 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2734,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4207 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),Z5546,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2156,Z7224,Z2156,Z2156⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4603,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1330,(R Z6174 u80 80),Z1330,Z1330⟩,⟨(R u45 Z2334 45),(R (R (R Z7443 u64 64) u80 80) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3382⟩,⟨⟨Z562,Z4992,Z562,Z562⟩,⟨(R u29 Z1564 29),(R Z6538 u40 40),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),(R (R Z7687 u24 24) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3649⟩,⟨⟨Z921,(R (R Z5228 u15 15) u79 79),Z921,Z921⟩,⟨Z1851,Z6876,Z1851,Z1851⟩,(R Z2783 u120 120),(R Z3976 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3994 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z927,(R (R Z5236 u15 15) u79 79),Z927,Z927⟩,⟨Z1856,(R Z6932 u80 80),Z1856,Z1856⟩,(R u56 (R u39 Z2793 39) 56)⟩,⟨⟨Z148,(R (R Z4216 u15 15) u79 79),Z148,Z148⟩,⟨Z1101,Z5599,Z1101,Z1101⟩,⟨(R u108 Z2166 108),Z7248,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨Z355,(R Z4733 u72 72),Z355,Z355⟩,⟨(R (R Z1354 u92 92) u94 94),Z6242,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2339 45),(R (R Z7452 u64 64) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3417⟩,⟨⟨Z567,Z5010,Z567,Z567⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z6570 u40 40),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2549 113),(R (R Z7704 u64 64) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4055 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R (R Z5261 u15 15) u79 79),Z971,Z971⟩,⟨Z1934,(R Z7060 u40 40),Z1934,Z1934⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z188 u72 72),(R (R Z4248 u15 15) u79 79),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1148,Z5738,Z1148,Z1148⟩,⟨(R u108 Z2219 108),(R Z7312 u40 40),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨Z466,(R (R (R Z4774 u15 15) u72 72) u79 79),Z466,Z466⟩,⟨(R Z1411 u92 92),(R Z6330 u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7481 u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3489⟩,⟨⟨(R u108 Z606 108),(R (R Z5071 u15 15) u79 79),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6681,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7806 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,Z5317,Z999,Z999⟩,⟨Z1972,(R (R Z7117 u24 24) u64 64),Z1972,Z1972⟩,(R u124 Z2987 124)⟩,⟨⟨Z258,Z4378,Z258,Z258⟩,⟨Z1195,(R Z5986 u92 92),Z1195,Z1195⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z7403 u40 40) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,(R u127 Z3300 127)⟩,⟨⟨Z499,(R Z4854 u72 72),Z499,Z499⟩,⟨(R u29 Z1471 29),(R Z6402 u24 24),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2490 49),(R Z7540 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3538⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z5160,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1760,(R Z6768 u92 92),Z1760,Z1760⟩,(R Z2652 u60 60),Z3799⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4190 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1034,Z5449,Z1034,Z1034⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7189 u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u127 (R u124 Z3030 124) 127)⟩,⟨⟨(R Z295 u72 72),Z4527,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1292 93),(R Z6070 u40 40),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2319 109),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3337⟩,⟨⟨(R Z533 u15 15),Z4940,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u29 Z1503 29),(R Z6481 u24 24),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2515 113),Z7625,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5211 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,(R (R Z6818 u24 24) u92 92),Z1822,Z1822⟩,(R u56 Z2750 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4006 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R (R Z5241 u15 15) u79 79),Z932,Z932⟩,⟨Z1860,(R Z6937 u80 80),Z1860,Z1860⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z161,(R (R Z4226 u15 15) u79 79),Z161,Z161⟩,⟨(R Z1119 u24 24),Z5654,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z2177 108),Z7285,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4751 u15 15) u72 72) u79 79),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1359 u92 92) u94 94),Z6270,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2360 109),(R Z7457 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3427⟩,⟨⟨Z573,Z5037,Z573,Z573⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6606 u40 40),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7726 u64 64) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3684⟩⟩,⟨⟨⟨Z35,Z4062,Z35,Z35⟩,⟨Z981,(R (R Z5271 u15 15) u79 79),Z981,Z981⟩,⟨(R Z1947 u40 40),(R (R Z7071 u80 80) u92 92),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2964⟩,⟨⟨(R Z192 u72 72),Z4270,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1171 u24 24),Z5802,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u108 Z2225 108),(R (R Z7342 u24 24) u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3245 127)⟩,⟨⟨Z476,(R (R (R Z4779 u15 15) u72 72) u79 79),Z476,Z476⟩,⟨Z1418,Z6350,Z1418,Z1418⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7486 u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3498⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5092,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6733 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),Z7835,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4126,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,Z5358,Z1009,Z1009⟩,⟨Z1976,(R Z7137 u40 40),Z1976,Z1976⟩,Z2992⟩,⟨⟨Z267,Z4430,Z267,Z267⟩,⟨Z1228,Z6010,Z1228,Z1228⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z7411 u24 24) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3317⟩,⟨⟨Z504,(R (R Z4921 u15 15) u79 79),Z504,Z504⟩,⟨(R u29 Z1475 29),Z6430,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2497 49),(R Z7544 u40 40),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3581⟩,⟨⟨Z789,(R (R Z5193 u15 15) u79 79),Z789,Z789⟩,⟨(R u39 Z1770 39),(R (R Z6781 u24 24) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u124 Z2674 124),Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4196 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1039 u92 92),Z5462,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z2121 109),(R (R Z7194 u40 40) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z299 u72 72),Z4536,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1307,Z6094,Z1307,Z1307⟩,⟨(R u109 Z2326 109),(R (R Z7432 u24 24) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3353⟩,⟨⟨Z546,Z4960,Z546,Z546⟩,⟨(R u29 Z1507 29),(R Z6494 u92 92),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z7642 u24 24) u64 64) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3635⟩,⟨⟨Z883,(R (R Z5216 u15 15) u79 79),Z883,Z883⟩,⟨(R Z1842 u44 44),(R Z6840 u40 40),(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z2770,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4016 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R (R Z5248 u15 15) u79 79),Z941,Z941⟩,⟨(R u108 Z1864 108),(R Z6944 u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,⟨⟨Z165,(R (R Z4231 u15 15) u79 79),Z165,Z165⟩,⟨Z1134,Z5688,Z1134,Z1134⟩,⟨Z2189,(R (R Z7296 u80 80) u92 92),Z2189,Z2189⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4756 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R Z6290 u64 64),Z1369,Z1369⟩,⟨(R u109 Z2364 109),(R (R Z7462 u40 40) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3437⟩,⟨⟨Z582,(R (R Z5059 u15 15) u79 79),Z582,Z582⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z6617 u40 40),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2558 113),(R Z7742 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,(R (R Z5280 u15 15) u79 79),Z986,Z986⟩,⟨Z1954,(R Z7078 u80 80),Z1954,Z1954⟩,(R u124 Z2973 124)⟩,⟨⟨(R u1 Z201 1),Z4314,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1178,Z5947,Z1178,Z1178⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z7369 u64 64),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z483,(R Z4802 u72 72),Z483,Z483⟩,⟨Z1425,Z6366,Z1425,Z1425⟩,⟨(R u108 Z2466 108),(R Z7493 u40 40),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3506⟩,⟨⟨Z682,Z5121,Z682,Z682⟩,⟨Z1723,Z6750,Z1723,Z1723⟩,(R u113 Z2612 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4142,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,Z5385,Z1018,Z1018⟩,⟨(R u39 Z1995 39),(R Z7162 u64 64),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z281,Z4451,Z281,Z281⟩,⟨(R (R Z1250 u72 72) u120 120),Z6038,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u45 Z2303 45),(R (R Z7415 u40 40) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3323⟩,⟨⟨Z508,(R (R Z4925 u15 15) u79 79),Z508,Z508⟩,⟨(R u93 Z1490 93),(R (R Z6450 u24 24) u92 92),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),(R (R Z7567 u24 24) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3591⟩,⟨⟨Z793,(R (R Z5197 u15 15) u79 79),Z793,Z793⟩,⟨Z1789,(R (R Z6785 u40 40) u80 80),Z1789,Z1789⟩,(R u113 Z2719 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4203 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,Z5494,Z1065,Z1065⟩,⟨Z2145,(R (R Z7201 u64 64) u80 80),Z2145,Z2145⟩,Z3045⟩,⟨⟨(R Z321 u15 15),Z4595,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1322,(R Z6126 u92 92),Z1322,Z1322⟩,⟨(R u45 Z2331 45),(R (R (R Z7436 u40 40) u80 80) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3372⟩,⟨⟨(R Z559 u79 79),Z4981,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1553,(R Z6514 u92 92),Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R Z7680 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩,⟨⟨Z907,(R (R Z5223 u15 15) u79 79),Z907,Z907⟩,⟨Z1848,(R Z6861 u40 40),Z1848,Z1848⟩,Z2780,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4031 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,(R (R Z5253 u15 15) u79 79),Z967,Z967⟩,⟨(R u109 Z1905 109),(R (R Z6991 u64 64) u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z176,(R (R Z4235 u15 15) u79 79),Z176,Z176⟩,⟨(R Z1143 u94 94),Z5720,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2211 u44 44),(R Z7301 u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3201⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4770 u15 15) u72 72) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1407 u92 92),(R (R Z6306 u80 80) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2383 45),(R (R (R Z7467 u40 40) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3455⟩,⟨⟨(R Z591 u44 44),(R (R Z5064 u15 15) u79 79),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6658,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u49 Z2577 49),(R Z7770 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4088,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,(R (R Z5296 u15 15) u79 79),Z992,Z992⟩,⟨Z1963,(R Z7087 u40 40),Z1963,Z1963⟩,(R u124 Z2983 124)⟩,⟨⟨Z244,Z4336,Z244,Z244⟩,⟨Z1182,(R Z5970 u80 80),Z1182,Z1182⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z7398 u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,(R u127 Z3293 127)⟩,⟨⟨Z492,(R Z4839 u72 72),Z492,Z492⟩,⟨(R Z1438 u60 60),Z6378,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u108 Z2473 108),(R (R Z7511 u24 24) u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3528⟩,⟨⟨Z695,Z5143,Z695,Z695⟩,⟨Z1749,(R Z6756 u40 40),Z1749,Z1749⟩,(R u113 Z2616 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4156,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,Z5436,Z1025,Z1025⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z7173 u80 80),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨Z291,Z4494,Z291,Z291⟩,⟨(R u29 Z1255 29),(R Z6054 u24 24),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2314 109),(R (R Z7422 u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3327⟩,⟨⟨Z512,(R (R Z4930 u15 15) u79 79),Z512,Z512⟩,⟨(R u93 Z1496 93),(R Z6470 u24 24),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),Z7588,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3615⟩,⟨⟨Z797,(R (R Z5206 u15 15) u79 79),Z797,Z797⟩,⟨Z1815,(R (R Z6792 u64 64) u80 80),Z1815,Z1815⟩,(R u56 Z2736 56),Z3855⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4209 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),Z5567,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2157 u44 44),(R (R Z7237 u24 24) u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4604,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1341,(R Z6186 u24 24),Z1341,Z1341⟩,⟨(R u45 Z2335 45),(R Z7444 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3393⟩,⟨⟨(R Z563 u79 79),Z4996,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1580 93),Z6546,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),(R Z7688 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3651⟩,⟨⟨Z922,(R (R Z5229 u15 15) u79 79),Z922,Z922⟩,⟨(R u108 Z1852 108),(R Z6886 u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R Z2784 u120 120),(R (R (R Z3982 u15 15) u72 72) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3996 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z929,(R (R Z5237 u15 15) u79 79),Z929,Z929⟩,⟨Z1857,(R Z6933 u80 80),Z1857,Z1857⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨Z158,(R (R Z4218 u15 15) u79 79),Z158,Z158⟩,⟨Z1114,Z5603,Z1114,Z1114⟩,⟨(R u108 Z2173 108),Z7255,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z358,(R (R (R Z4734 u15 15) u72 72) u79 79),Z358,Z358⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z6246 u24 24),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2357 109),(R (R Z7453 u40 40) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3418⟩,⟨⟨Z568,Z5016,Z568,Z568⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6578,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2551 113),(R (R Z7706 u40 40) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4056 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,(R (R Z5262 u15 15) u79 79),Z972,Z972⟩,⟨Z1943,(R Z7068 u80 80),Z1943,Z1943⟩,Z2946⟩,⟨⟨(R Z189 u72 72),Z4254,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1160,Z5745,Z1160,Z1160⟩,⟨(R u108 Z2220 108),(R Z7320 u24 24),(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨Z471,(R (R (R Z4775 u15 15) u72 72) u79 79),Z471,Z471⟩,⟨Z1414,(R Z6338 u80 80),Z1414,Z1414⟩,⟨Z2435,(R (R Z7482 u64 64) u80 80),Z2435,Z2435⟩,Z3493⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5073,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6682,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7810 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4122 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,Z5322,Z1003,Z1003⟩,⟨Z1973,(R (R Z7120 u40 40) u92 92),Z1973,Z1973⟩,(R u124 Z2988 124)⟩,⟨⟨Z261,Z4396,Z261,Z261⟩,⟨Z1196,Z5994,Z1196,Z1196⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z7405 u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,(R u124 Z3302 124)⟩,⟨⟨Z501,(R (R Z4904 u15 15) u79 79),Z501,Z501⟩,⟨(R u29 Z1472 29),(R Z6406 u92 92),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2492 49),(R Z7541 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3543⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z5163,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1761,(R Z6771 u40 40),Z1761,Z1761⟩,(R u124 Z2662 124),Z3800⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4191 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1036 u92 92),Z5455,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z7191 u80 80) u92 92),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u127 (R u124 Z3031 124) 127)⟩,⟨⟨(R Z296 u72 72),Z4528,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),(R Z6071 u40 40),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2321 109),(R (R Z7428 u24 24) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3339⟩,⟨⟨Z536,Z4946,Z536,Z536⟩,⟨(R u29 Z1504 29),(R Z6482 u24 24),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z7635 u24 24) u40 40) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5212 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,(R Z6823 u24 24),Z1828,Z1828⟩,Z2754,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4010 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,(R (R Z5242 u15 15) u79 79),Z933,Z933⟩,⟨(R u108 Z1861 108),(R (R Z6938 u40 40) u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u56 Z2841 56)⟩,⟨⟨Z162,(R (R Z4227 u15 15) u79 79),Z162,Z162⟩,⟨Z1122,Z5658,Z1122,Z1122⟩,⟨(R u108 Z2178 108),Z7290,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3158⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4752 u72 72),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1360,Z6274,Z1360,Z1360⟩,⟨(R u109 Z2361 109),(R Z7458 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3428⟩,⟨⟨Z576,Z5049,Z576,Z576⟩,⟨(R Z1629 u64 64),(R Z6609 u40 40),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2555 113),(R Z7733 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z983,(R (R Z5272 u15 15) u79 79),Z983,Z983⟩,⟨(R Z1948 u40 40),(R Z7073 u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2965⟩,⟨⟨(R Z193 u72 72),Z4274,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1172 u24 24),Z5809,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2235,(R (R Z7352 u64 64) u92 92),Z2235,Z2235⟩,(R u127 Z3246 127)⟩,⟨⟨Z477,(R (R (R Z4782 u15 15) u72 72) u79 79),Z477,Z477⟩,⟨Z1419,(R Z6354 u24 24),Z1419,Z1419⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z7487 u64 64) u80 80),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3500⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5097,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6742,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),Z7844,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4130,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1014 u24 24),Z5368,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u39 Z1989 39),(R Z7144 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2997⟩,⟨⟨Z268,Z4442,Z268,Z268⟩,⟨Z1229,Z6014,Z1229,Z1229⟩,⟨(R u45 Z2297 45),(R (R Z7412 u80 80) u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3318⟩,⟨⟨Z505,(R (R Z4922 u15 15) u79 79),Z505,Z505⟩,⟨(R u29 Z1476 29),Z6434,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2502 49),(R (R Z7545 u40 40) u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3582⟩,⟨⟨Z790,(R (R Z5194 u15 15) u79 79),Z790,Z790⟩,⟨(R u39 Z1782 39),(R (R Z6782 u80 80) u92 92),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R Z2677 u120 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4198 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1040 u92 92),Z5476,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2133,(R Z7196 u80 80),Z2133,Z2133⟩,(R u127 Z3038 127)⟩,⟨⟨Z300,Z4562,Z300,Z300⟩,⟨Z1309,(R Z6098 u64 64),Z1309,Z1309⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z7433 u24 24) u64 64) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3355⟩,⟨⟨Z548,Z4961,Z548,Z548⟩,⟨(R u29 Z1508 29),(R Z6498 u92 92),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2521 113),(R (R Z7651 u24 24) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3637⟩,⟨⟨Z894,(R (R Z5217 u15 15) u79 79),Z894,Z894⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6848 u40 40),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,Z2777,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4022 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z957,(R (R Z5249 u15 15) u79 79),Z957,Z957⟩,⟨Z1867,(R (R Z6945 u64 64) u80 80),Z1867,Z1867⟩,(R u49 Z2895 49)⟩,⟨⟨Z166,(R (R Z4232 u15 15) u79 79),Z166,Z166⟩,⟨Z1137,Z5708,Z1137,Z1137⟩,⟨Z2204,(R Z7297 u80 80),Z2204,Z2204⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4757 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R Z6294 u80 80),Z1370,Z1370⟩,⟨(R u109 Z2365 109),(R (R Z7463 u40 40) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3451⟩,⟨⟨(R Z587 u44 44),(R (R Z5060 u15 15) u79 79),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1641,(R Z6618 u40 40),Z1641,Z1641⟩,⟨Z2574,(R Z7746 u40 40),Z2574,Z2574⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4079,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,(R (R Z5283 u15 15) u79 79),Z988,Z988⟩,⟨Z1960,(R Z7080 u80 80),Z1960,Z1960⟩,(R u124 Z2975 124)⟩,⟨⟨(R u65 Z221 65),Z4322,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1179,Z5954,Z1179,Z1179⟩,⟨(R u108 Z2273 108),(R Z7371 u40 40),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z486,(R Z4827 u72 72),Z486,Z486⟩,⟨Z1427,(R Z6369 u40 40),Z1427,Z1427⟩,⟨(R u108 Z2467 108),(R (R Z7501 u24 24) u92 92),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3512⟩,⟨⟨Z688,Z5125,Z688,Z688⟩,⟨Z1735,(R Z6753 u92 92),Z1735,Z1735⟩,(R u113 Z2613 113),Z3765⟩⟩,⟨⟨⟨Z88,Z4146,Z88,Z88⟩,⟨Z1019,Z5410,Z1019,Z1019⟩,⟨(R u39 Z1996 39),Z7165,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z282,Z4452,Z282,Z282⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z6042 u80 80),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u45 Z2306 45),(R Z7417 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3324⟩,⟨⟨Z509,(R (R Z4926 u15 15) u79 79),Z509,Z509⟩,⟨(R u93 Z1491 93),(R Z6454 u24 24),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),(R Z7572 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3596⟩,⟨⟨Z794,(R (R Z5201 u15 15) u79 79),Z794,Z794⟩,⟨(R Z1812 u103 103),(R Z6787 u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2720 113),Z3850⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4205 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),Z5501,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2146,(R Z7207 u40 40),Z2146,Z2146⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4596,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1323,Z6146,Z1323,Z1323⟩,⟨(R u45 Z2332 45),(R (R Z7438 u80 80) u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3373⟩,⟨⟨(R Z560 u79 79),Z4982,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1554 29),(R Z6518 u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),(R (R Z7681 u24 24) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3644⟩,⟨⟨Z908,(R (R Z5224 u15 15) u79 79),Z908,Z908⟩,⟨(R u108 Z1849 108),(R (R Z6862 u40 40) u64 64),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z2781 u120 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4032 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z968,(R (R Z5256 u15 15) u79 79),Z968,Z968⟩,⟨(R u109 Z1906 109),Z7029,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z181,(R (R Z4236 u15 15) u79 79),Z181,Z181⟩,⟨(R Z1145 u94 94),Z5723,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z2212 u44 44),(R Z7304 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3205 u125 125)⟩,⟨⟨Z459,(R (R (R Z4771 u15 15) u72 72) u79 79),Z459,Z459⟩,⟨(R Z1408 u92 92),(R Z6310 u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7474 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3456⟩,⟨⟨Z593,(R (R Z5066 u15 15) u79 79),Z593,Z593⟩,⟨(R (R (R Z1658 u80 80) u92 92) u94 94),Z6666,(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R (R Z1658 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2578 49),(R Z7774 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4094,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,(R (R Z5298 u15 15) u79 79),Z993,Z993⟩,⟨Z1966,(R Z7094 u64 64),Z1966,Z1966⟩,(R u124 Z2984 124)⟩,⟨⟨Z247,Z4344,Z247,Z247⟩,⟨Z1184,Z5974,Z1184,Z1184⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z7399 u24 24) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,(R u127 Z3294 127)⟩,⟨⟨Z496,(R Z4840 u72 72),Z496,Z496⟩,⟨(R Z1439 u60 60),Z6382,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2475,(R (R Z7514 u40 40) u92 92),Z2475,Z2475⟩,Z3531⟩,⟨⟨Z715,Z5146,Z715,Z715⟩,⟨Z1750,Z6758,Z1750,Z1750⟩,(R u113 Z2617 113),Z3793⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4170,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1027,Z5441,Z1027,Z1027⟩,⟨Z2067,(R Z7177 u92 92),Z2067,Z2067⟩,(R u127 (R u124 Z3026 124) 127)⟩,⟨⟨Z292,Z4496,Z292,Z292⟩,⟨(R u93 Z1281 93),(R Z6058 u92 92),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2315 109),(R (R (R Z7423 u24 24) u80 80) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3328⟩,⟨⟨Z522,(R (R Z4931 u15 15) u79 79),Z522,Z522⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R Z6473 u24 24),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u113 Z2512 113),(R Z7597 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5208 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1817 u103 103),(R Z6794 u24 24),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 Z2745 56),Z3856⟩⟩,⟨⟨⟨Z141,(R (R Z4210 u15 15) u79 79),Z141,Z141⟩,⟨(R u93 Z1083 93),Z5589,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2158 u44 44),(R Z7238 u92 92),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4655,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1342,(R Z6190 u92 92),Z1342,Z1342⟩,⟨(R u45 Z2336 45),(R (R Z7445 u40 40) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3395⟩,⟨⟨(R Z564 u79 79),Z4997,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1581 93),Z6550,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R (R Z7689 u40 40) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3656⟩,⟨⟨Z923,(R (R Z5230 u15 15) u79 79),Z923,Z923⟩,⟨(R u108 Z1853 108),(R Z6902 u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z2786 u120 120),(R (R (R Z3983 u15 15) u72 72) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3998 u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z930,(R (R Z5238 u15 15) u79 79),Z930,Z930⟩,⟨(R u108 Z1858 108),(R (R Z6934 u24 24) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u127 Z2828 127)⟩,⟨⟨Z159,(R (R Z4219 u15 15) u79 79),Z159,Z159⟩,⟨(R Z1116 u24 24),Z5618,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z2175 108),(R Z7264 u64 64),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨Z364,(R Z4738 u72 72),Z364,Z364⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z6250 u92 92),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2358 109),(R Z7455 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3422⟩,⟨⟨Z570,Z5024,Z570,Z570⟩,⟨Z1606,Z6582,Z1606,Z1606⟩,⟨(R u113 Z2552 113),(R (R (R Z7711 u40 40) u64 64) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,(R (R Z5263 u15 15) u79 79),Z979,Z979⟩,⟨(R Z1945 u40 40),(R Z7069 u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2952⟩,⟨⟨(R Z190 u72 72),Z4262,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1165,Z5797,Z1165,Z1165⟩,⟨(R u108 Z2223 108),(R (R Z7332 u24 24) u92 92),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3242 127)⟩,⟨⟨Z472,(R (R (R Z4777 u15 15) u72 72) u79 79),Z472,Z472⟩,⟨Z1415,(R Z6342 u80 80),Z1415,Z1415⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z7484 u80 80),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3495⟩,⟨⟨Z618,Z5081,Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6683,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z7811 u40 40) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4123 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,Z5330,Z1004,Z1004⟩,⟨Z1974,(R Z7124 u92 92),Z1974,Z1974⟩,Z2990⟩,⟨⟨Z262,Z4404,Z262,Z262⟩,⟨Z1198,(R Z5998 u40 40),Z1198,Z1198⟩,⟨(R u108 Z2286 108),(R Z7409 u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,(R u124 Z3303 124)⟩,⟨⟨Z502,Z4915,Z502,Z502⟩,⟨(R u29 Z1473 29),Z6414,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2493 49),(R Z7542 u40 40),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3564⟩,⟨⟨(R Z722 u94 94),Z5173,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1762,(R Z6779 u80 80),Z1762,Z1762⟩,(R u124 Z2668 124),Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4193 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1037 u92 92),Z5457,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7192 u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u127 (R u124 Z3032 124) 127)⟩,⟨⟨(R Z297 u72 72),Z4534,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1299 93),Z6078,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2322 109),(R (R Z7429 u24 24) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3351⟩,⟨⟨(R Z537 u15 15),Z4947,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u29 Z1505 29),(R Z6486 u24 24),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),(R (R Z7637 u24 24) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5213 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1834,(R (R Z6828 u24 24) u64 64),Z1834,Z1834⟩,Z2768,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4012 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R (R Z5245 u15 15) u79 79),Z934,Z934⟩,⟨(R u108 Z1862 108),(R Z6940 u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩,⟨⟨Z163,(R (R Z4228 u15 15) u79 79),Z163,Z163⟩,⟨Z1127,Z5675,Z1127,Z1127⟩,⟨Z2182,(R Z7294 u80 80),Z2182,Z2182⟩,(R Z3179 u64 64)⟩,⟨⟨Z406,(R Z4754 u72 72),Z406,Z406⟩,⟨Z1362,Z6278,Z1362,Z1362⟩,⟨(R u109 Z2362 109),(R Z7459 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3430⟩,⟨⟨Z577,(R (R Z5057 u15 15) u79 79),Z577,Z577⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z6610 u40 40),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2556 113),Z7735,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4066,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z984,(R (R Z5278 u15 15) u79 79),Z984,Z984⟩,⟨(R Z1950 u40 40),(R (R Z7074 u40 40) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R Z2968 u60 60)⟩,⟨⟨Z194,Z4288,Z194,Z194⟩,⟨(R Z1173 u24 24),Z5879,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2241,(R Z7354 u40 40),Z2241,Z2241⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z478,(R Z4789 u72 72),Z478,Z478⟩,⟨Z1421,(R Z6358 u92 92),Z1421,Z1421⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R Z7488 u64 64) u80 80),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,Z3503⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5103,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6748,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),Z7846,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1015 u24 24),Z5376,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u39 Z1990 39),(R Z7150 u40 40),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2999⟩,⟨⟨Z269,Z4443,Z269,Z269⟩,⟨Z1232,Z6030,Z1232,Z1232⟩,⟨(R u45 Z2299 45),(R Z7413 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3319⟩,⟨⟨Z506,(R (R Z4923 u15 15) u79 79),Z506,Z506⟩,⟨(R u29 Z1483 29),Z6442,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2505 49),Z7558,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3585⟩,⟨⟨Z791,(R (R Z5195 u15 15) u79 79),Z791,Z791⟩,⟨(R u39 Z1783 39),(R Z6783 u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u113 Z2708 113),Z3843⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4201 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1041 u92 92),Z5479,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2136,(R Z7199 u80 80),Z2136,Z2136⟩,(R u127 Z3043 127)⟩,⟨⟨(R u39 Z307 39),Z4572,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1311,Z6114,Z1311,Z1311⟩,⟨Z2329,(R (R Z7434 u80 80) u92 92),Z2329,Z2329⟩,Z3357⟩,⟨⟨Z554,Z4974,Z554,Z554⟩,⟨(R u29 Z1509 29),(R (R Z6502 u40 40) u92 92),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2522,(R (R (R Z7666 u24 24) u40 40) u64 64),Z2522,Z2522⟩,Z3639⟩,⟨⟨Z904,(R (R Z5220 u15 15) u79 79),Z904,Z904⟩,⟨Z1845,(R Z6855 u64 64),Z1845,Z1845⟩,Z2778,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4024 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z959,(R (R Z5251 u15 15) u79 79),Z959,Z959⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6951 u40 40),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨Z167,(R (R Z4233 u15 15) u79 79),Z167,Z167⟩,⟨Z1140,Z5718,Z1140,Z1140⟩,⟨Z2209,(R Z7298 u80 80),Z2209,Z2209⟩,Z3183⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4768 u15 15) u72 72) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,(R Z6298 u80 80),Z1380,Z1380⟩,⟨Z2381,(R (R Z7465 u40 40) u80 80),Z2381,Z2381⟩,Z3452⟩,⟨⟨(R Z588 u44 44),(R (R Z5061 u15 15) u79 79),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z6622 u40 40),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2575,(R (R Z7747 u40 40) u64 64),Z2575,Z2575⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4082,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R (R Z5292 u15 15) u79 79),Z989,Z989⟩,⟨Z1961,(R (R Z7081 u64 64) u80 80),Z1961,Z1961⟩,(R u124 Z2976 124)⟩,⟨⟨(R u65 Z226 65),Z4326,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1180,Z5958,Z1180,Z1180⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z7376 u40 40) u64 64),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z488,(R Z4829 u72 72),Z488,Z488⟩,⟨Z1430,(R Z6370 u40 40),Z1430,Z1430⟩,⟨Z2469,(R (R Z7504 u24 24) u40 40),Z2469,Z2469⟩,Z3517⟩,⟨⟨Z693,Z5132,Z693,Z693⟩,⟨Z1736,Z6754,Z1736,Z1736⟩,(R u113 Z2614 113),Z3771⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4147,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1021,Z5426,Z1021,Z1021⟩,⟨(R (R u39 Z1998 39) u40 40),Z7168,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨Z283,Z4487,Z283,Z283⟩,⟨(R (R Z1252 u72 72) u120 120),Z6046,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u45 Z2312 45),(R Z7419 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3325⟩,⟨⟨Z510,(R (R Z4927 u15 15) u79 79),Z510,Z510⟩,⟨(R u93 Z1493 93),(R Z6458 u24 24),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R Z7576 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3613⟩,⟨⟨Z795,(R (R Z5202 u15 15) u79 79),Z795,Z795⟩,⟨(R Z1813 u103 103),(R Z6790 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2731 u125 125),Z3852⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4206 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),Z5527,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2154,Z7212,Z2154,Z2154⟩,(R u124 Z3080 124)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4602,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1327,Z6150,Z1327,Z1327⟩,⟨(R u45 Z2333 45),(R (R Z7442 u80 80) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3375⟩,⟨⟨(R Z561 u79 79),Z4985,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1555 29),(R Z6526 u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),(R (R Z7686 u24 24) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3647⟩,⟨⟨Z920,(R (R Z5226 u15 15) u79 79),Z920,Z920⟩,⟨Z1850,Z6875,Z1850,Z1850⟩,(R Z2782 u120 120),(R Z3974 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4050,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R (R Z5258 u15 15) u79 79),Z969,Z969⟩,⟨(R Z1920 u103 103),(R Z7030 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2933 113)⟩,⟨⟨Z183,(R (R Z4246 u15 15) u79 79),Z183,Z183⟩,⟨(R Z1146 u94 94),Z5733,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u108 Z2217 108),(R Z7305 u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R (R Z3206 u94 94) u125 125)⟩,⟨⟨Z460,(R (R (R Z4772 u15 15) u72 72) u79 79),Z460,Z460⟩,⟨(R Z1409 u92 92),(R (R Z6318 u40 40) u80 80),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7477 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3458⟩,⟨⟨(R u108 Z595 108),(R (R Z5067 u15 15) u79 79),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1659,Z6674,Z1659,Z1659⟩,⟨(R u49 Z2579 49),(R (R Z7775 u40 40) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,(R (R Z5301 u15 15) u79 79),Z997,Z997⟩,⟨Z1969,(R Z7099 u40 40),Z1969,Z1969⟩,(R u124 Z2985 124)⟩,⟨⟨Z249,Z4350,Z249,Z249⟩,⟨Z1193,Z5978,Z1193,Z1193⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z7400 u80 80) u92 92),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z497,(R Z4847 u72 72),Z497,Z497⟩,⟨(R u29 Z1468 29),Z6386,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2478 108),(R Z7523 u40 40),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3534⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z5152,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1752,Z6761,Z1752,Z1752⟩,Z2628,Z3794⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4172,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1028,Z5445,Z1028,Z1028⟩,⟨(R (R Z2078 u72 72) u103 103),Z7185,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u124 Z3028 124)⟩,⟨⟨Z293,Z4518,Z293,Z293⟩,⟨(R u93 Z1286 93),Z6062,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2317 109),(R (R Z7424 u24 24) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3333⟩,⟨⟨Z528,(R (R Z4932 u15 15) u79 79),Z528,Z528⟩,⟨(R u29 Z1501 29),(R Z6474 u24 24),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),(R (R Z7611 u40 40) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5209 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,(R Z6798 u40 40),Z1818,Z1818⟩,(R u56 Z2748 56),Z3857⟩⟩,⟨⟨⟨Z146,(R (R Z4211 u15 15) u79 79),Z146,Z146⟩,⟨Z1091,Z5592,Z1091,Z1091⟩,⟨(R Z2159 u44 44),(R Z7239 u92 92),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4656,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1343,Z6214,Z1343,Z1343⟩,⟨(R u45 Z2337 45),(R Z7447 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3397⟩,⟨⟨Z565,Z5003,Z565,Z565⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6554,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2531 49),(R Z7695 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3672⟩,⟨⟨Z924,(R (R Z5233 u15 15) u79 79),Z924,Z924⟩,⟨Z1854,Z6907,Z1854,Z1854⟩,Z2787,(R (R (R Z3984 u15 15) u72 72) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24725 ok24725)
