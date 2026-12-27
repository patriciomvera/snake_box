import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s38918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443662517) (lf 7305658333195195957270) (lf 57349)) (node (lf 1286173) (lf 1335320) (lf 1286173) (lf 1286173)) (node (lf 31339772715033) (lf 6715326497336932417564) (lf 31339772715033) (lf 31339772715033)) (node (lf 14430134419) (lf 15972810779) (lf 14430134419) (lf 14430134419))) (node (node (lf 13745036271623) (lf 3547567) (lf 17181573200) (lf 13745036271623)) (node (lf 127005875364007) (lf 878307491996762156) (lf 127005875364007) (lf 127005875364007)) (node (lf 516151) (lf 94568603549726) (lf 516151) (lf 516151)) (node (lf 14564376776) (lf 114358336749576) (lf 14564376776) (lf 14564376776))) (node (node (lf 112711552835717) (lf 3359031) (lf 1153035864956862502) (lf 112711552835717)) (node (lf 11611185293) (lf 13691805772) (lf 11611185293) (lf 11611185293)) (node (lf 44535120453641) (lf 7527082324569524437036) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153045214564942032) (lf 108861046964236) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1220629) (lf 3178857) (lf 9003074071839315427408) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 900805692213133336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724082885) (lf 7896125297933001785398) (lf 114912724082885) (lf 114912724082885)) (node (lf 15503777959) (lf 1153022669206519822) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 1335443) (lf 1112522164304265398) (lf 130852890460196) (lf 1335443)) (node (lf 10551960982613777399830) (lf 918841536836894748) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864792845495992488) (lf 7895981168451274506268) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 65426915254295) (lf 882796796832153638) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 92918464454791) (lf 3457297) (lf 17181818990) (lf 92918464454791)) (node (lf 57727112224777) (lf 900827139535339566) (lf 57727112224777) (lf 57727112224777)) (node (lf 175926223011896) (lf 8265006123018195828766) (lf 175926223011896) (lf 175926223011896)) (node (lf 1826971) (lf 7969741112153366380552) (lf 1826971) (lf 1826971))) (node (node (lf 9961448974183116652550) (lf 3547567) (lf 1153035866164822072) (lf 9961448974183116652550)) (node (lf 12819226791) (lf 900799095143333904) (lf 12819226791) (lf 12819226791)) (node (lf 114912455614661) (lf 8265060173910305767468) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 8781388846397831544844) (lf 1892547) (lf 1892547))) (node (node (lf 98966516703364) (lf 3252619) (lf 98966516703364) (lf 98966516703364)) (node (lf 134702322458773) (lf 819747494782369816) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707854109071898132620) (lf 8265105225299742343240) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960523) (lf 135249863294996) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 11074084997) (lf 1693417238545760312) (lf 108863999754296) (lf 11074084997)) (node (lf 1400995) (lf 864780749256523806) (lf 1400995) (lf 1400995)) (node (lf 1548443) (lf 7084369465202851627036) (lf 1548443) (lf 1548443)) (node (lf 135804116164759) (lf 140751448268880) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 11476770955) (lf 3490077) (lf 9002839860469435924516) (lf 11476770955)) (node (lf 15637749925) (lf 864791194952532022) (lf 15637749925) (lf 15637749925)) (node (lf 1613893) (lf 6715425583125804515368) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 7674737322161552801800) (lf 14832738461) (lf 14832738461))) (node (node (lf 11745222791) (lf 3440973) (lf 8560226106682844512324) (lf 11745222791)) (node (lf 12953444497) (lf 6715371526736136437776) (lf 12953444497) (lf 12953444497)) (node (lf 128107668971721) (lf 7896071250339426730030) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 8560181039900245147660) (lf 7852564517) (lf 7852564517))) (node (node (lf 100615985488007) (lf 79167186206736) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 918829986595848216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16040648847) (lf 10403020812) (lf 16040648847) (lf 16040648847)) (node (lf 13429720636300764741676) (lf 7305793440084505690132) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 4764852231) (lf 210014103650366) (lf 135253084520516) (lf 4764852231)) (node (lf 6641602578041397330052) (lf 774711505823563816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559213) (lf 123155772080156) (lf 12953559213) (lf 12953559213)) (node (lf 48934106505241) (lf 78074452492296) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 81000833945388945089052676) (lf 3260711) (lf 8707836070477622345764) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 1008913531800387648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736542807803314182) (lf 7896107275837910876200) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944728738600517712) (lf 1153052355618258952) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9731940489) (lf 3391835) (lf 9076734941847163109446) (lf 9731940489)) (node (lf 92487031301390908245950482) (lf 7084369458605781860368) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13758980235) (lf 7527172400960118521908) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 101164599672846) (lf 7047274535) (lf 7047274535))) (node (node (lf 31337759285257) (lf 107213926793240) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802505322663) (lf 963875879145439256) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027432137) (lf 1107970730417373204) (lf 14027432137) (lf 14027432137)) (node (lf 7986913395) (lf 107762206408726) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1106053) (lf 974963) (lf 8707800033984021921814) (lf 1106053)) (node (lf 10478164998020038606860) (lf 711654507528044572) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362543157) (lf 86871887822876) (lf 4362543157) (lf 4362543157)) (node (lf 7852466245) (lf 16510050422) (lf 7852466245) (lf 7852466245))) (node (node (lf 13745036271621) (lf 3293449) (lf 134154915053656) (lf 13745036271621)) (node (lf 8486285992611741450374) (lf 918841537910636588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575607) (lf 8264925058224903012382) (lf 12953575607) (lf 12953575607)) (node (lf 761939) (lf 130851011411976) (lf 761939) (lf 761939))) (node (node (lf 7527046280383705464964) (lf 3391803) (lf 7674728341350577111096) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 14362001475) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 7084369473998944649260) (lf 48933703852101) (lf 48933703852101)) (node (lf 876645) (lf 129751768203276) (lf 876645) (lf 876645))) (node (node (lf 29139004497941) (lf 3178861) (lf 1153055659521900632) (lf 29139004497941)) (node (lf 134702591025331) (lf 10469212184) (lf 134702591025331) (lf 134702591025331)) (node (lf 112713566560397) (lf 117659958689846) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047258153) (lf 8559964871516177481748) (lf 7047258153) (lf 7047258153)))) (node (node (node (lf 872488965) (lf 7986913337) (lf 101166210285606) (lf 872488965)) (node (lf 855771350710796430) (lf 10940022812) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105565532881064) (lf 6715398554930970476572) (lf 105565532881064) (lf 105565532881064)) (node (lf 103367511432038939215151126) (lf 140748629696550) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 110512261177481) (lf 3162391) (lf 6789149506826970382372) (lf 110512261177481)) (node (lf 11342766245) (lf 1008913530592428078) (lf 11342766245) (lf 11342766245)) (node (lf 141300197728441) (lf 8265042151815214858270) (lf 141300197728441) (lf 141300197728441)) (node (lf 999920077649821850) (lf 7305739390291907379208) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 96216999387275) (lf 3293509) (lf 9003056044246666379320) (lf 96216999387275)) (node (lf 16040583343) (lf 6420169578360718196752) (lf 16040583343) (lf 16040583343)) (node (lf 119311039013063) (lf 123156845821996) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925283) (lf 7969741114352389636108) (lf 1925283) (lf 1925283))) (node (node (lf 47830433718291) (lf 3449251) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002839869819446395028) (lf 11274616856) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040730827) (lf 117661435084876) (lf 16040730827) (lf 16040730827)) (node (lf 15906726059) (lf 7231862348601457147924) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 13221601413) (lf 17248919773) (lf 129754720993336) (lf 13221601413)) (node (lf 29140078338053) (lf 900827138461597726) (lf 29140078338053) (lf 29140078338053)) (node (lf 1466539) (lf 100066027552796) (lf 1466539) (lf 1466539)) (node (lf 8191327264458147414166) (lf 1071984265065775208) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 7453250302387237781643) (lf 3440927) (lf 7969876235535350530084) (lf 7453250302387237781643)) (node (lf 12416524425) (lf 1008906378532118582) (lf 12416524425) (lf 12416524425)) (node (lf 97926681079912863791333380) (lf 98967321215016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 9002902895471056437256) (lf 794719) (lf 794719))) (node (node (lf 9346855575561) (lf 3244369) (lf 8560262135479863541828) (lf 9346855575561)) (node (lf 12953395345) (lf 92368640737296) (lf 12953395345) (lf 12953395345)) (node (lf 8560262142083443769540) (lf 109962840309806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 8560262104693537964044) (lf 15638241477) (lf 15638241477))) (node (node (lf 819742003734659206) (lf 774698305241579536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957911) (lf 819754091852234776) (lf 101717107957911) (lf 101717107957911)) (node (lf 1071978771065159822) (lf 1044920335097200652) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15906676941) (lf 1153030366190682132) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 127556637229126) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 864783498371137576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058205) (lf 7379454321087469649950) (lf 12685058205) (lf 12685058205)) (node (lf 6510288921) (lf 7674512142180183867400) (lf 6510288921) (lf 6510288921))) (node (node (lf 112709673787531) (lf 3457321) (lf 9003056033251550101540) (lf 112709673787531)) (node (lf 33538124849165) (lf 918844286085726280) (lf 33538124849165) (lf 33538124849165)) (node (lf 15503794375) (lf 112161460944936) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457315920) (lf 81373255860236) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 936828446616682632) (lf 3318163) (lf 1153040265150922822) (lf 936828446616682632)) (node (lf 12282388627) (lf 105562780467216) (lf 12282388627) (lf 12282388627)) (node (lf 1679437) (lf 112162266251316) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 127552879132686) (lf 7986798663) (lf 7986798663))) (node (node (lf 10330573028832560988180) (lf 105564055535640) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651925142) (lf 963880277192015896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027399313) (lf 936833944711200790) (lf 14027399313) (lf 14027399313)) (node (lf 16577896691) (lf 127553416003606) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1597573) (lf 7986667575) (lf 91270471270436) (lf 1597573)) (node (lf 846763051944411276) (lf 810737553593761820) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737953443865) (lf 7379454319987958022172) (lf 35737953443865) (lf 35737953443865)) (node (lf 12544200349672228290580) (lf 828752501791981604) (lf 12544200349672228290580) (lf 12544200349672228290580))) (node (node (lf 40134926016521) (lf 3244301) (lf 134155988795496) (lf 40134926016521)) (node (lf 31338833174565) (lf 1008913530458210348) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292319) (lf 98966650126366) (lf 12819292319) (lf 12819292319)) (node (lf 680011) (lf 6125057697579801018376) (lf 680011) (lf 680011))) (node (node (lf 1171471) (lf 3522875) (lf 1153029269094957112) (lf 1171471)) (node (lf 61026049810471) (lf 15033983072) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933166948361) (lf 100067101294636) (lf 48933166948361) (lf 48933166948361)) (node (lf 106994141370981130044981282) (lf 17181016076) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3557007381) (lf 3342701) (lf 1153056760912593012) (lf 3557007381)) (node (lf 103916265447589) (lf 864777994168942616) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912724033677) (lf 109964048269376) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108474212521) (lf 101165002326036) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 1409392645) (lf 7852597337) (lf 118758396592166) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 774708756708950046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516147) (lf 8264925057125391384604) (lf 516147) (lf 516147)) (node (lf 122610110881991) (lf 1071957876786708536) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 900812293645844612) (lf 3408153) (lf 8560036937906308562980) (lf 900812293645844612)) (node (lf 12416524455) (lf 864790095440904244) (lf 12416524455) (lf 12416524455)) (node (lf 565315) (lf 8265105202209998159902) (lf 565315) (lf 565315)) (node (lf 6510321693) (lf 1153022668803866632) (lf 6510321693) (lf 6510321693))) (node (node (lf 96217938927759) (lf 3227975) (lf 1153055657374416952) (lf 96217938927759)) (node (lf 131404458746023) (lf 7379400270195359711248) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502125705) (lf 7896017207143898185774) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876069) (lf 9076626823570268815372) (lf 1876069) (lf 1876069))) (node (node (lf 47832447000599) (lf 3416479) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796967) (lf 900814488306286616) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027382927) (lf 738675560167014408) (lf 14027382927) (lf 14027382927)) (node (lf 1071986469458493610) (lf 7674593213570546450452) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 7231862348606289805445) (lf 140753864851676) (lf 17181376568) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 963857187447791646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 105563585773596) (lf 1548349) (lf 1548349)) (node (lf 9076798001593970114710) (lf 1108016360619688046) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 42334217674763) (lf 3178789) (lf 9076680879959936892964) (lf 42334217674763)) (node (lf 8560118005452542083208) (lf 12214362166) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1026932878649893058) (lf 7896026211044618059816) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 778271) (lf 9002947931467330224136) (lf 778271) (lf 778271))) (node (node (lf 1224988445433233416) (lf 3473749) (lf 1153049061109858372) (lf 1224988445433233416)) (node (lf 105564794618000) (lf 94567664025616) (lf 105564794618000) (lf 105564794618000)) (node (lf 8560262142083443769480) (lf 8265105211006091182126) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 9003074034455920082956) (lf 15906676901) (lf 15906676901))) (node (node (lf 963870386419851398) (lf 918813493921603600) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802505339063) (lf 963869282075574296) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750395977) (lf 1044920335231418382) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 1153035863748902932) (lf 1957999) (lf 1957999)))) (node (node (node (lf 10134610055) (lf 3227907) (lf 135253218738246) (lf 10134610055)) (node (lf 88859811120685952419553314) (lf 918826693899681832) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1548445) (lf 92369580261406) (lf 1548445) (lf 1548445)) (node (lf 6510288969) (lf 7305586267904576503816) (lf 6510288969) (lf 6510288969))) (node (node (lf 86321394720901) (lf 3457325) (lf 8560118003799113007142) (lf 86321394720901)) (node (lf 11068532865973856059428) (lf 13422362659) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8486466154191170060422) (lf 6641611587432091074604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345490641) (lf 8559955859918876213260) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 5570224147) (lf 3473761) (lf 8560262142076933308496) (lf 5570224147)) (node (lf 31339638579237) (lf 112159850332176) (lf 31339638579237) (lf 31339638579237)) (node (lf 59928820162573) (lf 7379562420672666271798) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 6125057700878335901710) (lf 16577798375) (lf 16577798375))) (node (node (lf 237595) (lf 112161125400600) (lf 237595) (lf 237595)) (node (lf 1515577) (lf 1008918473160097816) (lf 1515577) (lf 1515577)) (node (lf 123709085556881) (lf 12349300792) (lf 123709085556881) (lf 123709085556881)) (node (lf 16309182643) (lf 17181098006) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1597575) (lf 135805189939383) (lf 114360215797796) (lf 1597575)) (node (lf 8117414155484147122316) (lf 900805692213452828) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288719541) (lf 6420241642551826022428) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 1044925283906158628) (lf 1761367) (lf 1761367))) (node (node (lf 79791760605864921497911300) (lf 3244303) (lf 135255768875116) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 13087637548) (lf 57728185999399) (lf 57728185999399)) (node (lf 1441187619047702584) (lf 8264961087021922041886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810635) (lf 6789149491433807593480) (lf 1810635) (lf 1810635))) (node (node (lf 25840603766799) (lf 3440961) (lf 8560226100085774745656) (lf 25840603766799)) (node (lf 11142328850567594852366) (lf 774698303697911824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729796874249) (lf 7527172396562072010796) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 7305649320498383061004) (lf 1876163) (lf 1876163))) (node (node (lf 85771907383428) (lf 3309935) (lf 85771907383428) (lf 85771907383428)) (node (lf 134702591025317) (lf 1008893184392282136) (lf 134702591025317) (lf 134702591025317)) (node (lf 130305886822541) (lf 8265105220901695832128) (lf 130305886822541) (lf 130305886822541)) (node (lf 1049465172316979368) (lf 118757188632596) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 4630683653) (lf 1693418338862825560) (lf 134151559610406) (lf 4630683653)) (node (lf 352291) (lf 810737553727979550) (lf 352291) (lf 352291)) (node (lf 11584834534455200006170) (lf 7527082315773431414812) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311441649815) (lf 1098986071620747332) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1006739467) (lf 3375389) (lf 7969822192339821985828) (lf 1006739467)) (node (lf 128105521160359) (lf 918833290969448500) (lf 128105521160359) (lf 128105521160359)) (node (lf 1614019) (lf 8264916056523206393896) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 8560172030501967134728) (lf 15101305037) (lf 15101305037))) (node (node (lf 10671480971) (lf 3375433) (lf 8560181070686570725444) (lf 10671480971)) (node (lf 12953444525) (lf 7084261372214724771856) (lf 12953444525) (lf 12953444525)) (node (lf 114912455598217) (lf 7896026214343152943150) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 7969876222341210996748) (lf 7047258149) (lf 7047258149))) (node (node (lf 84023517546408279781031942) (lf 3441023) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424767508503) (lf 11543085080) (lf 65424767508503) (lf 65424767508503)) (node (lf 16040681671) (lf 1044920334828765192) (lf 16040681671) (lf 16040681671)) (node (lf 1639370194860933196) (lf 8560117993903508357140) (lf 1639370194860933196) (lf 1639370194860933196)))) (node (node (node (lf 2617319431) (lf 134156258083004) (lf 127556503011396) (lf 2617319431)) (node (lf 99517145063557) (lf 10603487262) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074925) (lf 8265060165114212745244) (lf 4094074925) (lf 4094074925)) (node (lf 729175) (lf 7305541231908302716936) (lf 729175) (lf 729175))) (node (node (lf 42334217707533) (lf 3326245) (lf 9002902910864219226148) (lf 42334217707533)) (node (lf 15772000427) (lf 918839888039215168) (lf 15772000427) (lf 15772000427)) (node (lf 1026932878448541828) (lf 7896071247040891846696) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1827031) (lf 9002983960264349253640) (lf 1827031) (lf 1827031))) (node (node (lf 79724190736521) (lf 3408215) (lf 7969930297422576746566) (lf 79724190736521)) (node (lf 3691421747) (lf 95667175669776) (lf 3691421747) (lf 3691421747)) (node (lf 5167996939) (lf 8264961099116549947444) (lf 5167996939) (lf 5167996939)) (node (lf 1892455) (lf 8559964868217642598414) (lf 1892455) (lf 1892455))) (node (node (lf 48929945346069) (lf 89620666875928) (lf 48929945346069) (lf 48929945346069)) (node (lf 100617327796375) (lf 963870381587218456) (lf 100617327796375) (lf 100617327796375)) (node (lf 1513262256791060552) (lf 828747553519894548) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040943791) (lf 1153049057888632852) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 129756331606096) (lf 13355901063)) (node (lf 100617059377319) (lf 13087604776) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592287) (lf 7379472335485979164702) (lf 4362592287) (lf 4362592287)) (node (lf 123709622509769) (lf 91268592222216) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 112710479126669) (lf 3506479) (lf 1153029267886997542) (lf 112710479126669)) (node (lf 11611234469) (lf 963882483530252364) (lf 11611234469) (lf 11611234469)) (node (lf 57729259987013) (lf 7895990184446622285868) (lf 57729259987013) (lf 57729259987013)) (node (lf 141302345441489) (lf 90169349013516) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 14161191059) (lf 3162467) (lf 1153040265822011472) (lf 14161191059)) (node (lf 31339638464533) (lf 774704900767711256) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344827885064449117683724) (lf 105565330604086) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911047) (lf 7969732108252646506510) (lf 16040911047) (lf 16040911047))) (node (node (lf 1286299) (lf 117660831105048) (lf 1286299) (lf 1286299)) (node (lf 3825655861) (lf 15033171992) (lf 3825655861) (lf 3825655861)) (node (lf 712787) (lf 13959913552) (lf 712787) (lf 712787)) (node (lf 7852679221) (lf 7969732112650693017622) (lf 7852679221) (lf 7852679221)))))) (node (node (node (node (node (lf 90117) (lf 16443547829) (lf 7674674279463350894614) (lf 90117)) (node (lf 10478020865789331144716) (lf 548888) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825655849) (lf 7084261378811794538524) (lf 3825655849) (lf 3825655849)) (node (lf 16309182611) (lf 15973179502) (lf 16309182611) (lf 16309182611))) (node (node (lf 22541129293831) (lf 3178761) (lf 127557845188696) (lf 22541129293831)) (node (lf 127005875298439) (lf 900814488306475052) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228243487) (lf 7084333437505344225310) (lf 4228243487) (lf 4228243487)) (node (lf 123159866687688) (lf 118756383326216) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 112711552966797) (lf 3408183) (lf 8560262118987189125158) (lf 112711552966797)) (node (lf 15906218149) (lf 1008923977362178134) (lf 15906218149) (lf 15906218149)) (node (lf 57730333745223) (lf 7896017206044386557996) (lf 57730333745223) (lf 57730333745223)) (node (lf 1153045214564909264) (lf 114358605185036) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 15944596496403) (lf 3211625) (lf 1153051260938453072) (lf 15944596496403)) (node (lf 93091568025198314593222676) (lf 918820090991050776) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130306155323595) (lf 8265060179407863906358) (lf 130306155323595) (lf 130306155323595)) (node (lf 9076870068535266164902) (lf 1153040261392826382) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 1597587) (lf 135805122822326) (lf 134151425392676) (lf 1597587)) (node (lf 10551960982613777399822) (lf 963856087936163868) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105565532897460) (lf 8264916049926136627228) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426780905495) (lf 972868789379727398) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 110512261111943) (lf 3490065) (lf 135256305746036) (lf 110512261111943)) (node (lf 57728185999369) (lf 918829992434565166) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953575609) (lf 105563719991326) (lf 12953575609) (lf 12953575609)) (node (lf 1728715) (lf 8560036922513145774088) (lf 1728715) (lf 1728715))) (node (node (lf 9961448981879765196806) (lf 3178821) (lf 9076770962947600744504) (lf 9961448981879765196806)) (node (lf 11745419407) (lf 918813493921251344) (lf 11745419407) (lf 11745419407)) (node (lf 119310502125765) (lf 112161729380396) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892515) (lf 9002749775282748817420) (lf 1892515) (lf 1892515))) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 864783491727163416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8707854107422429315212) (lf 117661166649416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960491) (lf 17181081620) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 13221568645) (lf 17248985325) (lf 114361557975096) (lf 13221568645)) (node (lf 1466531) (lf 878307491057238046) (lf 1466531) (lf 1466531)) (node (lf 1564851) (lf 7527091322972686172188) (lf 1564851) (lf 1564851)) (node (lf 135804653068487) (lf 1044953871208480856) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 13624254603) (lf 3522845) (lf 9076626836764408348708) (lf 13624254603)) (node (lf 101716168319113) (lf 878307492667850806) (lf 101716168319113) (lf 101716168319113)) (node (lf 5167980613) (lf 7084360464600666636328) (lf 5167980613) (lf 5167980613)) (node (lf 1810589) (lf 7969885227341442498568) (lf 1810589) (lf 1810589))) (node (node (lf 11745353871) (lf 3457357) (lf 9002947964452679057476) (lf 11745353871)) (node (lf 12953428137) (lf 7084306408210998558736) (lf 12953428137) (lf 12953428137)) (node (lf 119311039013001) (lf 8265006131814288850990) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 8560226075896518934540) (lf 6778560549) (lf 6778560549))) (node (node (lf 118208171532423) (lf 79169333690384) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104703966975552176150) (lf 963865983540641816) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1071978771065159878) (lf 738675560435449868) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1639370194458083372) (lf 7674728321559367811092) (lf 1639370194458083372) (lf 1639370194458083372)))) (node (node (node (lf 2617434119) (lf 1720439936224313406) (lf 17181474884) (lf 2617434119)) (node (lf 8412526040113757855906) (lf 783718705078321192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559197) (lf 6641584558137745408030) (lf 12953559197) (lf 12953559197)) (node (lf 5973401625) (lf 7231763262812585050120) (lf 5973401625) (lf 5973401625))) (node (node (lf 81000834017446539126980612) (lf 3309863) (lf 9076770951952484466724) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 12886237248) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 8265042157312772997160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738600517712) (lf 1153055654153191432) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114908697043081) (lf 3440987) (lf 1153035867104346182) (lf 114908697043081)) (node (lf 12282405043) (lf 7527091316375616405520) (lf 12282405043) (lf 12282405043)) (node (lf 1925323) (lf 8265042163909842763828) (lf 1925323) (lf 1925323)) (node (lf 7986864231) (lf 108861181181966) (lf 7986864231) (lf 7986864231))) (node (node (lf 48929945329673) (lf 98966985670680) (lf 48929945329673) (lf 48929945329673)) (node (lf 135801968320663) (lf 1008911876090232856) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101206733) (lf 140747891441684) (lf 15101206733) (lf 15101206733)) (node (lf 7986896979) (lf 108861718052886) (lf 7986896979) (lf 7986896979))))) (node (node (node (node (lf 1138821) (lf 974951) (lf 1153035863883120662) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 878288799225069596) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 31339638497305) (lf 6346436651858344083484) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973254165) (lf 2097179) (lf 5973254165) (lf 5973254165))) (node (node (lf 40133852209157) (lf 3326217) (lf 135254426697816) (lf 40133852209157)) (node (lf 8486322021408760414342) (lf 963864889196724268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575599) (lf 95668115193886) (lf 12953575599) (lf 12953575599)) (node (lf 761931) (lf 134149546344456) (lf 761931) (lf 761931))) (node (node (lf 7527046286980976582794) (lf 3440955) (lf 8560172056890246201400) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 14362894422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 7527091331768779194412) (lf 57729796874309) (lf 57729796874309)) (node (lf 827427) (lf 130851279847436) (lf 827427) (lf 827427))) (node (node (lf 1946361877) (lf 3195245) (lf 1153056759033544792) (lf 1946361877)) (node (lf 99517816152213) (lf 756691601501437976) (lf 99517816152213) (lf 99517816152213)) (node (lf 130305886871693) (lf 123157516910646) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047028777) (lf 1153003977911222292) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 1409359877) (lf 7986815065) (lf 107763280150566) (lf 1409359877)) (node (lf 999886538786652302) (lf 10469531676) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516157) (lf 7084333436405832597532) (lf 516157) (lf 516157)) (node (lf 119311441748167) (lf 882806692436803640) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 756683911430455428) (lf 3211543) (lf 7231871364596804927524) (lf 756683911430455428)) (node (lf 101716168335525) (lf 11678277678) (lf 101716168335525) (lf 101716168335525)) (node (lf 17248559293) (lf 109961766567966) (lf 17248559293) (lf 17248559293)) (node (lf 1810525) (lf 7674674271766769500168) (lf 1810525) (lf 1810525))) (node (node (lf 9731956875) (lf 3342661) (lf 1153049060304551992) (lf 9731956875)) (node (lf 16040452239) (lf 6641530507245635469328) (lf 16040452239) (lf 16040452239)) (node (lf 128107132035271) (lf 7084360467899201519662) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990851) (lf 7674674273965792755724) (lf 1990851) (lf 1990851))) (node (node (lf 17044108140551) (lf 3539321) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857884217955877012) (lf 783720896249823256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027415695) (lf 123158993305676) (lf 14027415695) (lf 14027415695)) (node (lf 16040943819) (lf 7969732111551181389844) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 11074183301) (lf 17248919741) (lf 130854232637496) (lf 11074183301)) (node (lf 55528894341157) (lf 918823944785068062) (lf 55528894341157) (lf 55528894341157)) (node (lf 1466523) (lf 7527136358968959959068) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061571222) (lf 1108013062084804712) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1155085) (lf 3473695) (lf 8560172045895129923620) (lf 1155085)) (node (lf 15637881001) (lf 1008913531129298998) (lf 15637881001) (lf 15637881001)) (node (lf 125907840344261) (lf 7084369471799921393704) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338079) (lf 1153030365385375752) (lf 6510338079) (lf 6510338079))) (node (node (lf 44531361898509) (lf 3375445) (lf 9002983993249698086980) (lf 44531361898509)) (node (lf 864786797510852752) (lf 6420241635954756255760) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 7969930299079227113608) (lf 7896125293534955274286) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 8707836057283482812428) (lf 15638241445) (lf 15638241445))) (node (node (lf 963857191810515078) (lf 878296495001272336) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802102669491) (lf 864790088797028376) (lf 135802102669491) (lf 135802102669491)) (node (lf 1071978771065127054) (lf 10403037198) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 15906676909) (lf 7969930269934786052116) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 129755660517446) (lf 10134560903)) (node (lf 1368103) (lf 900812295390167080) (lf 1368103) (lf 1368103)) (node (lf 1548469) (lf 7527028273677414498334) (lf 1548469) (lf 1548469)) (node (lf 729161) (lf 1153002877594271752) (lf 729161) (lf 729161))) (node (node (lf 95118293049483) (lf 3375405) (lf 9076843009546522525732) (lf 95118293049483)) (node (lf 59927477723173) (lf 918844280247222339) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512007) (lf 8265105207707556298792) (lf 13490512007) (lf 13490512007)) (node (lf 1585320401323098192) (lf 6051198665889813790732) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1204243) (lf 3375457) (lf 1153049061244076102) (lf 1204243)) (node (lf 16308953267) (lf 7527172381168909221904) (lf 16308953267) (lf 16308953267)) (node (lf 59928551710789) (lf 8265105214304626065460) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798631) (lf 130851414065166) (lf 7986798631) (lf 7986798631))) (node (node (lf 10330573028832560988168) (lf 107215269134360) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076626847213796245654) (lf 1008916274136809496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101206673) (lf 1044920335768289302) (lf 15101206673) (lf 15101206673)) (node (lf 16443662547) (lf 129752439291926) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1138823) (lf 7986798679) (lf 101166076067876) (lf 1138823)) (node (lf 990878240020267148) (lf 819740898585133084) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362543145) (lf 7527028272577902870556) (lf 4362543145) (lf 4362543145)) (node (lf 12544308438262711205908) (lf 882795697320525860) (lf 12544308438262711205908) (lf 12544308438262711205908))) (node (node (lf 40134926082057) (lf 3293453) (lf 135255500439656) (lf 40134926082057)) (node (lf 22542605918217) (lf 11543085091) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819226783) (lf 7084369466302363254814) (lf 12819226783) (lf 12819226783)) (node (lf 12765570287955020955674) (lf 6789140484234552836104) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 17043571204107) (lf 3350935) (lf 7674737348549831868472) (lf 17043571204107)) (node (lf 34637770711055) (lf 702640708586242064) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259970569) (lf 7527136367765052981292) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 6125057699778824273932) (lf 1892581) (lf 1892581))) (node (node (lf 99516339626131) (lf 3211631) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 900806791724777496) (lf 103916265447573) (lf 103916265447573)) (node (lf 130306155323533) (lf 7896125303430559924288) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108541542600) (lf 107762072190996) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 2483134469) (lf 7852597305) (lf 127554489745446) (lf 2483134469)) (node (lf 1335331) (lf 878296495940796446) (lf 1335331) (lf 1335331)) (node (lf 516139) (lf 95667980976156) (lf 516139) (lf 516139)) (node (lf 135804653084887) (lf 936856485035114564) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 900812294115631238) (lf 3424537) (lf 1153012775078117412) (lf 900812294115631238)) (node (lf 11342766217) (lf 878307492533633076) (lf 11342766217) (lf 11342766217)) (node (lf 581699) (lf 117658348077086) (lf 581699) (lf 581699)) (node (lf 761933) (lf 7305793433487435923464) (lf 761933) (lf 761933))) (node (node (lf 10671497359) (lf 3260743) (lf 1153056756886061112) (lf 10671497359)) (node (lf 131403384938639) (lf 7526974222785304559632) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147913) (lf 8264952088618760306734) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 1153022669072302092) (lf 7315726437) (lf 7315726437))) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 918828887084204056) (lf 34638441930791) (lf 34638441930791)) (node (lf 16040845521) (lf 747682759421771784) (lf 16040845521) (lf 16040845521)) (node (lf 1941613) (lf 8560036929110215540756) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1105927) (lf 140753864851644) (lf 108864805060676) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 963877533244899358) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575925) (lf 7527172387765978988572) (lf 4362575925) (lf 4362575925)) (node (lf 1777753) (lf 5460866824533992112136) (lf 1777753) (lf 1777753))) (node (node (lf 15944059559941) (lf 3195173) (lf 1153029267752779812) (lf 15944059559941)) (node (lf 3154485291) (lf 13087719478) (lf 3154485291) (lf 3154485291)) (node (lf 918844288368394372) (lf 8264961092519480180776) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101321431) (lf 9076734907762302648328) (lf 15101321431) (lf 15101321431))) (node (node (lf 1225023080250851340) (lf 3490133) (lf 1153052359644790852) (lf 1225023080250851340)) (node (lf 105564794585232) (lf 6715398548333900709904) (lf 105564794585232) (lf 105564794585232)) (node (lf 8560262142083443753096) (lf 117659421818926) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 81373390077966) (lf 16443547845) (lf 16443547845))) (node (node (lf 7896026205551422750854) (lf 10939924496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 1008905279020367896) (lf 101717107859607) (lf 101717107859607)) (node (lf 44535388905489) (lf 10403086356) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449960495) (lf 8560262109091584475156) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 11208351879) (lf 3260675) (lf 17181491270) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 1008898686447255592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 6420241643651337650206) (lf 1564735) (lf 1564735)) (node (lf 53332287234073) (lf 7674521149379438624776) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 95117487743109) (lf 3506477) (lf 1153022670817132582) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 13422362691) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1646665) (lf 6715398563727063498796) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 82472767504396) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 82814444134824463330082835) (lf 3490145) (lf 8707836094666878156880) (lf 82814444134824463330082835)) (node (lf 29140480991253) (lf 117657408552976) (lf 29140480991253) (lf 29140480991253)) (node (lf 59928551661581) (lf 7527136373262611120182) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 6789140487533087719438) (lf 15638257863) (lf 15638257863))) (node (node (lf 253979) (lf 112155286855704) (lf 253979) (lf 253979)) (node (lf 35737953558581) (lf 13690830872) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709085524113) (lf 13153894427) (lf 123709085524113) (lf 123709085524113)) (node (lf 1108019665060905138) (lf 6125057705276382412822) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1204363) (lf 135805928259798) (lf 118758262374436) (lf 1204363)) (node (lf 1302559) (lf 900827138327379996) (lf 1302559) (lf 1302559)) (node (lf 101717107974313) (lf 6715389547731715719196) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106587207) (lf 1071946881670430756) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 79791760605869319544422404) (lf 3326223) (lf 17181802604) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 810743601377476654) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187619047702584) (lf 100066161770526) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810587) (lf 7231871349203642138632) (lf 1810587) (lf 1810587))) (node (node (lf 25840603750411) (lf 3473729) (lf 8707800052675719594040) (lf 25840603750411)) (node (lf 11745452199) (lf 783705503086870544) (lf 11745452199) (lf 11745452199)) (node (lf 57730333745161) (lf 7896107278036934131756) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876131) (lf 7969732107153134878732) (lf 1876131) (lf 1876131))) (node (node (lf 98966516703378) (lf 3342703) (lf 98966516703378) (lf 98966516703378)) (node (lf 134702591025301) (lf 10603446296) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707854109071898132676) (lf 117660629778496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108541313192) (lf 127553281785876) (lf 128108541313192) (lf 128108541313192)))) (node (node (node (lf 4630814725) (lf 1693418338862694456) (lf 135251071254566) (lf 4630814725)) (node (lf 417827) (lf 810734798842003486) (lf 417827) (lf 417827)) (node (lf 1564861) (lf 7896017197248293535772) (lf 1564861) (lf 1564861)) (node (lf 135804250415255) (lf 140750642962500) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 2885787659) (lf 3391773) (lf 8560118002699601379364) (lf 2885787659)) (node (lf 128104447402121) (lf 1008905283517022260) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630403) (lf 94569274638376) (lf 1630403) (lf 1630403)) (node (lf 1843421) (lf 9002893888271801679880) (lf 1843421) (lf 1843421))) (node (node (lf 11745222795) (lf 3408201) (lf 9002902928456405270596) (lf 11745222795)) (node (lf 11745468561) (lf 7379409277394614468624) (lf 11745468561) (lf 11745468561)) (node (lf 128107668906181) (lf 8264961095818015064110) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 8560172032700990390284) (lf 7315693637) (lf 7315693637))) (node (node (lf 100615985488019) (lf 3506559) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633258007) (lf 819750793317302296) (lf 65424633258007) (lf 65424633258007)) (node (lf 13624729743) (lf 1098963530357309448) (lf 13624729743) (lf 13624729743)) (node (lf 1639370194860933164) (lf 9002839851673342902292) (lf 1639370194860933164) (lf 1639370194860933164)))) (node (node (node (lf 4764803079) (lf 210014640652382) (lf 129755526299716) (lf 4764803079)) (node (lf 125906229469349) (lf 10940039198) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094074909) (lf 112160655638556) (lf 4094074909) (lf 4094074909)) (node (lf 5973401625) (lf 7969624018563054534664) (lf 5973401625) (lf 5973401625))) (node (node (lf 24740957888517) (lf 3162407) (lf 9076689887159191650340) (lf 24740957888517)) (node (lf 11745452171) (lf 963875879145463872) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 8265006128515753967656) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 1153040260990173192) (lf 14967038111) (lf 14967038111))) (node (node (lf 9731956877) (lf 3424599) (lf 8560226107782356140102) (lf 9731956877)) (node (lf 3557187603) (lf 7379508356586416799760) (lf 3557187603) (lf 3557187603)) (node (lf 12175328511995280900106) (lf 100067638165556) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449944167) (lf 1153003977508569102) (lf 7449944167) (lf 7449944167))) (node (node (lf 31337759301641) (lf 85766403489816) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968418983) (lf 1008906378532012056) (lf 135801968418983) (lf 135801968418983)) (node (lf 12396644407632368042000) (lf 936833944576983060) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040911023) (lf 90170020102166) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 130855843250256) (lf 13356032135)) (node (lf 100616656707719) (lf 783720904101576748) (lf 100616656707719) (lf 100616656707719)) (node (lf 532543) (lf 7527046288075924013086) (lf 532543) (lf 532543)) (node (lf 123159866687688) (lf 101164197019656) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 112711552868493) (lf 3277107) (lf 7674737338654227218470) (lf 112711552868493)) (node (lf 11611234445) (lf 13690830883) (lf 11611234445) (lf 11611234445)) (node (lf 40136939708425) (lf 8264925065921484406828) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445746397716005191888) (lf 91268860657676) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 12013723795) (lf 3195235) (lf 8707908152260916215888) (lf 12013723795)) (node (lf 64325255864357) (lf 783712100156669976) (lf 64325255864357) (lf 64325255864357)) (node (lf 100344827939109294114947084) (lf 7527172402059630149686) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 8560027918612425900046) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302683) (lf 123151745310744) (lf 1302683) (lf 1302683)) (node (lf 35737953558569) (lf 6346391615862070296604) (lf 35737953558569) (lf 35737953558569)) (node (lf 942163) (lf 14496784472) (lf 942163) (lf 942163)) (node (lf 7852679221) (lf 8560027923010472411158) (lf 7852679221) (lf 7852679221)))))) (node (node (node (node (node (lf 155659) (lf 134706416615604) (lf 1153022669743390742) (lf 155659)) (node (lf 10478164980977407000588) (lf 1597464) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 3825655833) (lf 7526983236581629083676) (lf 3825655833) (lf 3825655833)) (node (lf 1089988771729391762) (lf 16375832692) (lf 1089988771729391762) (lf 1089988771729391762))) (node (node (lf 40133315338247) (lf 3211529) (lf 129756868477016) (lf 40133315338247)) (node (lf 6715398561535624495238) (lf 900827139401121836) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 516143) (lf 7527055295275178770462) (lf 516143) (lf 516143)) (node (lf 15034163400) (lf 127552476479496) (lf 15034163400) (lf 15034163400))) (node (node (lf 6346382602072256233604) (lf 3424567) (lf 1153049059096592422) (lf 6346382602072256233604)) (node (lf 12684992653) (lf 14362001443) (lf 12684992653) (lf 12684992653)) (node (lf 48933166964745) (lf 8264952087519248678956) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153045214430691536) (lf 118756651761676) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 29139004465171) (lf 3309929) (lf 9003056061838852423768) (lf 29139004465171)) (node (lf 101716973740197) (lf 963856087935844376) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724082829) (lf 112162400469046) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 82473304375316) (lf 1908841) (lf 1908841)))) (node (node (node (lf 7158066364012550996100) (lf 7986913385) (lf 135250937036836) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 1008895937198424092) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717040857256) (lf 94568469331996) (lf 101717040857256) (lf 101717040857256)) (node (lf 103367511432038939215151174) (lf 1044926383417786406) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 92918464454789) (lf 3522833) (lf 17181868148) (lf 92918464454789)) (node (lf 10920724715757726105608) (lf 963877534318641198) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 17248559295) (lf 7527172388865490616350) (lf 17248559295) (lf 17248559295)) (node (lf 1728667) (lf 1153012773199069192) (lf 1728667) (lf 1728667))) (node (node (lf 9961448981879698046982) (lf 3195205) (lf 1153040264211398712) (lf 9961448981879698046982)) (node (lf 16040452263) (lf 963849490866044944) (lf 16040452263) (lf 16040452263)) (node (lf 128106595147973) (lf 8265105209906579554348) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990891) (lf 9076536751577721241612) (lf 1990891) (lf 1990891))) (node (node (lf 17044108140563) (lf 3408249) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759972) (lf 900812289282998296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8707854109071898083468) (lf 123158724870216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 6125057704176870785044) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 10000375941) (lf 17248985309) (lf 118759604551736) (lf 10000375941)) (node (lf 1351717) (lf 900806791724818462) (lf 1351717) (lf 1351717)) (node (lf 1564843) (lf 7896026204447548293148) (lf 1564843) (lf 1564843)) (node (lf 135804116066455) (lf 1071975468972752984) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 11476787339) (lf 3359007) (lf 1153022670682914852) (lf 11476787339)) (node (lf 128105521160357) (lf 963870381587324982) (lf 128105521160357) (lf 128105521160357)) (node (lf 55530505183301) (lf 7379508369780556333096) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826911) (lf 8560181037701221892104) (lf 1826911) (lf 1826911))) (node (node (lf 6420178585566483398790) (lf 3178833) (lf 9076734940747651481668) (lf 6420178585566483398790)) (node (lf 11611218065) (lf 7379454313390888255504) (lf 11611218065) (lf 11611218065)) (node (lf 128107132035209) (lf 105564793733166) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 9002947933666353479692) (lf 15906709733) (lf 15906709733))) (node (node (lf 118209782210711) (lf 107212047581200) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407757334) (lf 1008901980485435416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999913480043151502) (lf 882790748511567884) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15906726093) (lf 8560172037099036901396) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 4764917767) (lf 17248821441) (lf 114362497499206) (lf 4764917767)) (node (lf 8412490009117514285188) (lf 810740302842593320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581245) (lf 6715371534432717832222) (lf 1581245) (lf 1581245)) (node (lf 6510288969) (lf 1152999579059339272) (lf 6510288969) (lf 6510288969))) (node (node (lf 86321394720907) (lf 3326247) (lf 1153040262869221412) (lf 86321394720907)) (node (lf 24741897609229) (lf 12885450816) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736550504384708614) (lf 109962437656616) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1585320401457348696) (lf 1153056753664835592) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 14026940557) (lf 3473755) (lf 8560262136579375169606) (lf 14026940557)) (node (lf 12148170899) (lf 100065222246416) (lf 12148170899) (lf 12148170899)) (node (lf 1663115) (lf 109963242962996) (lf 1663115) (lf 1663115)) (node (lf 7449927751) (lf 114358739402766) (lf 7449927751) (lf 7449927751))) (node (node (lf 48932092846101) (lf 100066497314840) (lf 48932092846101) (lf 48932092846101)) (node (lf 7010591510958326464662) (lf 12885426200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027432081) (lf 10403102742) (lf 14027432081) (lf 14027432081)) (node (lf 7986896947) (lf 114359276273686) (lf 7986896947) (lf 7986896947))))) (node (node (node (node (lf 1204357) (lf 974935) (lf 1153040261929697302) (lf 1204357)) (node (lf 103914386137229) (lf 756694358065217564) (lf 103914386137229) (lf 103914386137229)) (node (lf 3825639465) (lf 6641584557038233780252) (lf 3825639465) (lf 3825639465)) (node (lf 7852302357) (lf 2097307) (lf 7852302357) (lf 7852302357))) (node (node (lf 22541666230281) (lf 3457291) (lf 17181638744) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 963864884029186092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575583) (lf 7084360459103108497438) (lf 12953575583) (lf 12953575583)) (node (lf 778323) (lf 135249057988616) (lf 778323) (lf 778323))) (node (node (lf 7527046286980775231620) (lf 3473723) (lf 9002893914660080746552) (lf 7527046286980775231620)) (node (lf 1433647) (lf 15033720928) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 7896026213243641315372) (lf 44535120437257) (lf 44535120437257)) (node (lf 876647) (lf 134149814779916) (lf 876647) (lf 876647))) (node (node (lf 3556974613) (lf 3244397) (lf 1153055660595642472) (lf 3556974613)) (node (lf 134702322573477) (lf 783713199668314136) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510062301381) (lf 7896107289032050409536) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282128667113555558440) (lf 90169885884436) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 2483101701) (lf 7986815033) (lf 108862791794726) (lf 2483101701)) (node (lf 999903581552459926) (lf 13087506460) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499763) (lf 7527055294175667142684) (lf 499763) (lf 499763)) (node (lf 135804250415315) (lf 972878684984377400) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 900799099506311300) (lf 3277079) (lf 7305658340891777351716) (lf 900799099506311300)) (node (lf 92919941079177) (lf 13087653934) (lf 92919941079177) (lf 92919941079177)) (node (lf 17248559289) (lf 7896125284738862252062) (lf 17248559289) (lf 17248559289)) (node (lf 794717) (lf 8560117987306438590472) (lf 794717) (lf 794717))) (node (node (lf 87420906365063) (lf 3162439) (lf 1153051259327840312) (lf 87420906365063)) (node (lf 96218744414351) (lf 6715317483540607893520) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614601) (lf 7379508373079091216430) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990819) (lf 8560117989505461846028) (lf 1990819) (lf 1990819))) (node (node (lf 30238650343447) (lf 3187075) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 810742494416699416) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14966988999) (lf 123159664394326) (lf 14966988999) (lf 14966988999)) (node (lf 16040943787) (lf 8560027921910960783380) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 13221666949) (lf 17248788669) (lf 134152767569976) (lf 13221666949)) (node (lf 88253503491431971867082756) (lf 918821190502998046) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1400987) (lf 7896071240443822080028) (lf 1400987) (lf 1400987)) (node (lf 9076770979996205891734) (lf 140753058881640) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 15944059559947) (lf 3490079) (lf 8707745998485074772004) (lf 15944059559947)) (node (lf 15637749897) (lf 12214255651) (lf 15637749897) (lf 15637749897)) (node (lf 112713432342661) (lf 7379517376979811090472) (lf 112713432342661) (lf 112713432342661)) (node (lf 778327) (lf 7969930263337716285448) (lf 778327) (lf 778327))) (node (node (lf 44531361898505) (lf 3391829) (lf 1153040265016705092) (lf 44531361898505)) (node (lf 105564794618024) (lf 6641602564839673528336) (lf 105564794618024) (lf 105564794618024)) (node (lf 8560226109437932765320) (lf 8265060175009817395246) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 9076770938758344933388) (lf 16443613413) (lf 16443613413))) (node (node (lf 963870386419851410) (lf 878307490117713936) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015777091751) (lf 900818886352863256) (lf 105015777091751) (lf 105015777091751)) (node (lf 1071978770662473870) (lf 738675560569667598) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906480301) (lf 8560226080294565445652) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 11208302727) (lf 3195139) (lf 130855172161606) (lf 11208302727)) (node (lf 30239724216359) (lf 900812289283219496) (lf 30239724216359) (lf 30239724216359)) (node (lf 12684992669) (lf 7895963155152276619294) (lf 12684992669) (lf 12684992669)) (node (lf 5973286937) (lf 82472499068936) (lf 5973286937) (lf 5973286937))) (node (node (lf 112710479093899) (lf 3391789) (lf 1153049058962374692) (lf 112710479093899)) (node (lf 59926403915789) (lf 963880277192015939) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503909063) (lf 117659019165736) (lf 15503909063) (lf 15503909063)) (node (lf 123710025179345) (lf 6124985642184786214924) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1543675923) (lf 3408225) (lf 1153055658313941062) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 8265042144118633463824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 59928820162629) (lf 117659824472116) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 135249460641806) (lf 6912794663) (lf 6912794663))) (node (node (lf 10330573028832560971784) (lf 109955995164696) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651826838) (lf 13422362648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085556937) (lf 11007123492) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 130851950936086) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1204359) (lf 7986667575) (lf 107763145932836) (lf 1204359)) (node (lf 990895282651873428) (lf 864780749122306076) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543129) (lf 8264898035527627112476) (lf 4362543129) (lf 4362543129)) (node (lf 12544308436063285182484) (lf 891802896575283236) (lf 12544308436063285182484) (lf 12544308436063285182484))) (node (node (lf 79790579942186610048679940) (lf 3162383) (lf 17181769832) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 11544059948) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581121) (lf 7527091324072197799966) (lf 1581121) (lf 1581121)) (node (lf 1827037) (lf 8560027915313891016712) (lf 1827037) (lf 1827037))) (node (node (lf 25839664226315) (lf 3375425) (lf 8560181064089500958776) (lf 25839664226315)) (node (lf 61026049777679) (lf 711647907975200784) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333810761) (lf 8265006130714777223212) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925349) (lf 6789140486433576091660) (lf 1925349) (lf 1925349))) (node (node (lf 99516339626117) (lf 3244399) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859493557) (lf 918821190502694936) (lf 134702859493557) (lf 134702859493557)) (node (lf 130306960629957) (lf 8265060184905422045248) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108541542568) (lf 108861583835156) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 4630618117) (lf 7852466233) (lf 129753513033766) (lf 4630618117)) (node (lf 303139) (lf 783715955963707422) (lf 303139) (lf 303139)) (node (lf 516123) (lf 7084360458003596869660) (lf 516123) (lf 516123)) (node (lf 122610110881943) (lf 972885282054144068) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 900812294115631236) (lf 3490073) (lf 7231952429390097743908) (lf 900812294115631236)) (node (lf 15637749927) (lf 900818886352986164) (lf 15637749927) (lf 15637749927)) (node (lf 614467) (lf 123155906297886) (lf 614467) (lf 614467)) (node (lf 761885) (lf 7674728314962298044424) (lf 761885) (lf 761885))) (node (node (lf 11745239183) (lf 3293511) (lf 7674737355146901635140) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 85771570872336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311039013061) (lf 98967723868206) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852597349) (lf 7305793435686459179020) (lf 7852597349) (lf 7852597349))) (node (node (lf 84022336846697872777953286) (lf 3383707) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 963864884028997656) (lf 31339772698647) (lf 31339772698647)) (node (lf 14966988943) (lf 828747552714588168) (lf 14966988943) (lf 14966988943)) (node (lf 59930564993069) (lf 7674674278363839266836) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 1006706695) (lf 140753864720572) (lf 114362363281476) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 1008893184392585246) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575917) (lf 109961632350236) (lf 4362575917) (lf 4362575917)) (node (lf 6510288983) (lf 76974940848136) (lf 6510288983) (lf 6510288983))) (node (node (lf 24740957921293) (lf 3227941) (lf 7969885242734605287460) (lf 24740957921293)) (node (lf 11745468587) (lf 900825489529700416) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 100066832859176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843423) (lf 1153035862943596552) (lf 1843423) (lf 1843423))) (node (node (lf 1225023080250851336) (lf 3539285) (lf 1153055658179723332) (lf 1225023080250851336)) (node (lf 105564660367504) (lf 7527055287578597376016) (lf 105564660367504) (lf 105564660367504)) (node (lf 1663051) (lf 123156980039726) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 82472901722126) (lf 16443547813) (lf 16443547813))) (node (node (lf 13745439023113) (lf 9664225296) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 12080021528) (lf 135802102669479) (lf 135802102669479)) (node (lf 53331750395921) (lf 738675560972320788) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449927727) (lf 1153040261795479572) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 118761215164496) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 1008913530189774888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592311) (lf 6641602572536254922782) (lf 4362592311) (lf 4362592311)) (node (lf 6510288921) (lf 1153003977105915912) (lf 6510288921) (lf 6510288921))) (node (node (lf 112709673787525) (lf 3359023) (lf 7674728331454972461094) (lf 112709673787525)) (node (lf 11068532865973856059404) (lf 13423370312) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120453701) (lf 7084333445201925619756) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345474265) (lf 6051207673089068548108) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 10134659219) (lf 3514795) (lf 9002983999846767853648) (lf 10134659219)) (node (lf 64324987412517) (lf 123154966773776) (lf 64324987412517) (lf 64324987412517)) (node (lf 100344827939109294114947140) (lf 7896071254737473241142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 7231862345302922264590) (lf 15638257831) (lf 15638257831))) (node (node (lf 221203) (lf 112163272884248) (lf 221203) (lf 221203)) (node (lf 31339772813353) (lf 1008923970718318616) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008921229187940496) (lf 13154607172) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 6789140491931134230550) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1335435) (lf 135805928259766) (lf 127554355527716) (lf 1335435)) (node (lf 10551816850382935736334) (lf 918823944650850332) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288719529) (lf 7379472334386467536924) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426915254343) (lf 140748495478820) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 79791760605869320014209030) (lf 3375377) (lf 134156391448686) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 864786796906020910) (lf 31338833158153) (lf 31338833158153)) (node (lf 175926223028284) (lf 7527136360068471586846) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827027) (lf 7305658325498614562824) (lf 1827027) (lf 1827027))) (node (node (lf 25840603750407) (lf 3506497) (lf 9002947957855609290808) (lf 25840603750407)) (node (lf 11745452175) (lf 810727101253746704) (lf 11745452175) (lf 11745452175)) (node (lf 99135164195684672269221896) (lf 109962706092076) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925351) (lf 8560027917512914272268) (lf 1925351) (lf 1925351))) (node (node (lf 98966046916740) (lf 3482023) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702859460773) (lf 783718697226534936) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117504253868195217548) (lf 123158187999296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108407095464) (lf 129752305074196) (lf 128108407095464) (lf 128108407095464)))) (node (node (node (lf 9463472261) (lf 13872483031964266987576) (lf 17181229094) (lf 9463472261)) (node (lf 1351843) (lf 819741998096760862) (lf 1351843) (lf 1351843)) (node (lf 1548467) (lf 8264952078723155656732) (lf 1548467) (lf 1548467)) (node (lf 135804116164807) (lf 1044943975603830854) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 80396297311661228071944203) (lf 3440925) (lf 8707691955289546227748) (lf 80396297311661228071944203)) (node (lf 12416524453) (lf 12080930868) (lf 12416524453) (lf 12416524453)) (node (lf 1663171) (lf 8264925063722461151272) (lf 1663171) (lf 1663171)) (node (lf 15101304989) (lf 9076680864566774104072) (lf 15101304989) (lf 15101304989))) (node (node (lf 96217938911367) (lf 3293515) (lf 1153030369411907652) (lf 96217938911367)) (node (lf 12953444521) (lf 7526983229984559317008) (lf 12953444521) (lf 12953444521)) (node (lf 119310502109321) (lf 100067235512366) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693605) (lf 7674737324360576057356) (lf 7315693605) (lf 7315693605))) (node (node (lf 118208171532435) (lf 3539327) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 864786790262095896) (lf 65424633159703) (lf 65424633159703)) (node (lf 16040681615) (lf 1107970729612066824) (lf 16040681615) (lf 16040681615)) (node (lf 13429720636300764741676) (lf 9076626827968315326484) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1543626759) (lf 210014640652350) (lf 130855037943876) (lf 1543626759)) (node (lf 99517413499013) (lf 10603749406) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094009373) (lf 8265105201110486532124) (lf 4094009373) (lf 4094009373)) (node (lf 6510288983) (lf 8559919828922833928200) (lf 6510288983) (lf 6510288983))) (node (node (lf 42333143932933) (lf 3211559) (lf 1153030367264423972) (lf 42333143932933)) (node (lf 15772016811) (lf 1008911880586788928) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504451858498) (lf 105564391079976) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1826975) (lf 8707908112678497615880) (lf 1826975) (lf 1826975))) (node (node (lf 9731956873) (lf 3490135) (lf 8707800060372300988486) (lf 9731956873)) (node (lf 7717953587) (lf 7527082309176361648144) (lf 7717953587) (lf 7717953587)) (node (lf 1679563) (lf 8265006135112823734324) (lf 1679563) (lf 1679563)) (node (lf 7986815079) (lf 90169483231246) (lf 7986815079) (lf 7986815079))) (node (node (lf 48929945346057) (lf 107212852920344) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968418967) (lf 12214255640) (lf 135801968418967) (lf 135801968418967)) (node (lf 1513254010118275088) (lf 972862741596012564) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 131407344877742) (lf 91269531746326) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 134154378182736) (lf 7305658333200028598407)) (node (lf 127005875314855) (lf 810742501865848876) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228309039) (lf 7895981169550786134046) (lf 4228309039) (lf 4228309039)) (node (lf 123159866687688) (lf 107761266884616) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 95118293049477) (lf 3391797) (lf 1153030367398641702) (lf 95118293049477)) (node (lf 15906218155) (lf 13691543628) (lf 15906218155) (lf 15906218155)) (node (lf 48933703852103) (lf 95669054717996) (lf 48933703852103) (lf 48933703852103)) (node (lf 1013431976714764496) (lf 101164465455116) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 14161207443) (lf 3309923) (lf 9003056057440805912656) (lf 14161207443)) (node (lf 64324987297813) (lf 819740897712504856) (lf 64324987297813) (lf 64324987297813)) (node (lf 100344827939107644646129676) (lf 7896107283534492270646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781959) (lf 9002749776382260445198) (lf 16577781959) (lf 16577781959))) (node (node (lf 1269907) (lf 123158389325848) (lf 1269907) (lf 1269907)) (node (lf 35737953558553) (lf 6420178592157042720796) (lf 35737953558553) (lf 35737953558553)) (node (lf 679955) (lf 15570526312) (lf 679955) (lf 679955)) (node (lf 7852564533) (lf 8781388851895389683734) (lf 7852564533) (lf 7852564533)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 2023543) (lf 1153030366324899862) (lf 77978150488493595035746308)) (node (lf 10478164998020038606868) (lf 734173611149213724) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35737953542169) (lf 8264852999531353325596) (lf 35737953542169) (lf 35737953542169)) (node (lf 5570600981) (lf 16509747227) (lf 5570600981) (lf 5570600981))) (node (node (lf 40133852209159) (lf 3227913) (lf 130856380121176) (lf 40133852209159)) (node (lf 8486322024707362447522) (lf 918828892922937388) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 516127) (lf 7895990176750040891422) (lf 516127) (lf 516127)) (node (lf 778333) (lf 129751499767816) (lf 778333) (lf 778333))) (node (node (lf 7526974222789667537028) (lf 3359035) (lf 7305793459875714990136) (lf 7526974222789667537028)) (node (lf 15906218125) (lf 14362632278) (lf 15906218125) (lf 15906218125)) (node (lf 57729259986953) (lf 98967589650476) (lf 57729259986953) (lf 57729259986953)) (node (lf 843877) (lf 127552744914956) (lf 843877) (lf 843877))) (node (node (lf 1946329107) (lf 3342697) (lf 1153049062452035672) (lf 1946329107)) (node (lf 101716973740181) (lf 1008892084880637976) (lf 101716973740181) (lf 101716973740181)) (node (lf 130305886871749) (lf 8265105215404137693238) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274537) (lf 7674521155976508391444) (lf 7047274537) (lf 7047274537)))) (node (node (node (lf 1089541) (lf 7986913369) (lf 17181212708) (lf 1089541)) (node (lf 105014031999119) (lf 1008892084880957468) (lf 105014031999119) (lf 105014031999119)) (node (lf 105565532897448) (lf 6641611578635998052380) (lf 105565532897448) (lf 105565532897448)) (node (lf 103366625961301253300994070) (lf 1071947981182058534) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 110512261111941) (lf 3490067) (lf 17181884534) (lf 110512261111941)) (node (lf 10920940896786378440712) (lf 1008901984982138926) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12953559225) (lf 7896107270340352737310) (lf 12953559225) (lf 12953559225)) (node (lf 1663131) (lf 7231952413996934955016) (lf 1663131) (lf 1663131))) (node (node (lf 87420906365067) (lf 3227973) (lf 8707908139066776682552) (lf 87420906365067)) (node (lf 12819226767) (lf 9663873040) (lf 12819226767) (lf 12819226767)) (node (lf 110514274869385) (lf 117659287601196) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925315) (lf 1153011673955860492) (lf 1925315) (lf 1925315))) (node (node (lf 30238247673875) (lf 3424633) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424759956) (lf 1008898681950502936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027415751) (lf 8265105227498765598796) (lf 14027415751) (lf 14027415751)) (node (lf 15906726091) (lf 6789140490831622602772) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 11074117765) (lf 17248985277) (lf 127555697705016) (lf 11074117765)) (node (lf 29140078370853) (lf 900806791725080606) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564827) (lf 8264961085922410414108) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061571270) (lf 1098997066737025112) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 13624270987) (lf 3408159) (lf 7305793448880598712356) (lf 13624270987)) (node (lf 128104447385737) (lf 963877534855512118) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336097181701) (lf 8264952085320225423400) (lf 42336097181701) (lf 42336097181701)) (node (lf 6510338135) (lf 8707754990291166740488) (lf 6510338135) (lf 6510338135))) (node (node (lf 1187857) (lf 3211601) (lf 1153035866970128452) (lf 1187857)) (node (lf 12953428113) (lf 8264898028930557345808) (lf 12953428113) (lf 12953428113)) (node (lf 128107668906121) (lf 8265042160611307880494) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 1153035863212032012) (lf 16443580645) (lf 16443580645))) (node (node (lf 118209782145159) (lf 878288798419763216) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957927) (lf 11677319192) (lf 101717107957927) (lf 101717107957927)) (node (lf 1071971074081079438) (lf 936833944040112140) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 15906726061) (lf 8560181044298291658772) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 4765048839) (lf 17248813248) (lf 118760544075846) (lf 4765048839)) (node (lf 8412526037914533249156) (lf 819747502097350696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058221) (lf 7084306415907579953182) (lf 12685058221) (lf 12685058221)) (node (lf 794713) (lf 81372987424776) (lf 794713) (lf 794713))) (node (node (lf 95117487743115) (lf 3424553) (lf 8781695104366632828964) (lf 95117487743115)) (node (lf 59926403964965) (lf 13087801408) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430052551) (lf 8265060171711282511912) (lf 14430052551) (lf 14430052551)) (node (lf 1585320401457348688) (lf 78074720927756) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 14026940553) (lf 3539291) (lf 9002983994349209714758) (lf 14026940553)) (node (lf 16308936883) (lf 7527136352371890192400) (lf 16308936883) (lf 16308936883)) (node (lf 15772246155) (lf 8265060178308352278580) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 118756785979406) (lf 7449927719) (lf 7449927719))) (node (node (lf 48932092846089) (lf 107214597963800) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653869361651925158) (lf 918844280247222296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101206729) (lf 738675561106538518) (lf 15101206729) (lf 15101206729)) (node (lf 13651122103080490516530) (lf 118757322850326) (lf 13651122103080490516530) (lf 13651122103080490516530))))) (node (node (node (node (lf 1335429) (lf 974903) (lf 1153049058022850582) (lf 1335429)) (node (lf 121506572181645) (lf 774708756574732316) (lf 121506572181645) (lf 121506572181645)) (node (lf 3825639449) (lf 7084306414808068325404) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262711205956) (lf 747687708499165220) (lf 12544308438262711205956) (lf 12544308438262711205956))) (node (node (lf 40133852274697) (lf 3195149) (lf 130857453863016) (lf 40133852274697)) (node (lf 1384489) (lf 1008900885470511148) (lf 1384489) (lf 1384489)) (node (lf 12819292335) (lf 8264952079822667284510) (lf 12819292335) (lf 12819292335)) (node (lf 778267) (lf 17180983304) (lf 778267) (lf 778267))) (node (node (lf 7527046286980976582788) (lf 3506491) (lf 9076680890955053170744) (lf 7527046286980976582788)) (node (lf 25841409253391) (lf 15033172035) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745221) (lf 8264961094718503436332) (lf 57730333745221) (lf 57730333745221)) (node (lf 843843) (lf 135249326424076) (lf 843843) (lf 843843))) (node (node (lf 29139004465157) (lf 3309933) (lf 1153056760107286632) (lf 29139004465157)) (node (lf 134702322573461) (lf 810734797835190296) (lf 134702322573461) (lf 134702322573461)) (node (lf 130306155323589) (lf 8265042170506912530496) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608430249) (lf 91269397528596) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 4630585349) (lf 7986683961) (lf 114360350015526) (lf 4630585349)) (node (lf 999903581552459918) (lf 756694358199435294) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499755) (lf 7895990175650529263644) (lf 499755) (lf 499755)) (node (lf 119311441748119) (lf 1044936279022436408) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 7379454313395251101828) (lf 3375385) (lf 7969741127546529169444) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 819754099167117364) (lf 128104447402149) (lf 128104447402149)) (node (lf 1153027620231151800) (lf 112160789856286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510321741) (lf 8707691939896383438856) (lf 6510321741) (lf 6510321741))) (node (node (lf 9731956871) (lf 3211591) (lf 1153052358839484472) (lf 9731956871)) (node (lf 131403384971431) (lf 7084252365015470014480) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906183) (lf 7527082325669036064814) (lf 128107668906183) (lf 128107668906183)) (node (lf 8929278100447367282850) (lf 8707691942095406694412) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 864785690750451736) (lf 1499191) (lf 1499191)) (node (lf 16040730823) (lf 10402988040) (lf 16040730823) (lf 16040730823)) (node (lf 15772246187) (lf 7231871355800711905300) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 13221798021) (lf 16443613373) (lf 135252279214136) (lf 13221798021)) (node (lf 88255274414894044227608610) (lf 918841536971112478) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 855787295240175770) (lf 8265006121918684200988) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9076798002144061472918) (lf 1099009161364930670) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 42333143932939) (lf 3522847) (lf 8781532974780047196196) (lf 42333143932939)) (node (lf 128105521160329) (lf 12215148598) (lf 128105521160329) (lf 128105521160329)) (node (lf 125907840311429) (lf 7527091329569755938856) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376054815) (lf 8560226073697495678984) (lf 6376054815) (lf 6376054815))) (node (node (lf 44531361882121) (lf 3424597) (lf 9003056050843736145988) (lf 44531361882121)) (node (lf 95669055717520) (lf 7379472327789397770256) (lf 95669055717520) (lf 95669055717520)) (node (lf 8560262138234951729288) (lf 112161863598126) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 1153040261258608652) (lf 15906676933) (lf 15906676933))) (node (node (lf 963870385950048390) (lf 900827137522073616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091735) (lf 918833285130780696) (lf 105015777091735) (lf 105015777091735)) (node (lf 1712209) (lf 828747553117241358) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 9002947938064399990804) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 134153707094086) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 900827139132686376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548461) (lf 8264898036627138740254) (lf 1548461) (lf 1548461)) (node (lf 729113) (lf 6124994647185017716744) (lf 729113) (lf 729113))) (node (node (lf 112711552835723) (lf 3440941) (lf 7674674288259443916838) (lf 112711552835723)) (node (lf 11068316684945203691532) (lf 963880284506996808) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430036103) (lf 123156577386536) (lf 14430036103) (lf 14430036103)) (node (lf 141302345490649) (lf 6789068428839538032652) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 3422724115) (lf 3440993) (lf 1153056757825585222) (lf 3422724115)) (node (lf 1482805) (lf 109960827043856) (lf 1482805) (lf 1482805)) (node (lf 44535388872717) (lf 123157382692916) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 17181032462) (lf 16040927463) (lf 16040927463))) (node (node (lf 1269787) (lf 109964249595928) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 963882476215304216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912724066449) (lf 11141341222) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880243) (lf 135249997512726) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1335431) (lf 135805995245751) (lf 108862657576996) (lf 1335431)) (node (lf 990895282651873420) (lf 900809546141335580) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 3825541145) (lf 92369446043676) (lf 3825541145) (lf 3825541145)) (node (lf 12544308438262711091220) (lf 972867689868099620) (lf 12544308438262711091220) (lf 12544308438262711091220))) (node (node (lf 79791760533807327459983364) (lf 3211535) (lf 130857722298476) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 11543273516) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187619047702584) (lf 7896026205547059920926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810643) (lf 1153011673687425032) (lf 1810643) (lf 1810643))) (node (node (lf 17043571204103) (lf 3408193) (lf 1153030368606601272) (lf 17043571204103)) (node (lf 11142112669538808283150) (lf 756683904919994384) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933703852041) (lf 105564659515436) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990885) (lf 7231862344203410636812) (lf 1990885) (lf 1990885))) (node (node (lf 810733704834072708) (lf 3285391) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973625493) (lf 963857187447488536) (lf 101716973625493) (lf 101716973625493)) (node (lf 121509793800333) (lf 112163071557696) (lf 121509793800333) (lf 121509793800333)) (node (lf 1049465172316979368) (lf 114359142055956) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 2483200005) (lf 7047159865) (lf 130853024677926) (lf 2483200005)) (node (lf 319523) (lf 878297595452440606) (lf 319523) (lf 319523)) (node (lf 417835) (lf 7379508363183486566428) (lf 417835) (lf 417835)) (node (lf 135804250415303) (lf 1044942876092203076) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 1138699) (lf 3522841) (lf 7305739405685070168100) (lf 1138699)) (node (lf 101716168335497) (lf 900827139937992756) (lf 101716168335497) (lf 101716168335497)) (node (lf 680003) (lf 7084324435803647606824) (lf 680003) (lf 680003)) (node (lf 6241755165) (lf 7969876220142187741192) (lf 6241755165) (lf 6241755165))) (node (node (lf 96217938911371) (lf 3342663) (lf 7969885260326791331908) (lf 96217938911371)) (node (lf 11745468585) (lf 6641539514444890226704) (lf 11745468585) (lf 11745468585)) (node (lf 128107132035269) (lf 7084369475098456277038) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 7674728317161321299980) (lf 7047258181) (lf 7047258181))) (node (node (lf 84023517546404981246148614) (lf 3408255) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508519) (lf 1008900880973791256) (lf 65424767508519) (lf 65424767508519)) (node (lf 16040730767) (lf 972862740790706184) (lf 16040730767) (lf 16040730767)) (node (lf 59930162339885) (lf 7969822183543728963604) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 1543577607) (lf 140753327849660) (lf 118760409858116) (lf 1543577607)) (node (lf 99517413531813) (lf 1008913529518686238) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575901) (lf 7896125283639350624284) (lf 4362575901) (lf 4362575901)) (node (lf 5973401673) (lf 6789032397843495747592) (lf 5973401673) (lf 5973401673))) (node (node (lf 42333143965709) (lf 3309861) (lf 8560181053094384680996) (lf 42333143965709)) (node (lf 11611234443) (lf 900827140743299136) (lf 11611234443) (lf 11611234443)) (node (lf 1026930679425286276) (lf 7527136365566029725736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101321375) (lf 8560262102494514708488) (lf 15101321375) (lf 15101321375))) (node (node (lf 1225023080250834952) (lf 3359063) (lf 1153056757691367492) (lf 1225023080250834952)) (node (lf 1466419) (lf 8264925050528321617936) (lf 1466419) (lf 1466419)) (node (lf 7181279307) (lf 7084369478396991160372) (lf 7181279307) (lf 7181279307)) (node (lf 15369543845) (lf 6789077437138304417806) (lf 15369543845) (lf 15369543845))) (node (node (lf 31337759301653) (lf 13087408144) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669463) (lf 864791188308672536) (lf 135802102669463) (lf 135802102669463)) (node (lf 53331750363153) (lf 747682760227078164) (lf 53331750363153) (lf 53331750363153)) (node (lf 1648378493627318318) (lf 9003056024455457079316) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 11208417415) (lf 3326211) (lf 127557308317776) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 11275624488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 7084324430306089467934) (lf 4362592303) (lf 4362592303)) (node (lf 5973286937) (lf 90169080578056) (lf 5973286937) (lf 5973286937))) (node (node (lf 95118293082253) (lf 3457327) (lf 7969876236634862157862) (lf 95118293082253)) (node (lf 11068532865973856010252) (lf 963882476215304259) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933166964805) (lf 7527055302971760164908) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345474257) (lf 7674521151578461880332) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 12013707411) (lf 3539297) (lf 9076770976141740277840) (lf 12013707411)) (node (lf 33538930286629) (lf 711654505045000216) (lf 33538930286629) (lf 33538930286629)) (node (lf 100344237589254090412032012) (lf 8265006136212335362102) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577847527) (lf 7305649321597894688782) (lf 16577847527) (lf 16577847527))) (node (node (lf 221195) (lf 117653516083224) (lf 221195) (lf 221195)) (node (lf 31339772813337) (lf 14362001432) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728595) (lf 13288824902) (lf 1728595) (lf 1728595)) (node (lf 958579) (lf 7305649325995941199894) (lf 958579) (lf 958579))))) (node (node (node (node (lf 1597579) (lf 135805928128694) (lf 129753378816036) (lf 1597579)) (node (lf 10551960965571011592206) (lf 918820090991370268) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288703145) (lf 7527046286976412385308) (lf 106115288703145) (lf 106115288703145)) (node (lf 48934106488855) (lf 828753601303609382) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 79791760605869320014209028) (lf 3408145) (lf 135255903092846) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 878307492130979886) (lf 57728185999397) (lf 57728185999397)) (node (lf 175926223028280) (lf 7896071241543333707806) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827019) (lf 7674593206973476683784) (lf 1827019) (lf 1827019))) (node (node (lf 9961376916589078724614) (lf 3522881) (lf 9076734934150581715000) (lf 9961376916589078724614)) (node (lf 16040452267) (lf 819734300642705424) (lf 16040452267) (lf 16040452267)) (node (lf 99135754527523827993837576) (lf 7896125292435443646508) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990887) (lf 8707601870102859120652) (lf 1990887) (lf 1990887))) (node (node (lf 810733704834072708) (lf 3539315) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702859460757) (lf 810740295393411096) (lf 134702859460757) (lf 134702859460757)) (node (lf 8707800064226900869260) (lf 112163608428616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 130851816718356) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 10000343173) (lf 1693418338057388088) (lf 107764488110136) (lf 10000343173)) (node (lf 1368227) (lf 878301993499017246) (lf 1368227) (lf 1368227)) (node (lf 1548459) (lf 98966515908636) (lf 1548459) (lf 1548459)) (node (lf 118211661586583) (lf 1044949473161969744) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 9597722763) (lf 3473693) (lf 8781478931584518651940) (lf 9597722763)) (node (lf 11342749833) (lf 13087703092) (lf 11342749833) (lf 11342749833)) (node (lf 1728707) (lf 95668786282536) (lf 1728707) (lf 1728707)) (node (lf 1810637) (lf 1153029265873731592) (lf 1810637) (lf 1810637))) (node (node (lf 10671480967) (lf 3391821) (lf 7969930296323065118788) (lf 10671480967)) (node (lf 11745435793) (lf 86871082516496) (lf 11745435793) (lf 11745435793)) (node (lf 128106595131529) (lf 7527136368864564609070) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 7969885229540465754124) (lf 7852564549) (lf 7852564549))) (node (node (lf 118209782145171) (lf 98966985793588) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 900815587817930776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14966907023) (lf 140747891343368) (lf 14966907023) (lf 14966907023)) (node (lf 1639370194860736556) (lf 1153022669609173012) (lf 1639370194860736556) (lf 1639370194860736556)))) (node (node (node (lf 2617368583) (lf 210014640521278) (lf 134153572876356) (lf 2617368583)) (node (lf 125906229502117) (lf 13087522846) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 117658213859356) (lf 12953559221) (lf 12953559221)) (node (lf 53332287348761) (lf 5534662808028219293704) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 42334217805837) (lf 3227943) (lf 8560262117887677497380) (lf 42334217805837)) (node (lf 15771984011) (lf 1008911876090257472) (lf 15771984011) (lf 15771984011)) (node (lf 12027664485213765386246) (lf 7527172394363048755240) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1843297) (lf 1153049057083326472) (lf 1843297) (lf 1843297))) (node (node (lf 14026940559) (lf 3359067) (lf 9002947965552190685254) (lf 14026940559)) (node (lf 7717969971) (lf 98965710602256) (lf 7717969971) (lf 7717969971)) (node (lf 15772262603) (lf 105565196386356) (lf 15772262603) (lf 15772262603)) (node (lf 7047274567) (lf 91268994875406) (lf 7047274567) (lf 7047274567))) (node (node (lf 48932092846103) (lf 94568939094040) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015642742935) (lf 918839882200645656) (lf 105015642742935) (lf 105015642742935)) (node (lf 1513262256791027728) (lf 1044920335634071572) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1990771) (lf 101165136543766) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1122313) (lf 3514795) (lf 135253889826896) (lf 1122313)) (node (lf 100617059360903) (lf 864785697394393132) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309023) (lf 8264916051025648255006) (lf 4228309023) (lf 4228309023)) (node (lf 15034163414) (lf 108860778528776) (lf 15034163414) (lf 15034163414))) (node (node (lf 112710479093893) (lf 3424565) (lf 8560226090190170095654) (lf 112710479093893)) (node (lf 12684992677) (lf 13690830915) (lf 12684992677) (lf 12684992677)) (node (lf 57729796874311) (lf 7379508371979579588652) (lf 57729796874311) (lf 57729796874311)) (node (lf 1153045214564942040) (lf 107761535320076) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 1153049061915164752) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 864776894657298456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100344827939109294114897932) (lf 109963377180726) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781927) (lf 1153011674090078222) (lf 16577781927) (lf 16577781927))) (node (node (lf 1269899) (lf 286744) (lf 1269899) (lf 1269899)) (node (lf 4362543159) (lf 6641539521041959993372) (lf 4362543159) (lf 4362543159)) (node (lf 16309215443) (lf 15838961772) (lf 16309215443) (lf 16309215443)) (node (lf 958517) (lf 9076536757075279380502) (lf 958517) (lf 958517)))))))
set_option maxRecDepth 524288 in
private def p38918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea2974c1f30d92121c42f91a904414b9e36c84e70c8d4b9636986fca3ef01ec8fb52e38daa1c02970c5370e921e4a96fc03d0156004c08441d183a23e440f1904483a307840f38f98839b074400a81cca5bb4b7496f901d053a411a96fc2a10546404a96ece851cf60a7c73b4e8b9cce3a2c1be8e76a5b708f40238260a5b311e43659248a5af105c2098bcaa5ab15742e252d3a5a63e6482281d71fcd4b4e9698f9103be3e12969c1e503b23f7a968c01b01da4702967c6ff0a861c02478c99d11e14b362e585c3018e0512965c2d306314b2605f8104845f110421d86d7045d4b1e09c8024a58b0f441e5844e851b1244249828ca587123c1f252c182ea072a95fc713257b1c543ee52bb81b231624c3c913130d4ae6435898084a308d401982ed04a14ade0ba819ca56b02fc0a252b38db21aa2411c0bf0211207e40f871f1045473e0fd91cf0d514ac611f92af8efe0a32956c6b924a14aae34a86990b851c1625c86b909b108b636e822c8e071c1434a8702922310e44908910a5530f044dc890593522412953c4b90ea613628ffc49323fd085e0fc8216a54b1b5c37e52a3817e041a950c1ff03f2041a94fc387032d4a7612082d700494a6e6dd88271b6d49e602d9278a5330edc13a492d910621ae435892d09c14a5e00b872ea52b1db4270c4b309c1134625c84d0a5270ca43ee52918966019c271528f8daa219a946c363089d4a2e0268198a51308fc3bd872ea50f236c441528582fa18bc3025283856e1dec0368288a5030264469c8d324ff26bc442527d91b6260293dd265128949e625984e124ef026493ac92d135a220a4d9c9b3136a252a4a7c9a9129d49ce25c853d24e3010c26b526f809a135a936c76f0f2949ae20a84051af135c620284151ae149a600388d1135a21a2933c96d0dc9269e41d887b90f6269a264c4b10991137625984dca4cb26b449652638d361a9c2ce5261846a094292fc06b0159497603785c4a4b701ec2e2525989621cdc28584c8a4af224446a52558aba1672929c2fd089d494636a86fca49f1fac354524d86f21ce401b8252a4970b540628144821f05d40cc410b8216002c0875249a4821b92923c1f308fe06b41105245901a216a921c6e724831274345c97312ea24722bfc1fb045915e62bc868b0afd48fe31491f111910b0e35f88568343215442b87e90e9a1cba0cdc19b001a068205ac23d00821d541cc82c304cd02ce05a8009016548f602684d290df2214436c00710de21b22c2c0c30b0a042291dc6410d5148e6373923790c248d68d3896a916726a445952238e9213427b1c23f07a60ae4145408380ae016402d805500a6020c7b18fe3205a0c8c11f923120d2488c3bf9071105a410415883d30509488e9189069047e48d4146904107c620b483840858e720942041c14f00ae01540418fe50b623d52041c14f00b2015402980831eca40bc1918781246247f491a907707c6410c416907e8107020c040808500b2015402992230f02484c91a92370b6248c491c8f68a46f1e0491a9213064648dc91ccf67106e3d8291ac23f2469484e25d9212a46f0c8c7b4852b056a2e9291ac2b107a60a2a919c63709e148c611f8775056a0a22196c0c5065a0512917c7470f2948b61b5844ea4570d8c1f35229809a0672913c2e306a148960ba81cea44716c47af52218b1a1aa290ec4b92439487e25c823d009e009290ec4d90bc2135a2d6c5a70b5a486e31f86a8a4331d5c02784d4925325a44945217935e234a90ac7e91041484e31c852909e123660bb844e90f321e446c40c983fe0322908c3210636113a66fc57319bd483e06b80d91849480e35c855d0bc61672440c8cf0dce22044bb48c5a4062312906c77f0515482e11f828ca41305ec0e4520782ea0722902c5ed0df9467635e919ca40726d44b552018b6e170483251ff8dba07ec0a1822ea3df07e48f751fd847e1e041464891934222428f6c1f923d926364d0898ca3f71aec2358856a3f326bc49251f78f020a2a8fac98d1342249a4abc9b512ad47ce45d896c91db26c4476495d92ea25728f8c87b12b547960fc91e4a3df1b048f6c463042d47ae35f85a2a33f1b048cf51e991fe26a445e51e58d8647928f3c925135e260a8f2c471042d478e3b887928f3b1c4c40e479b8f361c4c3ce51e18eee20728efc3ef08920cd28eec0ff042d476e1208243089d476641488272089475e23787cd10b1475641388252105474e14a902490fb21f44508152a3a3245c45dc9b11175228e48e815310ff21fc45151cf82fa08b247ec9b111f9473625e84bf0d51472e32c85f90c2547262fc8628a38f0d8c8e2c2d508ce113a8e1c5f70d51470610b821308d206728dfc2cb06a546f63a984d6a377234446dc9ad11b546e68d0849e937b26f48dbc499123f220448f497990d625e438848f7933a23da47ac9b511e946d60ba8024a36707ec11751b184b20b428d7c1f308f2127411191ad922a46ae4da88c4a35326ec466c9751199469e4da89b2a34b1c444c089ad12f1468e24e91a1936626d448a519f83f2040c8cec46d042d466e23b919988ae07c424e80d5123a082444fc87f118112860f880d50412054c45d89b1113d08560fc8214893f1284215849ea32f07c43588457040d1bae0f986cb08f20882374c6eb0d0e1ba28cac7b1089a1aa28c9c5630b85) (ReplayFast.packedGroup 6 0x223a434c9ad10d11f9e4cf87e68e2325fc388490f92fa1c42349c9670d2524364b1869292172594349490992be1a4a47dc9610d25156e49e855a8873243c21c48a7921610e2446c90d087121ce484843886c323ec1b04173914e05ca05ec88d0179001e439800690e321c4003486990d2001a43ac875000d21de43b8006a6b701849ad52a58d7a4a92997c067265d0fb625d83eca6a714149a9428d847e0a32128c73d04a14a1625f9284a52b019c94a524d853e493291ec4b92479488e25c9222a42701e4909432d80e60cb28cec1f9233905fe0fe817e85c309041704289847e0a22143c23f050d08460fc8210842707e4109421983f20862134c23d04d1099e11e826684c708f41314265847a0992142c23f0509134e25c84d289b312e426c44f1897613c21b6c24306d9181625f860484c308f4130422b83f608aa118c1fb046108a60fd822889ab12e426a43e380ee0f8a9d3c77d274d3d8e03b8f62a6b309049ac536780e64d9a8fec07b23f9486625c9218a3af1afc8eb540380c2019c7b854018b2213529ffc449088a0f9a9fec0250e420a229fdc2b302ba02ba9fcc2c927ef05840554127824e00929fac38f089d4fce036823f05660c8c14453f18d3217229f7c7530c9d4fb6164815d01554fae0ae931ea6c3065c00d8104a50714c425d863707d9471e34a86990b8923063a793608663123c8e3432f918210e44ba890e85170adc036823f25061dec197833105154fa61b7819ca7cf01b415b933e91cb244c47253e5859212b4214537185324dc29f1c0b9023d0a2e14593e1878e113a9efc55d0b414f763bb881aa4fb49f43c653db808614f497e52398ebe4ae2906c6c924710f8e11f83e324194c2e985878ca7b322a44c053d78d4619429eac6d90c954f4e1868120a7a308fc1ea877f050d4f3e36e93cd8aba170a9e5c23f05160a241e39210a5a31b04968533f847e4cfa9e4c96d129b26c44a653c785624eba9e2d1d1092d4ec625993b0a787493c354817d0c0947de988881a908f08fc03d8781056247dc14483c7108e48429e0c237062a09ca13ac23704e94dc611b876126e14d663d49358a77f11ac22753bd85620f4c2135329846e4d6c18a9328925b1d7c49653bb82920262957c077047e0f8c95753b98ebe13829dbc7090f194ebe11f93aea76b00ac0f1809aa76704ec01253b18c3e138a4adc6250d26256c4d48962a75f0f4c8fb533f8efe4cfa4c3c88b130e1e329d6c98711154eae0b681d9036d4d76321935ca5eb01e497a53a98b7e1aa29d3c4bb00f2191427848e180c623829d2c2cd0f2d4e8e166879aa7430014090498b89120fa22e5c9af1315171e2e3869f0b954e7e10d81ca912b26b444a4995934226529cec03f01614e6e3eb88e51226266a996c7492659135e25c804909ad4e6605b8120920f26d44838438a6831dcc9a053978e3a1e521e5c237075e0f2c20c8277061a0d2a9cac7e910354e4e9bc935aa7234e2c04b537d8c3e4df29c7c745013d4e3638384e0a717222c489893709bf12cc26f537d89664df29c4c46b07454df614b876d26fa4e1e1da932ea70b00fc056532580ce4c949975383847e47da991c06726454c9699288e4a7031d1c936537f8972135a9bed31509c54dee27093798242226449853778e8e4dd63b88794a6931a8c34f8646924b24944d78067269122a64d688a8a6e71c2c3839371876a09d29b7c6a30c8d4d8625c804926c14db631d83d703990e1e1c98387089d4c8e991931525314c9e02d932701354dae2ae85c8a53308dc94c43cb87960f44182422d845a4ad29b4c16d036d4bd63b984bb0a5e4bd29b3c32324614d96390872300494d8e25983bd26024cbc98ad31512694d862cc84d4a6bf165c2c486a8a6831d249a0535d8c7a1aa2919c4bb0ee214bc919535b8eca13829acc31d05fa031417053578d760eb29aac05b09c14d4e02d932287c30f6c1f0844e92f726bc4bd8710a6a31f3c4279252a69f08fc145534d8ee614943a48798a6970e6c4025349925e4a529a3d327012d4d1600d810ca68708dc02c92998ed64a6204fc7a50f9d027604e8001013d4d062928792a67f0f54145532d89724cb299ec76d24f14cee45d88c6a6730b74227527fa4fe249299bc20d033d4cd611b876b077a09d2996c04d26594cce3ba9331856a1e52997c2370eda09d27b1c7751ec54cb629d84d6a6570ebc30c8820a3c31db411b84b323c2207c39286190fba138c1869329926a4c54139532791164c96489893725294c8e25987690c3a138a990c32524614c7e16480b2a63b0ebc21351bd801200648de4305860a0bec227531ba3f224ba98cc009002a4c5e1cd819ca62b25a4471486b90d6248a989c77723c24c4639287dca61f0c1c2cc81088c6b18d4986c62f0d514c2e9328980a4e30c1410692c88c9f12ec29392708c9b193434e864ea6131fa43a9872ea60f1a14273867ea60b1d4c9395303897246f2980c7690c46138a94fc0450036030494f844ea5ff026c444c96911114bf603580b087db1df403784f087d70fac22183eca5f700f40ac8822a5f31d1c3cc524d846a493297bc8df1133268444c52f58c7213c2979c00d00120722978c00903954bbe11b829704e64a1c04d48e1846e05b40eb83b504ea06dc47088ad932e22b2976c2cf25d7151c05943ad8bd649421d4c3ad087a)) (q (ReplayFast.packedGroup 6 0x3dd618691c70dba3c5635487ab0fb93bd616480a30152029c14784f31e2a42dc854875f252a4c9493283af1302073c00d930f1dea42f278ac53d19c214f405180a9014e0a3c2799411106e435494a932524ca0ebc4c081cf00364c3c8708ef58e661e32634c9c10592001405180a9014e13cc298852718d2500485c90b50c163e9a634c28f203240746348ce1906e42ba634c23700be1d8441b90c909621cdc5f483af039e006c0b581751f5600e463484c91246249c46d8869127a177408a827298d315a42b68109060e43825f4c76104ea236c522c98128292706164800501460a3c2799019138231a46708ef51e2a291485694412155291611b8be9148a12c48634f159e323c4c03089a1264a3c8441683af23c23c92522c0b900be50445f490c7006a291277ac4f3051e31a429e8837194d338685b90a917d23c52653d0d5215e2fa478d4c69a1ae42c478e8be980be02e40a59295264a24c41d78899039a086c08f49c18592001405180a9203214c429389c0948b177c49188db10d209d40b583af039d27064e094011f1a404c0f2901a9383508499489c1138605ac0ba9015148a3e947758fad00be02e401a9424948b40544e089c3007250248578f1b21be017c67048978f1a505439a88371eea3df49828f78800b00140368897253e4d8a44bc2b30009177e01a940a83531fa49ee4005a7460012091c1b109c500167ae90112032438c97781a9148a02cc0a38c69112e058480b85df00ba4a544988933113222b45f4811f0246001405c826d03721a0477a4be9a5de06bc6d145df97d2187c808901b252a24c4341893d0dbe177a634d0e31fb529160d492ef21c60b241478fdb202e4044a27901283534bbc871901900de504c7fe80b30162051c0138043007a00fc0d44897a76e514463441a9a8523f6c02e8897280e329c52381a9148a02e477c540780ba407480881a5035e3be480a823715da338605c9424912f01744f690111df24084a1d80b9062a225c0904c69974a33840d78c68a76f2e9467081b119993ff616483ed280d26567fd8ff31ffa017c18a827311be236c4ca8981276e1f5a438c87102415176021945b8e921352977c68125dd50463b0876d21ad4bbe80c92ef00de49c4a08545980da0acc057545788c60852a2ac48d0451514e41b8f78a8a31244114544f876a4c92a03d407202551361b2817ea8970aec03680aea8931dc49ca54479f1a18348115425a84a502a522c11f148a21c644c8870a88b1a7c37e486b806a502c3af886aa8870acc0369350a8831d7c030803510d6502aa1fc93d124d3bd677a861f1e3550f636b822aa877017c11b8f8d1df23f6c0b68031017221b2a1cd0172036187c7ed54378e9e4f7aa1ad01d106e404aa07d0b921be0a648575405a80a503aa19c06f24e150c63b785c6a85f1d249bf542d92ea171aa15c5610191477e24791dea8531b741154fff876a0edc7ff54278ade13229c6d38d099150964348922a1c701ac8719423801a4ca2a10cf5d02963be2a0fd1e72829507685a856f1e29432e86590d70a16431aa0dc6d50d0550668d58220a82f15942e454158e6e1e32a09c77909e1438e871806b01620b248095411a03a145480d540fa18620ac85d5315a62a4cbaa05c56f24b1432e27f84f52195438e03590e3016150263059014a1c70b34871537da6fa4a52871d0e300d602b4a04940aa81b1d3c26a540b80d60acc0b08f5d2652405c8088ef900c205ac0ba84b3046e4a5405c8f8d125e00c44365409a74e501e80e882d20495016417883721d550060ba9328a1c71a0487153fb8d3a1a8c2e250e3a1c64062977d01b09fa405a871c28f059a0acc97793a721c6145480e53f981ca00929f6c1752582073c24893cb8dae46ca9e1c6bd08d2085a9d2c6bd04254e1e09092f704e54bbe97790d509fe437a9bec93711ca09ca9b9d2510daa4fc29b1c5c726a30c94998c77b0511491636a92d4a1c73de486f90af21c6017c9229298a653072c0e7930989224c0636e91b2a48b1d8402f88e3126a491486a84ff09c14bbe28a84fd21ad4a7e3c084f0a4e31dcc278526f823621b2922d3a7105a438a8f0c77723c147de3a69350a3bb47349e151c1897249ba4dac1ff253d26c615893ca935f016497749ad83f24702250c45d094126a63bb91f693431d94994499f80ce4df24cec4b92801265e03993fa92ff00f49fc497d80d24fb24bac76f274925ce031937292d31d14998496782b649c24b2c4b92611258e033936292c312cc980495f80ce4e1a042c2350109254e3669244840f07c4103421d83e60872111c1f30445248636091dc849f08d41274255846a0952126c2350499094e11a8252841307c4104420b83e2082a101c1f1040508160f88204844b07cc112422183e6088210fc1f3043d09de11b827684df08dc13744e38966138a139c23704e509c611b827089cb12cc27248cf9242233a461c921118522de49088b6914b2484452417392ea05ca4a4c97512e5244e4ba8952916b25d445a4877922621da44dc9131135222e489888a8ab725a42ad487592d221d249ac9691269224e4b48892817b267405e4943933a250a474c99d11d122864ce88a091ff26a447f48e79352239a47dc9b111f521ce4d88872927f26c449f4909936a2422480c9b512010d864cb8360927b26844a4488f935e) (q (ReplayFast.packedGroup 6 0x510c2e350ab8086134a80fc30104c93ffe03580aa9ffb01041304ffb90ee24dc2724ff98db24daa7fbd21707f2094a7fac06d056602aa7f9d21704a53f6e0378533015d3e9e36e857e9eef010c29f80ae9e4f16442694f2580761ce43c6898323f2485c26492610ad20b8c97d4f2380764fa41294f218ec20a6c1394903910a220c90b88db04a64984139827508b20dcc169847d10e6240c1e04f1f8dbe219a2d2c05905364ed22cfc59f0d32169278ed2550aba3c6634a85c286670ccc3bd920a824f05d409392c09e270ccc9984eeba83e177a0dac16d03ae06d270ac065276100160028f5c98d31ea477a4945806a15bc4a249478dca23ec4b649458bba251c4a291f924ca4e3244bc36307450ede3bf828885170b7439741a98d3a1a8c2e44005876e001480c828b03524f9c81288970a8e406c41390230e8e4cca44bc06109e64f9c812876909c224bc8fc82b700da4074634901b0a7a40542ef8ce11df106a614584db076e001480988970a8e406c41a882f0351225e809901d105a20cc8128f19204512a635086a70b890e5698d935a85170edc0028eeb1e26225c70a8f1d056e4f9c86d882521b243742e3828b072a12a42144f1da16e20b441990db21b23c663bf93949e2f1eb477ac0c105c13bae7758ef5202d3c4e78990d70a8e4352789c5310a66437a44bc897000931a6634901c9deb0014299901c9dd70edc3c28c69a86a20ac9f39024932b19d432e8bf6912f14c480d486b891a4c021e5c76f1f510ede7ae9011000a0f2c2a3901b000a13cc80c886b079614fc1db899502c2199c0a39295126e239449888990eda017c2ed8569112e31a42b7856d1e3e1d1493687951e421c7418a87cf04ee0d1c98e4c6980be3c5c05c85710242433418a874524da433a44bd015283a15bc2b68896932b00141e585330a8e0edc77a94390cde2fda44bcf1f105e1d149ba8f2490d700141e58533202d0f2e1db889710d62654808901b203a001429e84f320324a5449b88e5125e1db403084b318d2051c0a59421202a3f6c775803d19c24dc400a9013262e0f2a634c0050a7a13cc80c9295125e47e480a85df18d2058477c4c69800a13cc80c9295125e47e4030893711ca14f480a85df0eda12cc63490131e2600fc0559319079737b477c9023104a409481384ad07953c4e80c8eeba3f250ec7c6803924b215a42b68ff2994f15b492c4c6985324c942028b16932b00144ca8531202d265644b901a92c750fc2ee486b912e0edc00284f3203201ac670942112c601844ca8c69216221ac7894c69800a136c260854900c24064259806b19c2508427982370eda4a544978931126e47e444c88e51e3a3e9c634811f000649642b68f1f0cfe4fb4775860d1e4e210c7914995932a42bc29e90aa932b018426d84b300d6338427982370eda4a544978931126e22644728f1d132a14f478b8fa727c526566538f77281d258e4b190ad0a6242ba4b1c96300d608dc02f89950a623c6486b499580be08dc86f8c691e35258e4b185311329258e86a85272191225e7fa8963000a194c2608549203a20c44159025112e408a7fac4db203a20ac41881a98352171a4b1d015000a149c86b882b1062258c86d45dba52a49ec2ed4ff3a03e3eae18392de9f531d143ca4ef580d63bd21e5c427079610a27d3d1f900be08dc10d81cb039a4b040b583af04ee046c4368fa71e2e00e47754fa78bbe00c47d44f7b895a0d4a7bcc4ad06a93c666348f189eef01ac4bf8f1b0172047c10d81cb258205ac7bb8faa9e3b01ac6708f1d0172047c10d81cb258205ac7d68f77806221da7bac8bb232d3dce21f8216835340940d4902287930f240e74f7180c64dc2634c4b10172177c01a8c6912453bd6a1180aa99c300f49fb4c69912a21a408f816b273d0ede16683b6932b14f48634963a1b206a42e348978efa4e521dbc005051e13cc16483b7112e42c485d944f21ae14c486f9405106a1df49ca90e8912f0edc164828f000a13cc44b8f711ee60ed499289951eed225e1db82c9000a225c85489630ebe42b42988ce092c70b24854896321561cdc02e828f09e620dc8578531215a2fa698584e092c714f4670489785920a3c279889717d231a485b8963264a430c1d7881e98d314c485c940510621df49ca90c097d31d8402e828f09e64dc41da88e311b624d44c09295106e2fa42988ef497d32fa4864489780ba0b2414784f30a4e14f444b90b72172258c4d09325218642fc1d7877710624854860489780ba4dc44718935252a20dc86a43b78592001414784f3076e3dc47bd8f730ec226547bb94032572225a4e0d265252926562989452876f0b24147800509e60edc7fd8ff31fea017c3b089c11fee4c944ca83af23c23ffa4e0cffb05923fd429888371ff10ede164800501460a3c2798c6913823de470c90d7216242ec030929513425044992893721ce0ebc1db88e5039e0734875827302fa1ddc7ba4f79851e3de485690ab00c23e963af8a4509c13de614794111ef242dc85a8f7da52a29169328a449ef3017c1478f7904ea4a641d78f7d252a49944c09415103e43427bec81f21b53de647188db126a260494a8ef5a82a431a4e0cc6913820b2400280a3051e13cc29e8ef51c32435c85890bb21be018499192951342504499290eb126e439c1d7877711ca073c0e6827302fa) (ReplayFast.packedGroup 6 0x5562ac5c619075e015c9b4c1d526d156263ba8288ab0f18dc1f44e3388f2126a6e3cdc70ae215b46e24dc79b8e15cc71955858ebe49e2ac1c1af043d42d63c0807b216956061cc8262aaff037c104557d8d6252c2abdd1e5008a54e2abcc1bd03860092aa0c3a12a8155de40088030e5d55d636494a3246a1b92ab9c08d02ad46963db87b5234955c624886db038a15faab7c71f0e262012ab6c491038208a2ab5c6b12aa555a6358955323e61b92ab3c6b12aa655968f986e6aac71ba40a99561914a25daaafc75328164dfcaaec0ff0431556e351869f0c95556611182f7918a1b92179c2f7085e0bcaaabd1a72356121ca8e82230fa2555608885cca7af1b649eb85ccaaa7117406a8208aaa31234433554fa2823b3c27d915aaa9b04bc27785c6a34b46943c6554ba8421712aa4c47110a9551e2fc865b0c2553be36194eeaa731b0ca9c554588aa53c2aa1c5e524a955063aa8268aa7f1fd4309553d8db213bc2e654a990be52a420494c08c532034314553b81f24792a9cc471042954de23891e50b260b0aa9ac4992a67468442f55118d765442a98c24505e154be3bf8286aa5b18040bf552b89160d3aa94c357089d549e27792d4aa4b00fc05755238bc61bf2a90c46510ad547e0398284a97b1aeca5e551d890e1b44430551b88b2091c2068382aa3324fc4a6857b0d2253caa8bc565019154563a88264aa27219442a885728f71d34a3d87ceaa23219442b550fa8421732988c71f2621543635e83acaa170f4c03b9206aa131aec43294bcaa0f117c2575505907652a442f5503920e23ac17855018d7a52f2a7fc077050953f63a8826291f3233447c48f391e6227c10554fb8eee1f72a7cc6ad0cce1b82a7bc7550ea22162a7ac0f923dd53ce3338612a9e30b4c17a54ef88e2215a477c55d0b3510ce22a94e5122e1264219843105ea0e0447f88eea9cb23b447e94e4a9db10c41c054eb834618a62fc86590c5153a634094e78da61c02a72c2f5086e0e02a6bc56529ad538e43a890ea9971b34a6554e1901a537e23d885ea9bb257431454dba34e528e36494a2936717e432c880d0c2626cc42f54d981e6039c01254d782560322a6ac74f26fd534e36894a2844b11fc36781b3102208941e08905119153463bd8286a99f1af410a54c988da5322a66c8c312a9532e406885ea9931af4a4d54c7a3ca1b0c1838856a98b095c1d254c381ee4792a60c7ff107552fe276872e9afb203c6be54bd8bd64b8aa5dc6d50dfd527e249949ea973197437454b7890e217ca5ad1a9044552ce9278804a963062410354af835e3622a56d2f325f952ae19c8d3ca95321ec4dc54a78d7a515aa52c81510bd528e240880f10bd242e4858574a943116435980df0322082aa4fc131279525764ae89baa93b1d54131549b81ee085aa4cc8bb11613d4602582609e97068c40383e89e5f3cbc7a588351ea1525e3a58262a0031af48f64e9d8d7a085a738c8a1119539be8008e7100ce01947374e71a0023a740318e70a003015c02c805b2001525602c85050eda026c93a84e2a86714cca19549383c24344469809ca92305d4022819ca36b01c48da548f8eda09caa46c805277f0d8c9df545fa8be113a199c0730665522e39c802d110a220c90b88db010a094c790845905a62232a44c6db0afd521e04d8083013922363b080591e4209d41ac847d063223dc44654858e961e52a41c53b26fd52060a392789e2701cc789547f86de094aa3ec045266e067c8ed93f8a8f71c9440251c18e924702937c04704c91c3e44188a911b6221411b90cf076a05b4387826f24de06d2a3cc4a5089d51de1bc824ca8eb14bc3cd547391a6094aa03c04b280d3c8e3a18f22a8e31b6c8d9546f8012099aa36c7ed06d94cde0229336a16b1d5c02790b4a8d701dc1e9934ea8d3012c3aa83a104cd519e4ac8624a8cb012426954638eae013c26c5461922e126aa2fc7ad05c1514e017809aa89f1c9438a8804a73f0c8c9cf53bb805201549dd54418c72148c94f543b857a0e64133543980521d6c0a79435930e0262a13c757009e4dfaa12c5810b1a5082a11c5a7284318c431586a89e4f01247935411895a5042a0fc3151e4150760f3809ca8230ac41aa4be98eb62fa24cec7490a6e2672a07c04f216d502e0269302933b01244ce490b9286242aa04c52526fd42de15790b6a75316ec9d45407858a1d2ca02c39704cd4fb61bd93eca8071d1c3c953f78e8613229f6c74104a54fa63a19426a7c71d949f153e78a6e1e5a9f1c029029e49e29eec55f0f614ede3b98796a7630d8c1f4539f82be0d3a9c6c4f30f354dc60ba857ea6631d9c13953239382220a985c7490a761e6297dc07b13614bbe3b38059029a0c5404c9287a50e09ca95cc5410f3549663b992158a5e1e628f0c0b9062a04828dfc077216d43ae87489b10e26099c132838505f2484422783cd050943a617f839104c1439e3c08288a1c70be422750e1864e128c8df50df8052052486ec05526b649d404b50db80da02c286cc3b51741435e45488d0a1ab13248f3878ca1a300e41bc8252a19f018c1da8274921b253c48650cd8eaa099a864c363091e0fa2163c2c7008201b485b50c78e960992861c7490c9d430634e86fca17f093485ec9c111a142e63b78792a16f1dd43a590b5a69e0a24133833104c942be3ab8264a15b)))) (q (q (ReplayFast.packedGroup 6 0x38940e98de71b6a390c6e8807b1c7a187c2828e19005a077402b93909ba30a3c6eb8db316d638940e98de71b6a38640168e4303ba015c35086a5267e392c3258dd11bb2220c04b84f30a0a4a7c71e4dd98c42077402b828f24ca225445493531c7a439c9c1830d06460ebc6e693a1036d37465b58e251b6a07e40a393b71b9a05240a68dc91c7e0f8e18385930215074e0fe86a10d4a07ec03b83e307a64ebc32381d29b9f057c9db4db5854237b26d9cb6b1b6636d4acc95f49b6b36d4ae08db89b672dac6d98dd7051e3884181804b008e0024013804f26a2383c9cf8daf16d636cc1478dcf1ba201546ec8e431c5e372471b851103ce02e40a4809721ba220c71e889527a6439a6ecc2a31bb238ac3058e2c9c1f36cc147800926a257c26ebcb6b051e1a9c34d8e111c3e383c3a88e210606011c027859d1bae36ccae58e489b6757b46dc8db3053236d2724c6a71c22383c1478e2100121a84af04dd19c620a8c7244dcf9ba20a8c6e74e0f9c3e38445b5828f0d4e1a846d895cb1ef236d4ae08e0f1b713de6708828f16d6387c6d895cb0d4e1a847bc8e0f2be93de6708828f16d6387c6d895cb0d4e1a84acc8e0faa2a14bc2e24db19c1e36c46d982911b69387e7088b6b051e1a9c3508e1f1ef2487c3a295b89ef30a3c220869b0ea20c0cac08f7910a9487e14786a70d423894ae595e10d421a9c92d8e249c5307e40ff921e9c3f0a3c7088e292b760c1c1478e1f001238847088b6b2bee3892addc28f1c3e00247108e1116d61a84afc95bb1c4a01ec03992d4ab770a3c7088e298e8a4964add4e1b9c4e0a4c70d4e1d9c3a0a4c71455f9851e387c0048e211c222dac0fc81ff021a57dc71287451bad57de03981689c3f38445b5828f08821a6c70f95f71c420c0c023958110aa12b49cbc34d026a05a26ebd3971bad57de70f8e11051e1a9c35095f72b734964adc55f7851e2dac71293511c2257c635086a72b961722ad0c04d2b41387e5b587450ea2387a712ce252be236e270fd5f71b5d3846afc85e91c3e57ec1478e110ea20c0c95c828f1bfa0a6c1518def1be24cfcac08e09104a3812708d5fb2bee57ec1478e109c3f57ec14780091c42387a708d5e31c2137366e882a11b99379e6f582a11bcd57ee5b58daeabf32dac6d7828f2bf20c0c1aa95fb095a3832afdc28f257257ce6f882a31bf957b6af695f2abf30a3c70fd5f72bc61504708d5151c1f384414e82971c1d384670f82931c2157de6f682a11bf957d671782a11c21566615195989c4b57d471282931c3157d614d82a11c1d57ce717829b1c3d57c66d982951b6157be3a784d0abdb0a8c14b8e24ab830a7c1518db0ab3336e414e8e18aa2b1dd4ae053b783fe07ec1918144a43f0c1c0824e178ea20c241324b6ba43e2dac6f789698eea25a25b5cb6b1be20a3c1488e16a6cb4d9414f82991c1d4d9670882951c3d487e5b5828f1be237f414f8e169c471d14adb4e179c4637b25b5c28f1c462dac0fe81fb1bca01ac0e581c907ae0f4c6f68e171c25388e0208e209c2f1e6c35086a50a66151c3234b6b96d600fc0218df51ba63834421860d1c09375e3a287ce9bab1d149db4b6b83460a3c353869b1baa375c4be8e170162338405593651c462dac2ce921f0f9e0cec3ca828f26ca0a247098deca43f07f40ff959896d71a84352853f0a7a2dac2938649047e384c0024e2383fa07fc39387290049385e037897d1baa12a2709cdef052a37f26ebc28f1c4137560b3921f051e02cc05585430a8a01b4ad08dd71c423754709860b1c2e0a547214e139c260a5471b4dd59bbe0a546ea4e21860654526ebce231c42182c6eb543b8eaa50eaaf5c74b05821e5a469c8d324992d765a680df16b956d63a995b4abd346ec93055e789f61382af2c0450209578e16592b8abc34d442e45281a5024982aefc6a70d4207fc0fd81450656170a04ec2a303b60272ae5c32300e64d44ae555dd85260262aedc7670a160a5477555d980de010c5b585270e361352aebc3d30509575618a8767270d574e3688222aba337bc14d8dfcab9f1df427855cd8e660a6c3c655cb8d4e1a8487385c2ab93053c6e055c7a35a126a873c07b21cd50e628c8739054250e2ae2c8f11235570e36894d32352491a9f1c50127c557063a28796933f14144cf55bf83ba187ca4a55bd8eda2382accc7190e36009290fc74f008614e4acc4df79bee37d26e2c4bb0b852dae0fe81ff0972010c0124b4f96d62cc406f8b4e9b8707f40ff8dc3243e3712addc6a70d4256e61e585c2ab6f1dd43ca4187830e21b2a5bc6d1296d56d629a84d09b8b00a40178dc485731dd415c53558eca4d526eec60d0c123772ad9c76524f10ae615c8794ab6307fc0fd85e9028956be3a287cf0e3a1e4a92bd25701c5370e01680291b8555060259540a4ef016c93b9352ab5b0a3c3ca559d8e9e5672ad5c0df1695569e3a795a6ab5314d4ace537b80c24deaad3c58f013d138e02d84e2ab4b0e840cf55a38f4a4a22ad0c1fd03f20662acfc74f2b3156762c784d0ab3707f40fd8639039556662c784d4ab2f13cc9bf559380b60a74ac95595852e564e0f3809aa6cb07f40ff9364ab1f1d142a087929a33563c1284c1d969e307406b8d18ab23015c0ea80949bef37dc27c8dfcab1f235c4449486a5c31dbc970558d899249fc04c55598d96) (q (ReplayFast.packedGroup 6 0x59c622b8d8b1b5611d49e28e4aacd7119cb35566fa76e34a2b36d3b71a1d59ae18588430751466e35a919aacd3125ca1b84571845599e35a8208accb051c1a9566385b6113ab30c4e70b8d597e2e3938306695976aaf965ba35208827a5d55f1e960882b2cc6970d46168ab2bc2ef048a0ea2b2ac413093d58b6121962cac670b64227561b8da2586a43fc87f02a94ebe9d791b6ac5758cc6aa53b3820658aa43ec87d11954b1e09f92c6877f0d5c4834311886e0c441df41418906088a09ec141276504de09e8136aabb0654aae56538802593ab28cf612a3e40a2b27c26d2051593647888beac9730c47258d4cac9330c41368c14ac8f4ad40048822ac8b01dc1445643832606540125641882a0ffc5ed563fa3a21272b1ed1ad093958ee8d68222ac73104c20a8ba6ac6f55e42bf5635882a2f12b19c119196958c6224843f074904de09b8024ac5f15fc8e781ce96230d9c3f94a91874a0e9c0258264951f2a3c548872e916b22d448e4b0d961a2c44397562d86ca0092b15c6c1043158a66d883aaac4f064c012487f90fe24722b0c6a30b85157e2af856105c10a2e8ed828b089d589623c84751931588e02390c6ac3b11dcb0e5621842e08540228822ac3f474424f5039a06640ec41290389ed33d747b482a1052a3984b038f5eac3b11d469d561b8232088a410c7170e262082b0cc3670755585eaf883aaac2b263446a4dc5897a3712b09cce71c963052b08d5c7248d583e932935aac1b119c1c290e2ac171b048408593042d58268dd8252ac0f01b414240c5818a0b82b02c385089d580e12991bb04e9580623c8222abff245cafec8bb1c9557ee2f093deabf31244227501f808e407aafbc1b30d9e0882afac91f266d57c6224830aabdb0c2c16a8352abcf11a410a55e18db21722aeac0d92ae55746273864c8e1f018c387523989ea48e24a2c4f5128943ae15590ea878b13e41e24e318a8a38c2714c4ff1c51573602f95d4ab971d84ae6559580b25652ac9c5052b2534660198d18a4ef141493b54f38d5a53ca97dc78125f54e4e030939297d313fc5f451bf855e46fa775c50b1dd54b4600592d0a7a71d4c9e953458aba4d12716c7411c59564602d95e6ab071b3cac154c780565642a62c46f298d52c622d94b0a90f00a4a43547788ce53122d2c51b0b49507e01b9476a7cf1d249f353e980b2507a987c03327d10f260bd83c883ef0124987417383ea05ca05ec1f701790d8611d83608ab712d42ad557f88ba55faaafc6d12abd529624094a4a8a31b54a28529b8daa4a6a7bcc6b91ef10f8e0b283e29c4f1d5471353f780764fdaa8ac2b52a29523e033948eab3701e4acd55c180d64b02a4dc46d293543a615e90e8a88301e4a204967808a259a4b0c06512c156ee24693ca924307e449053a18dba4e82721c7511c8538f61c78e3cab731d4c71a50af809e42baa88c4652a2155263619548a8bb14fca2e529f80f64a7aad6c1f908e221643e487c50d5217fc39755a9890e46ac8d386d12abe088440381a30c9555fe35b957eab3f1adc24d91d12afd5666358845b0cea1b948f9957cab03085cabd8108aabf121c42f553384f24b0aa52c6cd2949524e366847b101a54cc99b54518aba178c2e4543788aa125a9e9c4d10d82557a9dbc6b52aa54ebe36891ab234e08841dc885e9c971adc72553a18926050c118537d8efa18f427853538d921b929a2d4370b394cfe36386b10dc94cde20a849ea5ff0714a28529b8d72178c37d523fa47e088294bc6cf035e088293ec6dd24b704cc8d9521f8dca434691a885e9ef315742f185a09e430134a6a4e518d82085a161c7cd0585393e44082229c97035c1044e498d5e1b9a723c47505a6125c21c83b1062d391602082bf1c41390e023830904d116562ae86a90b1a17222c3c5870b2a1aa21e2c02f0ebe19bc04d888324ca196427143c3878a10c41e14e3f808a08349a293369c7b05dca364e3980b23c8271bd2171e4538d602684d89c631dd415d87969c5f37040a48dca9c5b0df41294e2b8e9e56a2714c06717d1389e15e95809c470af41d34e1fa4fa09ca70ec5e125a929be2d7833494d707f40ff8a6f14d600926f3c0671bcd268603389a09c3700ec3a192609c330abc6d84e1780324a5a708c5372b3d383e6ee81e125fe235a6f3c76d26f937863a194929bbb1d0c8684dd19ba22c740c58b2a9ba306440c68b129b9f234445481b69b9b1d3c024859909b136f639b84c89b671484acf4db1808e385a0e9cdff03a636cc6de8dd11c3a373c3508ddd0ee637343e886a70b8636f46e88b6b051e36c43cd84ad0bce219a6eec7452b5937666f682931bdd37461478745060638846db80471f521c743e792630bc21e6a6e7c745051e4dd26e6c28f079636f46d987451bae0a3c7138e1b1c8a394414b83031c6256044138e4e9b7b0a3c7114dbb809638826dbc04f1c4136ce6d98b6b108636fa6d9cb6b1bae1d141479375253636f20e9cdff1bae2dac1478db303a61d4418195811b9a57446dc8db7106236ea6e6cdff03a61d4414783031b6656046eb8e21009e012c004933f1b9a38d46ee8e469b9b373c6e68de09b9f37344158dde9b9b182c71b88311c71074e0e995fa9b93572c0398dce9b6b01cc9db41d396d638946da8dd1001201cc6e681d3028e05247148dc883a70a3c6eb8db316d6) (ReplayFast.packedGroup 6 0x11dc5db8e47893a2b7e8e8966a9317350c67d889f88ae11ecb3c435f890a0b4c45c88bf1176227c47a8907114223c448b8319062e08ec0a882f505de1f543e9805905261cf4016825311a2236c13a835f1c8e2b7c4bc492998c2262c3fa825f06de3554b878d2917f259bc06a845d05a622fc45e88a111e2253c0a9815105ea0bbc016808d011e1cf412988d712525c8cb90c6b52e415c8e2b693f6ae43062c3378616ae3f55c4623571d891a46cab87c48d2e1d5c6e87385c6ae1f0444980498b9316097c2428cb518c25c3c45c966e93175c6461893b71172469c8d58c890da2121c11081a32abe201c4078d3b06c6262ab8cc25f1a515c5e9db8ea3913e26ea437c86f013523e6b82961b04d623e274cd64d05dd23e647c83169d233a64748829f1d455c5663f80d5180d5c4e242970fa356586ab75d6c51cf640a414d90468e1b19bc5fc425f8e1a097cb5dc867298959ee20a89fcaccf1a344a68612ac6b0e6ca9c5555a3fe32d25f8c93f114215ec0a985552aa9269e4d3891890bb115c24d89171176599a386c25f08ce1c3419b96c90e1a59ec5f883f1083621725f8d67b04be2fc45c384152ce12fc622b8bf11176245c24f849d08ee58d2b3dc25f1b3959962fa9080a5430c1c788470d84be051cb5d92a10e1a1ecc3e6830706a659ec1988426a543119ca9c839b2d651c36b5d83f104be119c171836f2cca0c3416a8427075e0cc434d8dff10b20e6c40183991ba60c2c6f6873d006e095446888d511b62634b85849f122e22ec95085690f821c343cf8e03064a49b46f78e1304e14a860a392a117e200f460a96eb170d5c2e5f1818b189d5b7e4338856a93352640f6566b8d6a59aa5f8c6b517e14a8e95a800925455b36361953907362162b64c86705855aee12f8f6904be59c25f8c457040e392c0c58bf0ad671b0c8f2830710b1599612f9664ad2b5a541dc8cdaad5b56e481f56978d6a115cb35c18b040d58e614a9028abe755dc012828303825bd27b4d63919b6105c5f14e5f901e20ea12fc343067233bc12f8419094612b4b878e5f2a3e0a14adb8077045257cc181962b1ed157ce12f84191cbe547c25694d123fa5c4a72fc25f083257ca6e4c18b2a8d097e19c825f19dd326624684ae84bf119c0a3825f03f6123464c8dc92cd60d8c72f844f2d9240a417c96cd1cf559ae1dc8e7b011a2fe26e4cfa72d2e01ac22496e30156097401f966a99335ab412f43b98806105c5ed425f88ce051c64c84a507720d8c12f96bb2e164b7417c8301089e37247178dae84bf0d8c233814707ce5bd4b4b825f1be25acc73d830502923bf212fd6c704be5b12b68d70519110ee6b68826b050e54bca8f82852c0e1dd403b83b89933119c2578443091232648fe94d12a3e581cb6f92dd06065c4eb709520ae231dec3ee570f88ce200c3e58852ae1b58cc3ee570ba4124ccab6fc7752dbd5c2618183a4ae0f004c14257058da2121c1b183e72dea597640381a32cb95c0e06b8204ae0303ac06456f3ade62322b7fd2c728515bf640694b6adf713a42e356f99912570c5e2523f8bf248fab2dc4870da2596ca8e4d87901a361ab7bc4f91d815bd61b183e4ade722cc0f556f18d0a5bbe261914caddb46acb524e6b83b239aab75c08d1b5d5ba62bf807123655b9e233819501fa0842b72c0ab2dc600fc10856e3807a02aab70c6950d321732b6fc7952413119c90456dd8aba1732b6dc06b03915b6640794b684bf097c9ba56cb89ce5af636c85c2ad3300f40565651ad323a922b0c6d90ac157ce256903d2d963552904c25f0e8e0e92871d5f31b5d397e1b196bd03f60d8c23381c12d2e48c487192dc8773362cb158e5f2ca20ee47b64c99828e482469d8c9917b6046404684171ec239ecb57c0692daa02aa904c14708065abc814826d178a02340d68e7b1fbe01ac9049696adaf01a405796d580160512b57d6af19115b466c581472da22f14644808d080206b47ef8e7b2da74bcc7ff56d1ad9640a42008bf8ad9f181435456cd8526404ab65c26d1b1506ce3678487294a06ccb2d56c9a1c65b1eb63829d052e4042b63ce79052239dab62d6c505320a5c74256c5a0660a8c73c56c3890a532a7acc08d082e39ea7abc9011171397e72f8f5705463d62b57c26d2d5d5a5e233806b2d2e02aab60d0f31d4a0a7485956bf853e4042b5ec3e90efe0a240398228ad77119c7fa969784ba5a5a7aac07300ee3d52b5cc7dd21415ade2028be2ad6b201c43156b39be23d84227807124955ac6036934ead5f100c81456ad891a119c25751c98cb64722b55c1ad07815aa60d1857ead4f023c33b81ecad375344b4d56a58da2491ab51c07727ad5a860048284ad3f4fec324569daa5e47f414280770c995a6e8fe951f0b8d5a6674b82951dbd5a5e01f83a2ad275a4c0e75695ad2a10441fe8cd2ad2b2f6c1fd8ba6ad270d940ba83a2ad231a3c42f568f922a127ab46c14706a95a2e403955ead134edc63f568788860d94b40d2c723651f0e9e282028f7f0c04b4047098f861c243df567190ce414242ed67118c10c46188885cad0b115cb3356838db24a7aaf8c4672be20e8ab40c55d0b4657eca13567f893e12741ff84551a1d15862b08648ab8b5714aa2567d89ce152ab3dc1d31b82305406b8ce6acf358fc9db5677ac7e392ab3ac259074559ce0c086b5040d))) (q (ReplayFast.packedGroup 6 0x123cb8291ff2e290c760a3825f06aa051c12f81eb08d608941b1848f14ae12bc93786bf14ea210c18e81fd0d4e168c857928b07450c761b1846b091e476c99c844f24220c741f396f50eaa00340048b0310324ca2937c46b03d60894247814704be0d8c52b92bb1b8247fc908926e94af361c082967503fe295a6c3c047008a0e8a42ec46b2e8212ba112c1eb23fe0892386c80f1b0d089611296410e1a479412f886710ba5894b348f112e9e2454b8a80d52cbd21765f1970b10b9597e62396ed170d1c36112870d2c8246a21c7c56908d60c341c79541108648442279013209240a418e831f0e7a3d84825805f0f3e1d9c13988dd25bf172c3dc51a990ce5d04828485dac8232846bb885d2d4a19bcb99485d99422f8c0d68d768e1b032c112964104be5d3c386962510ba50dc6039745173359e448a470dacc608961128b990e1a12b412f91e508d6215435f973e973308948f281eb04be0cf4ba8974f1dfa5c5406a84870da2311c5c39745235108961128b99095a5d025ccc25f044a11ac0a3810b0d7e2e6425688549733051c12f8225083e5cf41cd8b9917b65cec623818b1ccd2e66112841f095a051c12f810b0d7e5cf4235885707c63a3c8408b99029a5b62112c25f0e1a07ac235848b067a5d44bb686c314ea0d9c224835710b254e40c997471be2476c0a382252cbe4b7cbaa8e7aacbf3d840a387c90b26410cb2f814d2e9a39ec00c96e2aedb5d1c2358df123b607ac12f814702165d7452b92c90d7e11241b388590f92164cba6965e8e1b07ac19e97510fea1c32b31cca1189e35dc23f86d1101e097c68a971710bd295eb318a5685e311541784e239c460eaabb5c5cd09ce17d2bb4c45505e95d9e3d385cc97332e640468c6eaecb00240cc526fae0a32d253ac46b152221624fec9fd082e29d23aac10f0ea92c0e23580112aee2b2e1d3804b0749295eaf2926e8e1b362c65a8bf90e1a203cb52883b10f62322112c111027a295c565822516055d8e009800902115d8640f9132aebf4e8436e855d0b9a1aa431f91dcaebb007c0088104aceb59d408281ff089d5d6e36884870441516601e9458aba7121cae9573f828e042c95d973eac835904bad56b78eaa01041d15641ac825adabadd6411aed2c0e58186d923995d6668a8bb729263492babc475092d5d565fc808d19dd5a7e36c969eaea726f4430551785b6545a8d4d6a52352217aba8c3b919a610145d3475587461d54132574f976e31fcae18d0e90c72054431574d8fb21f6c397574b8fa25472ba4c1c1037600921ddc4810da2557c1dd8220ae8f011402383a8aceb112416d8105008a59d2ba2c80f188d5d0e7428e79052a39da0f5c25f028e0d440f5841f04be5d0a95dd2bb1846035c6905743828e0d3aba0d6352a9150fea1f85d8ae7f12b4788573dadc600f40098104ae772f6c0468cd2ab8b01acb71555dab8a5be295dc0d52575091636084692ab907ae12281eaae73257431257378c021aa247cc469032a59d2122c8f9048a1b0c23481f9091a54e4abd91db03265a0636e91cd2d0123e647c81eb90ce07aab7cc45509392aa648a933691f332d4b1588f9296e122455456d18db25b7210ed1ab11ea087418b81a3154f09ac1f248f9954e097c69482d3090a32d4b1588f9296e2aa64078d8a954f091423481f904be051c5538aa92df234ec1b184892da2113ca9c91e52af6064c060834f04f60092b9ac5e1253d5cce4649731916607a2b13c46903f21b0449092d12c4e579ab97c7f50302551aa5fc5c90b8e158ca5f572d8d9a5cae40a94a50cb617e40d894dca4df1d5493783a29e971b4424391ab234e3d2a3aac3a30eaa0e9a0f5c25f03d65ca60a38350ae4f201c328568789220f9aafcc6dd2d0d54c603c81ce907b0d8cafc41eb848a11a464c8cb504be5c9c122954910021fd4a77874d0f661b0c2348c9903f2051c694972923b60d3c0f58363291a31a43d482e10432004c00f872f04fa5bd41f38819258107ae24282d317f20464b0d8d8b118e232c46488ed11ee22cc482887b062e09ac20281ad05a6203c386883d078207ac3c2842d00fe54c4168572997f204640a384891b1606b420291e51ec23f7c03892b4ae4f0914aa4880129de1d342348c9903f2097c0a38aa7155232245e2866f2e4e0d3cb7c8d3b2da2523413e87a92aed5c9e2448d3b035a5a9420288c9116607a4b92c1812a7148fe367865b247d5c7e466843895230e943a88a90ae3319b4261860f0d2215d2b87c55f089d23e608c88f89ce331a4227435f9ce20542122cc6103e211ac1af8d55048a5c62b44c9bb119a4a5ab3cd1a72abd5936b2682f4ace709ac1f3566f838a5bd256fc45715be4c22b2bc8bb2cd54c2623d849c9d33068cb7a498b80e20722480c417011a07b2188c47d234e24041888906925301a405548eb80924b22122c45d05a609141ab8485120e035422e88b911d659ccb2b424581aa11741d283a7048a3a64b39435f84be1fd4494835f189e30c423b8b87082a19bcb349045122a246433f91ab10f611dcb0d883b180e203cb8f435f9252097c1b7898b2cde4c2406a845d03e20d7c9db53099316117408881192cf211dcb44930901aa590442e568997325a248e89336acf32f8cb858ca10cde59ac36e9429117a46cc0d188b3092207a42028d76acdf097c4c58d1508ae) (q (ReplayFast.packedGroup 6 0x127c48b95490fea09e48d78c7f23ca54e4065818129c95d667388495028e0d4423d868f29de127c48a91a72a9211c436181f903d65d64a6593a11ad60714baf57599ce21a3ca7787b3093e245c47e95490fea114cbac8432aebf124c3a693a1028606f4a369339089e1f3c18f975eaeb339c42298495093e245c34794ef0f6655243fa91e52a7255c4065818129ca5d62219d1e52a72032c0c0838108660d64687576d838a4e82b48c1472e7d0c468d3969106215dae3a09260aeab5d8cb4c5753900e20eaba8c5d302ad5d3e0c69546ae8b5d14b5256ab91922414b55574591922414ba2574785a611644395745901e5aae1ac83f72d5558ae2a193849ce339c4b158d9cae7f53141a8562b8d1e0d0c19e962b08e25cd2b44c4872d12532ab9ec6d92ed65782b8fc00b00360672b15c1eb1ade362c1ac81eb1a523554b158d6f196a116416984852ba607ccb8f4e718d1e39c46ce573baa7255ec0ce4e71a9de552423881f9091a32648f29539083a38f419e83431ce15c2e088970aacbb123c13c84870da254ccb2e83e6ae6b122420e84aeace7231c465887311ee0d5cb398316ad931b740fc91db0d8224842ae91cf2d010b0e23782c2ac3f587ca58564b88de113ab09c75310090e3e22d838f16052a9e00e801702891ff621b8357154e0c5a1e0c3f707811fc63f8860106d91a3eb25868f2e6a336c8ff8c6f090e1ff423781eb198e305422d849d122e22ecb649612ae6b0ce43fe54d3aeae4684a69571586d60f9a9f8c69527e15b6623d9752ad8b14b405656798036041ab25c68f066e1ff2affc18b2e0534ee0d193a08d1f33bc3478c60936b114cb12468f8ffa11bc0f5868f1a66116c1a18d432c4a245c45d96c92c951a3e3fe84850d1e0d0c4da4bc588ae12724dad61b118e22ec23781eb10ce0b0c6d58d9d1ade114c725468f8d1e07ac647845b2db23284b62962490c71b34431468fae2a57fc0f597351ade2f14229868f186234ec1f996c52ead1a3e229849d122a245c8d388bb1606311cb3c84090d1e0d644da573583d6313c6a18d5d1aee07c422d835907f226d445c8b02abff5c5443395feae63139c2a855ffae2a1ff40f5846f05865cc46188d331a86353422d95ff2c495cc6b8a87fd18c2121423782c303d65cc46ae8d672cef115cb3b5731890a11bc161845b2e62127448a8917234e22ec72596c32ae2369ab98c45b08de0b0c6ca8e4b1172469cb6195711b315c5e20393c529615c5667796d986861ff21c7c191071d59b60cd95e583163e42954c1b1255134561b483e8936b203c18847fd936a308c65c87fd2db247fc63f8d1508f607ac682845b2cda5794b3fd6c5093559b613c966cac4b11ecb12566da35e3452b34c9152be7469ca6549b5adb2219c4da5361a356469cae9951d022259a24dad6d92d1a5b643fe89b5189e47fc60381eb187a4d8462383f32be624548d386d12cf14d860f58c3d08b209e48d749af8a0a1db44d749b5a6c25b644da971508f659fc48a8917234e22ecaa9868729be203cb365715994235dc40797172abd5b762ae83252dba5cd42e44be38812103c5f15361936a1ff413c845d2db207ac9b08d5d191e46be23d86d1235e127408889152356469c110955f2a3a5c2e0d188070fa2477a9b0c14701aa07ac9b08f10acd31f4419a5361a6c259a47d157058f661fd442c56ed8fd22072b6cc7fd067a33baafbc7b32a4126d68ff87fd9a5231840f58d6f136a35523fcc7f90ffa1c424dac2d3136a1214afb88c72c3632d2b62c9172cf722ec5815679ae8a537ab3acd5d2cc710545e955f781aa598a4dac9b52e51571636e843b236526d64da8d289aa31fa4ab7881c936b31846778d51136a2f1624284811a7526d606a8465091a051cafb95c5095a59d45e281891e2226d47d1567581aa117416981f117f2362c0c48359065e080aafbc1eb1add571606a81eb028e571406a81eb028e0b4c22e95f72cd306245fc55f783e2080cafb88b9081e241c1ac8bda9aa3107406a81eb028e3544b3484851a6559a624295c5978a062420795f69aa307ac6b7957101aa1174ae28d51299626dc45d820303122f12ae2c41d05a655c406a845d03e207ac0a39663136e5714aa9868710be20346d655c5917222fc48388f12b8a0bbc1b995f6acc711740f888bb11da21cc101837305dd597e13c91deac735cc445e56258812126aaf2cd0f07e634524dac9b52bc957de77e8f9126c301149b055f388ea50daae2c43706e20bba954c481102a4aa4a5252bb88f21272937c74b04cd47a618d93fea35346acae94b0388b61ad40c8820695c311fcafb4a579176081a1c7d1e907010c7600680150155097e02390cc844b0074007810683d7089418e81eb07e210648d441eb84be11ac18e81eb044a123c1b181f9089e0b6c99c91db071e54cc13c833d07ce219ca9c81932af61b0c23595492a82295c570967b20a1295e0d080250ee201ac168438f828e097c18e81eb044a0e3c1aa49fdac72411a1c7d53906c61b0c53a954108d6123c0fc844f05b656040c9933923b655ec8f2885d24225bd44fe838f202640a414995c51cf527f6b7a836307ce27f4abb80252be61dc403596c52e0a31ba18ec22504be051c18e841908360d5218ec1eb063a0cf4433846b03d608941b1814704be123c52b8f1104be07ac112831d04f2) (ReplayFast.packedGroup 6 0x4042b1cc18b2c7259aac17c6670d5a4d4ac16c4790d96490ababc3ff2ead60ae36b848d0afd60a60d6924707ee5ccac13c0370e82095212fc39904bd6096035939cad835b0414b82911d2d608e03480acac470b04b1155dd805a5772857c301215d588e1809622a5231db494858218eca25e2c0fc37d1f6960768099029052639eac0dc03b04a95e3ebc794de8d1f1a3c6b758198f3e1f02c0bc6cb0dce48d4aaf409181222fb2a94d52916de17445b855298bae17546cf5525aa525492c0acbf90cca2fb2868c6c921a15d9600a9764b02733945d4808f1691604610291f30dc5603e2328852b01b19d43745637891a58da23fc1ad08fe42c2c05c86510a94aa61ac92a8b013179c928580789361a2c37453dd8f8a4f72c02c4872995600e363865d0dc9600603995889d533aa42e357ff890a166ab59c46f2d655c0e35b9702878b016c1e25593805a564a968c1f925a151660b09458aafb118c64c4e2d806e38b215cc7470571545e22d957c827704eca8b57fd805a4062481c0371205223614d888ca9170a6ca4555ad8d8656b20c3c4b1030d544e35d9512aa971b64aa555578da2555a4d9c6cd1365049e0388126a95311eca5457fb890234dabf7c4572fdd48de36492370dc95fe631c97e498ef159463b57f79d6e142c76b57838cea5e0abfac3a528160e8a00dc01b03315fce22e82089d473a8c8cb57f18cca195457753fd847e4ff2684d57f1a115fbe9e28208af275e4cae957ed8d961b944b591a72a395fae08c9788afd311e494b57e780ee4b020a0c11902815df636c86488d3b1a74bbe57e580f213c2bf1c01300120412754d5e109e12d0e28c8b44962f2d0c20a8b1685bf0b7c3d84ea79d4e13e47545115a21613ec88a57e1ac2e134abded1372f795f7e364847b08ae490abdeceb72f7a3b5abeed1ff06955f6e2358858af1f5e3c4dd50d1a1a21b9abecc44308760e929b7d36f0b995f5e22a9242afab1a2c24f57d38036003408457d18ae63c0abe7c17903315f363618858af9717542eb8c52af9313a43c1513f8a2644fa41ec1fb10795f1ea1383010b3d5f16b218214a26f44dc8a484fb22c95f0e45d89172f8311ec24d57bfa26e3adcbdec4f91d8544de2838513226d479ea0a91e71b795eee22a9308af5b115cbd657b9a432134491e875307515ede3619620af6b1d1c3a583a4af671b2437357b18d5a55d25f3c5d50bae19a45f356cd88d65b32bd7c259009a0ea2bd6c6c908f64922489c9131239585e0279616af57203c62257a98d5e55d2acfc45d2b3d2cb6aba8b2cad9f11acabb8858a43f58c4185459b8d92487a1b3c6bf0b350d961b283672d9d58b6234962d074e0e9411e9642af4f4abc32357a5890642c2bd1c23d047e0b42bd0ca8701aa2872bcfc0d717f531de6c3810c85ef31dcabf8c0281eb03d4012421f8d960bdc10f579d80861352bcdc45725b15e668208e7b20964f8c77e49fd93fa404abcbc00b00120512bc3c3a9074e119c1325159a2b245c42838ecc9b8f371c6ff5605a0260bb48244c65af0e104c1ff8c64a1e33d84821814b1df93b9e77390f11e06052474050f18296053472a50bb80de01040574ee79eca3b9c0a78e60a1631b2c17b8220a153036406a8c049d2b11e4b1d4e93872258125d0cba107fe2e8a748ce9521523a4c14a82a11d2142a674a82a305323a42749ce93053642a274ace9521620a4414e8e90a16343c41498eac9d2b42ec85882971d2919c633a86711749585e2338049009a585abcad077208620cc83e5793a3565a3abc8c07100e65bd24d3c9a7093d19ee31c867aaf1f2524373578d8f162102bc5c0f91ca123164628222af13120caac578798ce100c64957858ece2382bc1c65d17695df635185cc968310441fe8b4090ff21fc24f5663880a2d82a94c0150012067a8e8d57f23a25be24dec47b137a532aa81c49124f931a66b796632efa10cc5ba925b196a0d040f984871aaa31a46c58359068e1a3c694845905a6540c3d994ee98d3118c2198b75068235540fc8489068e1a3c694845905a653bc8f287b318d254a4a815663acc635babc0c45d2cd557de34d95f703a54af6936876f25790e3e3ff838eaeff198c0d79733252d5d162409744a4b71b74246925aaefb10cc1a48b74aef74b6c7a88210ad5711fcb554e0f805e383abb7c55d0bc2166ab6acaa72ede1cbab3ac0692daa02b2a2fd77713150f7600d836928bd05ee1ee817a97c72f8cb3a5779808202aabbbc01b002a0512bbac3cb0b3d5dce0a78f10aee30a4480c576f9c2e007c0a2417b82f61fbc1b6575f937a5292a83c6dd2d51107e20f9506ac6f1b6cb1b53b388da4eca219c1eb1ade10cca6281eb2cc7066cb318fa2aeb312347d348638902218ab0dc4852c35598e0c68191170d0fd61fa964ea93b12541aa468f99de091c694443383d635bc21981470d1e0d5469481eb0866118ca4e9663048e409ab31c43319dd54aea9584ae8d1f10cc0a38355086634a434781eb048e1194813949da93a53f442954e581964792738d2db202510ce1478e71086607ac24a8be32cc510ce21994c50d1d46be2298380886739c424a849f122a469c8d5847b03d6051c1a897590866323c36895d32a3a557c11081110fa2201c40781a32cbe3562219c49f122e23f434794ef0f6655243fa84530866114c34794ef0f66))))) (q (q (q (ReplayFast.packedGroup 6 0x4400f81090e4e1c643e78a3315ae2c3425c91e513ae2884be88a889443638451098e38d9255a2c70c4b92fa16356390871931a928ce2d984bd2d96638456b867e9417293c505957f1465638656b8b0d160216cc25d85c7097205742a558a3a70a085278cc2ed15112b5e2d984bb097a2b5c78c86ef0df2170a78cc5b315ae12ec25e98a30de63c62c6fc4ff0a323acac51c6d53145637607d859cb1b71aec97158d988f61054bf758d782624bfa4f3c4bb097e279c4fc86db038a1942c53d8a72a2d51c63349470b1a33afcc688ecab12704c4c494f098ade15b478458d586921e52c69c4792df1634627c8edeb17f1c9c38c98af8d7e1f3ac40c795319d616623b849cafa34154be89078b09703ec9014df78d5a1b92585ca5f140a5a245854ac7901e2b1a4e3d84b126d16ce2d986d50db219fc4e34a6b8682219a2d9c7210e4e1f742d984bb097a61622d9c7210e4e1f744e387190976006400884b90b6637dc37c85e70de6178c8e684410f26215c6eb809f066e29aac3bc18b2e0537de39087270fba16cc4e385cf30ed29ae6fb8a6ab0ef2c3432986e912d647fc25d84bd2aae297abaec42b2cd5271e3e887270e421f744e391ff15ae2c34c5686d914be121c35698d0938f1c9c39087dd23fe2b5c58687990fa212f425c89c72eba292450d84872a3a1ac435f920d136e173cc6588bb0b3a62bc06597f315095d763908719097612e42f0854b0a9261dc25e84b92bfa1f341b355fd897a12e4bae86bf0b39271e56b8b0d31a6620458087270e421f748ff87d1317e1b2490686e70856121c4b689c7141657f45274b0193ae175458058d38f322bd2c68d875246d266e4cd89d6a4ef12ec25c90a71d1e418c839802f24ed633e25d84b90bd215328d6d7e9235a38cac45d88b097612e482a906509f241dac66c6ab317e07e48e64a538d62115cc1648c594a62a943658483118a1b8ac65c9d70bae2bd2c64c5071d695266b35818b29313ab62798eacb18f1a2c24d58c58cfe423255bc9ef14362adc33a98c4b0530634c1458c58dc647cca8b58c383f21b048e658c1883212bac5fc6b10d5e2882b12d78b29865892c5ec6dd3159472e3ff91caaf875f0c10358bb803e5602c5ccb03299a184a88ac66d012607b2756c6850f313a9e75391151d5962de36080f9043158963e794eea20f11ecb1243a788be0e9a753cea70a0e144c88358b5a08239ec2839046b16713ec74256698f163a12b12c4532cd25892c58c86708652c3639587190e421c9c58658af897a12e43e680fb23d562b60fc86c3239962ae8a385731e8d0e9e1b18419074d62a61b1841909120f92c53d1f30dd162962429236b14738348e658a188f6166ac4fce8f052640f2c4ed089208a0dec80d589bad8e6072c08c5d50dcd51c60c59810a46b48d43704ad795ae1c8438c94710f25620e35c85e324a151c6a3886d50976006425e801f0bce17146e2988306560512c41c7270bce371439091ff0fb952ee35086fea8e32b5c3908719097612e43c987950be602a42a54ad78f3251c4a5d8ad708f612ec25e988303f61a840fc8a491436115c24e95571229620e35d9882a97712ec25c85e70a9151c643294ba9337297c08c8aac91371234a3841219336226c09047998cd61e62bdfc6bd0dfd1e663cc97bf059a420cc4d84f90972415ac4dc4bb20cd1e6625d906709e61c8438c87990972623684184f920ad5efe25c84bb2f7e623489bd1370a0a146c2889138b12f13dc2818eb8af7f1c6439084f3312e12e425d97bf0f263b5ac4bc7190e4213cc25d989b09ee625ac4dc4b9097613cc39087191d663adc28187931d7162662878ec4b12f143c3c98ec4a9771aeca5d5895a0ae419c27d8e82b1031c6439084bb09726202c49c4932365371636a8dc4b1231b54354587b8dee1aa2319c63330f5623e8dd93ecb11b13ccc43588b897612e4c45905309fe4162c45c4f50a1641a2c44c18b1f31621e39087190f255bde28996f6b10b1b1437358838daa4732c40c5e90a9661dc2a4587f8cea2812c3ec6670dd161ee390872b103561e645e894f0c21416e2b8905ab0ef02a43ca58758caa2c2ac39c5450f354f861e693e0b0e31c4c38e87ce981b30340c58b9eb0df01b49ce586d82920252c35c055029a146404c586780ae619a091c8db24ca048c13a528180b600b494058698e721e32c33c02d03b60a7404d5839817205249c9473b8e7660e2c32c78b18e13f8ec328fe30c4241c2c32c61f0c3a3fba934c16d24d1249627a89252e45618e29f874912e96186677878b1b49602e35d980ab0bf14eca13585d8536016470f58498a5a6122c2dc06102962512c2cc32b0b89615e03093b8b07300d4c1c58558ebe5642c29c05b0056078404d5405809650129a1c29726856146491984fa4ca56423cbc76f0f2d61360b380b2b097239413b584982ce42eaac3d3832b0e4a7ac23c05703b6514ac22c02f194d610e9c5809a834f069c4365841a6464ed28f0c0590292478298ad315252160fe0238301307b056c41155a5809e5692c1dc029029e0262c1cc573099160de2799426a8a7144ca295835901a34e2563c80d158d50feb91856d287d602e232980a855b01b402082ad015d60ce379942089c3118c108400189ea15b439d84e1000213223dec79f05da1ef270fc7611c3d60c6ba182a10536) (q (ReplayFast.packedGroup 6 0x48e4c344dc58a6a56d4340858d0b0218d2666d84f1105330e6618e7f09ee39f2661c5110a0a414a606c06d05664e725d1c3b707d20a125cfc02d00ae026a586c2a3078926be0f389ae857701b415d939c96174c3c93f983a96030164aee4af98b22208a57ad26509b92bbe20e90e695cf0a5402c802d1c7257740428ad7861a051c9134ad38646575a563c31500be387a561c161263d2afe3af9868956f1ffc1294ab3901e3332556c2c93099058e0b19698954b00fc92f4aa18e26206a54fc179239e10ec10a4a8183f61af4952930d0afd293e008957b2af1290e23c84570d6228deb1f8208840b062c1024a338b423c8492a4a2d89da4f5a502c449087e0e8a07ac0b9272503a600880e901e927e600880f127f127d67ef8e7b03aa3e424f7c9ef174610245cf49ef881e105466149eb831a30324f3c00d25e127860d193d693af555c4b549cf8d9253824e6c4572ead266e3e7885892830d8c7a544bb929e2502008c0110975006648a8e32802300645738011145a60bc23d896b234e532cc56872b0db227e2395d5f512ed1c9e23d880d0d5a166a390c41500451c6643382c280471ac49a9868b0971004635886672f5a004200fc4152faa6032008c6670dbe080401180110332006400f89eb139a062c6e98f990cfe006435886c92aea1b94acc9569158625ac5598a812ae20cc48d58a432c362a7a2d9cf7512d9168e2298407093512f636d9892803f007c25dcad71619007e36f8ead003e2bd225cc4572f81007e4cd801910ce2c3400f85b3097a61fc84685432d9619fa00fc01f0032266c2d184f3028e1c84395881b139e186443385b3097612e4850906320e63a3c3b2802f00b6138c49b888b012e105c04c401f93ae266c0a384bb0972007c38c87270a9d1c6639087190a821e54846828f24ed007e27984bb0972007c2a649d79336006443349cf803259c200fc0190b661c8438c84bb0972219c3ca90a120c641cc747828f003d1c9e00c899b0b4613cc2d984bb0972150443390952142418c8398e8f20a20a8c0178726933716cc2f98dc4918b0a7470745a38b461c8438c98808e4f1d94a4045a38596633a250ce7f1d122684730401f805e56ca00cc4a1068e275c4e784a115ae2c3425e84b90e4e1aac35788c500321b6400f81030f9a168a00fca4f13ea5a2457c4019894216cc25d8019097a007c2e683390289231656b8b0d0942467c36e98cc8e4f273cc5e84a106722b5c58685b30e4e1c8438c84bb097a1cacb6a85cd0b8e1b642e78a0530ea4d4c4b591ab1336231408c968915492316ac188c493372b5c586899b146d273e4e78ad70d5a2c324e7cad7161a199c56b8b0d139e1284bff83391559273e390872713c21cac38c89cf2daa201c2d984bb0046006425e8a330b9a1b6456381cb13bb12244f749cf939e203c4f349cf95ae2c344f089dd100e12340fd86751466292456386db239a1afc58086e912d6469c4e74a49883248aa4f3c807101a279a51fc675314d28ce56b8b0d140a28b455f8a0b8d9256624f0c3390941277625080230032004400f834327f9272e81d909f062a3db24e2c6c930211e663648a208c6719d4aba44bfa46a528a250c799145a2b5c58686330b9e1e6425f84a10d6227144b688bb13ba5e044e549dd95ae2c3435886330b9e28ca4e2cad7161a18cc2e797b2894316cc25d84bd13c227744e286b12aa6128445d811112da62142e644bf8c66179492d8ad7161a1e6435686330b9e3ab4c3e896b12da46ac8d388bb0d92292425f8a0b090e557c1108807034627bc2f48ab693df10649d844bf897e12042438a3e897f006401181c90e421cac40e86c9097612fc4f7885e94932b5c58686c90e4212ec01180190e5612fc239848910be20740e489ef958e1b6432847998c661e640b291e48f33118c36198bb315a1b1456b86330b9e2c3455086dd0db219f4bf887990dd227bc5248aef12d6121c0d79418954317843194a99890e4a5a544d65105260a848824a85b13e409a1e4c3c9089d29e684390671ece26848184a5f9e16408417690969337121452f899b2ab128ce36486e712da22ecab58a98939f528c56946338b6612ec31984bd279e273cb658b0a94370444ab149cf8c6629e45448a85139e286cafe98c315ae2c34c6590750db25fc250dc0cb15ae2c3425e84b929ea286c358845d041222fc1b388f10f6653c41a08aa0939f2a24542863314f2032c2b48ad7161a194c78c8465310e3d1cafe89cf319628cc56b8b0d0b6612ec25c8e8120aa419483d9077005e36f4491960f2ac53d1e0658ad7161a53d450d86b108ba082445d896d15ae4d4c5864f198b6612ec9554a89b10e622a53cc4bd09721674c5f859e94670064c514a218cea1b92319ca210c66622c57a4a21b10e18ce38c84bb002212e45198a890a9a18cc80c82bf04c918ce39387190f9e28cc78c84bb09722a242a68a330c66288454c8011003e0bb453c8f42944318cc54c82ed097212ec54485490ca6153439387190f9e28cc56b8b0d0022007c2568a2114f305840844a21a3ca3cac510829f13ae02a453c463389721c9c38c87cf14662a248bd84bb1bfe15247a39181108a4734256911b105a18cc84c4f47906612b488d4a89951212e425d854b0e321c8416687949e33004425c801f29de460c08698ab1e323d1a544d8d50ca6) (ReplayFast.packedGroup 6 0x596ca718b651a2204846c580f91b0a1abc365969f0b9e17446bf81352e321b9432997f129565ccabf8c1211b16139cb99c6551b115c6610c8d7908f225dc48f96f8ad3f04846c580f91b0a1abc10c8d7908aa60b2a71c2191af2344422a81211b161b2c23c849d123a2524a718d851c93175472454e38242362c10c94e31af1596e0908d8b233e3614357949b16ca175436582191af211e4373896b12e225dc8d588a1123e08840ab849f03b62f72968c4932e6504865ee82191af24b4420a86bd02422d94c0492511afe023c33b9045155a3a0aaa2c66b09861acc30b54af8d665c62a55d69f0b8e068c3e8965aa5a354e40c0865302422d9410c8d7917ba1054a4993371b12246433c88b32fe10486a9d8120a36f18440c095e68243361410c8d7908f654343298bdd2992344422a86bd08e254e40c0841502421ecc42c87f50d6626cc6c486791afe130c30b91b712a904866c28bdd043235e420a91e501ca032ca9c81812af611eca8686532992344422a814725a2326c36896d52d12126c0d58d89122a245c33c91ab234e23b449f8d7f2ba6537c4309545101604842bec6b3098615f2968cbdd043235e420a94c91a221154567813325a226f46c452d1a39e50f2339c6671bed08663618bdd25a2326c10c8d8b0ce62d94a7a8d850d5e52ac69e84830cea556485881110346166c91b88070fa20c54a5793d723fa4c1c81854ab86822d92339d2d119362f7410c8d8b30924b4464d8bdd0432362c3658463042a0604c06896b12de46ac45981411a7a19d4480833d19a908664328bdd30420fc49688c9b08c608646c586bd200208540c0950116ca51f436a86ff0e02194c2f38d7f011e07b474788af270a46aca55976284331b7cc3a821916ca42042f48d7f0ce61316342908c84334b4464d86cb30ea60344b788b312d6469c8d5982107e2118c0fc8147090e574ca8e955f252e088408887d1100e36240d193d7098a13bc2738d851afe1b042ae8673011e5084af081ed1db606040b18218b0eb4b4464d987516ca61262ea98491b0961d62e792d119361b2ca7a8d850d5e17446bf9875235625ac5105875a5a2326c23183411a7a120c3658acf04464a5c11081111b12068c36c84e70b8e471c9fd95b30ca10556ab08154b093157424386cb0b9e175c6bf984904464a5c0888d890db2139c96a58498d9646ac466896b137654743e896cb1b121ab432f86e4b04353148f28463309254aca7a8cd5095e122c078816129de5524c388e210e9a6082c24c463095e122c69e847306920d0c9688c9b16ca0464c248d8b0d5a55643348bdcb093118c35e947d2c423dbac10c2870f2a3a42bf8c1ed011e35faa3ec6d50bc61c02968cacf2c6e362c8ff8d3d25a225ac8d3957b2d86362444d813928f958de23186bd1d3a58dc10a52d197ba118c56786692fe2361449092d128fa3624c08c6c71bed5fc65ee866924b62d942ea86e8af8b1ffc309533f8cbe4cfa345c68b0dc95f0e23d84152996468425c5637b05657e4add55ff8d960502aa3d19f1b09538e36181f9159e1ab42ae919f1a221154a718667123a4b644a48c9b1bee1ba436e86c70b9e175c3548d891afe1804273957724fe3872a71c49f082a2f72568c48d2d912b36aa39637252d293e273977c8aaf11ec2d141218aae156409087d68fc725ac263d1a73009131636486af16ca1754373896d127e25ac8d391ab0ad21b7c5688acd149e326c0f984870442574ca8e955f0226045ca5581a3034a04443e888070ec634449eb973d01b2139c2aa8d7f121215dc2bd84c7098a1f8c3da94e2949f1b2435785d50dce25b445d8acf091a1b6caff8c49113615fc09c8a4eaf5b115cbe148b583da22d424d574d892a5aeaba4d1ab0dd55cce36b93cb002215fab7fd1ff1a7952aeb0d94aaadab11e4b67d7330441590e23588549c8f115c72353c5a78a59aab1fc6b5032262e291fc1af247d58de4a788c8ac5b1434585562787a6581aaf4c02d05260164af482748fdf1dc43f7872eac1f0b341e555dfabbe12a2afed3fb25cd49ee27f85d924f64ee2ac6c02f0a1a0164ac655f9817e0114008541d8a225072afad1b30876085aaeec06902b24e12aebc6bb0dae11c410a8e9d2af64f2c2bf80bf002156ce3bb88570f4a0682ad6c0370f1a260c0c68ff2ab4707545cf47798f4a1de4397558380aa00a4c365579a0fe3db40a68e8ca9e31b44a785577899a03fc2ce54f1890e46ac8d395d310c204443e894508ff71cfc2588e1b04a61fec8d254e18ef60c949f08286a9b31cdc3ad857321a952fe0248dcd09b246d63a98858802300448da547d802258daa0cc0112f894ff6008962ca7f30044b6753cf8022590a9c9c0112e914c3600896fea5e30044ba652c78022589a94ec011297d4a2600895f8827b004409e527f80224b1a09bc011026d0a2e008828aa4ef0044ad15239802256b28e7c0112af147360089576a3070044a3e518180225362093c011024d446e008929ca16f004494441a180220682397c0110e5d00960088024a16b1434b914ff7896660827bac76100b20a740168f7504ea3fdc202809a9fef1ce47fb88849eeb016439c829d005a237447192171112094c207809a9e8f0c1cc1e4cdf8a26337a790c05929162c0278cc14d24f13ab602590b69c730aa485a4e1f857e6122707c76d00ce))) (q (ReplayFast.packedGroup 6 0x1ae4a3e4cc3832227620e5c23f002e008412181cb2d0e073a558ccc331292a6ec18974320660a4c80e4a658b5a4dba51cc9d302322aaa508c18b031a2842503c6cf035e5b524efc5ed0df50896007801d020a0b0c112489d88a659fa138c87328c1087622d9716828b05141fb83f313d105164f183fd156100660a3800f002e007400c827113be37c43fa8145043a4ff40828efd059a20cc783421d93be3944532814500fe09c400c814714fa08740fd889d23b611941a8489d84e2277c5328e510032051403f8a7d23fe08761218a392cba28e41218a9b140e0b4c2418151043a2272728ca65028a01fc6f887f513be006411e8491091e5f6451c8a0715360d7cb0d4a658ffe37c20a2c9df047e090c0a283e525861224b944145847a09c411f89df05a237c41478019002e0ebc0a28ef91df63bf472a874106f600b412988d111ae236c444932f26863c047879233274e3c142799594828b051c007801d020a07e4238814514c937c67ed8df10032051c38d800f04821cb400e8e2f020a3704a464e2f83f209041218471089d37c60a3800f003a00647868105028a38142388a659f0e476a503ca3902322a6a4efc147001e00741d7801904e2106c4ef810500425cea345c68b093d277e8f2823d1df21c6c00780210e5a065c774803713be0df44028f0c93bf08fc77d823d1df20a3c16582c91e0e395439c876100b2580a1a5ca7d13be06245074271803209041218df104e237041a58a6909121194227434b8032281c1388efd1b8237c40a387230e361cb412184950696123c145846b081229926f8ca070032051c007801d14e204140fc8f1d06a929c611f823d1df23bec1488efc940f00640a382711b82583c1aa4271828e003c00e810508e2051c007801d020a05140fc87230e361cb4121834b091e0a2a0a2c1f91e3900660a38145003203641388a07200640d4231834a943b051c0fd8aa714e1281e1388147140e086c5538019143a032c00780171c5e3d848788149023239ec6f880ac9c5f09c420e97289be303642f08aa294e337c471782c91b5d281e00c80d501b2032c5038a70951705247474a07887612445038e51149529c600c80d501962a2c0fd968d2e5209c600c80d5143a0514065848f23fe29c419e8271151747945034271891e08fc12091e5142a121c1384a7181b2032c11f8241200629c451791ef090e29a4138d43726c22452041ce95093d006650e814514c2020c20d841d14fa29fc2298271151647fc5188019047e09049b04a8b943a05145308083083a29fc20d8a7d08a629ec23b8497122a46acb639571220e2a2ab63ca7b2c3628c2138c491091e28c453d81192f25020e50e8147010629ec138849114622a9c08c8f6084e3020c50e8df1028e476c1a884ab20a1020e11e8a1d202600cc11f90291be2051453087230e361cb412183af061a123ca99828b07ce020c46e921704a249848248741109e4132041d32f04e209bc820876101064e9c82385331cf55a3623291daa9cb12541a84a1d943a051453089df07e2032c0078021048608f4a728489081e29f422f841f07460e944228217033153964ef841514fd37fe6f682ed1bfd3f6e0a38fdaa06b032c8018e5114e13f6e2448f87891e0d4250ed4e501aa28a20a2c0cb028a479450e4f1d8912118c8ed4145828a051c78e828f047e003c00b823d1fb53c7606c828f028e003c00b80ab1e3a40d424484a71f0e02346d791da9f0f032c7c391ef13e13c7620c968c828b0a3c0a3800f002e3c740a280ab13be02346d7960f2dfe29fab07c489094e476a81ac28f0851051606591e502893c761478147047e003c00b823d1e3a3f6e055981c9e3b12440fd828f028e476c25397dc943b287450780d7150e0a3c0a3800f002e08f411f96c7015e032c7ed828f028e003c00b823d047e5b1c05780cb05220a7c78e9032943b036406a8a1d051e051c0078017047a08fcb6380af019640d47edd0110532407478ecfdb1eee151478e859ea06b0a3c0078017047a08fcb6380af01960a4414f82ed206640d47ed8f770a8a3c76b078f1c828b0a3c0658147047e003c00b823d003a27f4c0e8fdb1eee02bc81f854521e2410c0a2856f06563c74bd056ff892a5a36147968ca007298406a8a0c9f0f276406a89de87830d641e04e7384f248aa734ce691ce6400c0f08f869cd35bfc73481db1f695bfe0eb81d51d555a7e0f58b6c9d67625c759565b8026002408353598db2139c70e43c9891a1b5cb74982b2b7607ec232951110ca12bc9ac83c8ab8f571c11046918d6e035cbf745778d6e062c10284c3117e22f44a1894f0aee1a44308563d88f258f40a053dd85ba4f72078c0f123c9551e2f293dea9c719a4bea8df69a2306bc32f90b0843304cca1440f7892604c411440f181e2326cb7f81211b16538c6c286af043235e423b80f11936551c5b280f71a22115436496f92486492448a85cf0ba2469c6bf88612fe204cc3e885c6aa8f538c6c281211b16175435782191af211dcba686c92fae3442a71c30d043203e456bd19f06a103c606581211b16086436594e301e22d9408c8141119622840a98ad70baa551c68840f1843235e40908d8b01ee344407c8d8529c61b0c357845508e203c423c80cb305a4b64aae85cf0ba2194c3d98d7f10b25fc495381610a95538e3618d3d0196) (q (ReplayFast.packedGroup 6 0x290447a81071f5211cc21d8437085a127448b88bb15c23dac18c832715552b8611e902105264284567810700321ca4391871b001e00745708a7d9e16059483d8a7d0f9e043484b86c32a722164adc905d0ada563253ec16520f600b41498acf0ad21afc53e958d10b2425c82e8ae9211e1464c3593ad2b952ba6a01934109e64cf48364ae1a14208f48108acf019647945704acf8e7a1d045679096861f0b941878a61067e29ea570c23d204200b4149805f21422b7446b888930da5a5c5144add84a2094c84b8375159f210c84e4ac193a62b8a53ec56902c21664744905d05265632520c10721423ea44e9847308762454520823d2042274c08387290e3629f453f845d05d62854919909694fb041c394871b048608f4507849f08aa29f48f295392f160fc41d281652b721f3c543907b20ba15b484b4a41893a2b8a512c7290e4608fc9499036941f115422b8a0e943b1d0cac64a018d6e5fba4e9c9d3094a1c8c4e9871b14020a3c3ca8465047e0904121823d089e12b49b28dfc9403280408349d388ca090412189d31c1a113a4e9c107068212245558acf13a609b4500c34914ed274e11f903c844b041c394871b2c49041e4e98019944a47940658e2f1402041c1128add158212442478a41153a00648cf8a1d15b12b0650082251582041c56e8ad58cce5ec2188c80f062108960838225140262c255dd1d320752ae61ff91b92945296ea6d8914844b28941128ab92989089654a801915762894717847308e228040a396f9122a46ac55c82252e7e0c9c1948b0714b62b845674abb944a38bc5008107028e124caa8973e944b2aec8ff8a251451292e120823d2cfd28965748a251496290c52d4a4b95d22894120823d0196035c06a8a5315aa292a529c45708f21b2c529849d029658ea574ca0115c52b56518846f2cfd2aee55d8a29144a2804b378ae30d625f7a55dc14714022ae416183509573041c5008866944b041c50081eb1576289456e8409093e245c45d81eb16062aea553c6c92ac928065538e2f09162802112d1e5028e1ca438d8225298a582c3e74aa794020ce419e8147001e007408284650916476c391871b047e08f46f68dc120061e547094a019ca2296c7288a011556051c5538119094a3dba500ce51028e2a9c23291db1402372a51ccdef1b960c547014225a9de089250ec5d52c05285e35185b90c8d280651c8a5a913b116c7254121848608f49c44107820e38bc44e848f0926048450095c314b527a633c95d09147139cafe489d913a041c4518aaa913b22745008415028e296c3688a390105276633c9808913b22744328ae2913b041c4ec8e2f028e2274249973e913b27644f481071c5e290444e89d92d22041a4f8c39b0845276608384711c5e1aec0a387290e460074728848b298a2a9c3ee94512b01227624795c315811a462358804869711ac41e4145891e0fba083ca2913b21a444328107048208f450b814508de0c2c3e6889d15b10516010800f032e006421181451dfa3e4406a834a913b27c455c841508f6227250bc865142e27c456f8ad8942f11ac0078021048608f47bc884303320eaa4ecc69110ca2b8c23d967714511a46391871b0daa1aec38085e70f2651f40838147001e090400b8243015a421cbd183f127e25a1c2378337143a113c2398a1713d2276434889f0942f5a3456a8a170d222ba2b46c08f1d1d5a1e35d87290e361f3c00c885708d6108a9f8c7290e3654441a187cea10f08f411f8147001e005c05687230e361e4c9f84e5183f63942083c147001e007408281070f9a1c6c007801700421cb436a855d3106178c1b3937f0cf2148c30295df26bd228e2388e9d1c5e1244451880f0241228e3968e2f0e46124440e80cb091a0c340a3800f06a2467cb598307298a4a9c84c88a320c215b457e48a390ce1cb4391881d0e520c343ee823f210e2b8c090880f07fe40ec24f83151145421e391871b213e41ec2f386f90f26421c415908eacff1f341854b07acfe1b64583567f8b9e4dacb37c5d515f9580eaff811910f9576e08c80829f5310ec120823d068a3ea418581610e461c6c3ca823f047a4fc654d8a76a35308fc11e903720420a548474fa9ac060d1425291a90b9e17ac0b394c31f5229a45178a0d14a629ca8d4c30723520d143948723252612949f84ee9847e08f47c78f9f1dd23e329f8c16927e2171c0078017016214c41d688669dd33e6c7748f972bb63e4ab07c4570d6e081ab01c491060e46a41a287290e464a4cb0181671f5229dab01d429002e00840b485c7039e003c00b84e7016146a61a284a508e610ec0ae815b048208f418594c3022204cc8d48a0d1f531c8c11f823d1f5146a68d48ae29f533ea454d51a988ae1c8c38d823f047a1e5424e8a9b122a46a451754bb8aba008439692030daa620c2c385c3294318ac3025461895a40f2a1bc4912cdd4ff635a818b2f594f1634d94ba9ce7106c739536f8dae15fa961c1f1122a245c48388bb05ca5fca919d78b0f9d43c63659246a1ab115c9e250359db640340ea8fd4940f198c5034fdb8cde58e253ec45308aa29f27c3c6c910c12abe06a8202942319a46fb49e39422278a4f2c6c3042505160a28aaf1582101c4f24f1d865e5282783c28f1e031c8c38d87949d2b142c86a4e51891a5a32661c6693111278e66189e29be3) (ReplayFast.packedGroup 6 0x19347f18775164a4f9c0b441cf9f42073c004807100d201d40398fef1d1a41c481d81d5005616fc81282c1218e49bcc2f908b2512141444692752521163e29d879a839f073c812858f30be422a2c7ce09039e40942da9071281e40ec0278fa10b1e3a3401581e30a0a0b04863926f2646223602c8e092b2a025c827814721c258322dac525284d163e29f9426839f3e840e793672075161e6e69098839f125c74682930b1e41c429292710b8216c430c909f20fe1d9c0e7815b1e1e46a484c8dd50596413c2c388e10a2e50647f7458f892e3a341498037046a1d2470484b30eda21cc83f899d0a6e3c3c2db909f111a229c282908b2bc6413c2c790990e7a0bb4128879f2bd223444bc83b50fbe3fbc2da85ab09a24a14910458f8a6e163c91148a785264c9a446c1e103c6413caf1908a90e71db424b8e8d0526073c28094808b7f125c7468293005a1d24004807100ea3fbc83895bf2906422a0e7c2eb2126125c7468293039e0b2c82785bf09e6140428b9071211649c42e0932d0c72186484f8fa12f0a3fba2dfc2eb2126073c165904f092e3a3401680590526135c04d8883268216264e090708b0f125c746802d0526016426b809b110a485c9f690a31106499446d87491c12186494890710a4a502c2e085bf1f42427c1bc876709a2094c867873d1fde426431f858689af079c0f0908b265a3e820e7c2eb2126125c7468293005a01643a4858909ae149429d9071211656fc7f788731f4201340ba81cf0c324c5494883af126e481c445822730763c3c4b384d92d9206620e7c2eb2126125c7468293005a135c29290710a76422cadf8fef0b1221cc7d0817500b2382444688833076026c787925712ce4b040e7849123b522361759093092e3a3426b852520e216244e0487385d6424c24b8e8d0526422c02c984089af0bac84984971d1a0a4c2c48749168a053c26b8f0e8b2f38b485145898e92140428b907124b2422a24bc06902ba0b347bb42eba8723c3c024815b05d63a34034849709e61454057908b05924c14aa8904e892f01a40ad8049052a1d8439c878d13022704838852701590baea1c8f0f02b602fc0fb909900920a543b087390222381c7048059005a14647ba95cb30ba413c4c18981130a0c3490b88db11120214129827501360b8c17582e706b211f441188a710e622342c48597120a245c71483c1092e41c40d181dd036201d4116908b0946148ca108d8ca873044470395771d1a016428c814f1e4350e4790557780d2057402195770a7a422c4be92f6aaef010c05795658592413c41b908b2abb4c14aa8c8332145544e2d89070a9b717047b654b991824262a45c5af20fd51f62d7909e9c5738ac84c54198c72422a96fc75b051e142ca0a898323f21cdc74a93f7005e409415f8e8ca3eb0a8c74640018ada1e7c3ad87371c26000496f892e9c271e7c3dcc927131a1ee21ced443213e413c159829f204a01047229099282214f42a1906120fe15b441990a328d243341ce838d1f425adc01c82e3194e47d47095411906e422a9f8c06d008243aa423d08b051e382441b8831214e413c85180b5204a0a5481d884727671e1425693b31eda510c84f906109e641c42a4935b02ce24bca08921705c62b841b78428a76705741918352a75b057499e88371062429c82790a3095a02d41aa8353204a0b8c19193899c3640ec32c88d124ca4a4299ec2c925ef20dc82752a996162314787929dabf23e82944c07100ea3f8a92bc1e303ba3e84afc8feea4671ad40c88612a3c311c4be6467d8d525084376867ca3a7003400481cea3731dbcaf551a98ae21cf412896150f79427618a91e125ee523a843d51723e64cfa83dd393274141b620482e4a0bb115c48a8917235622ec37581d9040d400e3e88326942f1a7c50b4f6b8d8255da102c6b504093c2e28298969ca30a8cc234e138e666062701c50b2ded38061fb92a8949711bc52547ef84861fba6f0c03f1ffd312671795d69493122452442bb8a8e0aea15bc2b730dd2c1e166987295d313fcc2b4ae18e86606a56ec37d304d2b3e0788c4895835ba4b1747fd80b2522a218c4310ff92a760fd9680830f00e40c34a7d88ca544a1eec1fd07b9297e36c929c948311dcaae4a25abde5f82225c46928310d962258364937f0c0cbe347f386465b72216c29d1bc10dce1219288864f15742f295e086330dac3f9430f8bae3392081c47123ae1f3408193b328d257b2174c7e329710b96c6386e484670dcc483416f8d7a620c1d6958080331ca4391929300320a3c78091a88033041c8508fa905ca3a240b08f0b02ce41ec18c815d1ed602e411e90210066289402f8acf1482380400c8473087608cc121830f064e210c84e842d05d22b0424e8907122e2b741ba88bb11aa235c44880e10d6a081c0c0816f075626fc43a442d80662b82193c23d14be2a5218cc7290e360c9a172d0a1047a408456781071f52289400c843b0e521c8c38d800f003a0a4c18c8a7d1582032c8f28107144a08f481090a11f520c64149830f1482380423982e4863308f4810802d144a0a4c8508acf020e3ea400c87290e363dac0af815b20f63c2c18c80bb064f15a42b887cf212d0c660838f6b02b647941938a4111ea42847d48e0113a611cc18c8a9d05cb10b4507890681770b9405d8ae1a4ae4982216ca252142)))) (q (q (ReplayFast.packedGroup 6 0x493402b81d502da0ebc6e7402b8062424c015804f8ebe3754838402b884200c48498fa11c12161c81d82b10ffa3a342cb802b204a013c3ab90e91c7243ac80f826520e201cc03b8f0f05f2141c7b68fef29c205240ea87068b2f10842c3903b05621ff4746803121261ce415085a51e1e165c9a8909f11521f7c291853520e241fc02d8be8915300c4849842105621ff474682a11f42371428c88ab20fe485c2c88e2d2b6a428a3efc58720760ac421087fd1d1a165c9a8909f0062424c15085a51e1e230484c879f0e723e8401b823514da61a44c1921712f638b412987df21460dbcb0945978062424c1508fa1006e1084039807b00ee3db48388fef0a0e1e5cad1907f110a14d490b91bd0b2d1ff6021853d21b516962c3903b056210847d085a521464c1474687fd1e4e568c9dd8fef1eda3d5456947fd8062424c7d08dc50a3222ac83f92171b6516962c3903b056200c48498fa11c5a234445487fd1b8a3a3402185a49b8b13cc158850720e24f1c9c1929f2b163fba3fecfa11c5a235c44482350b0e40ec7158e8d2b46429c7f784ad2779161e01890931f4208dc2c39025052a38a47158e8d00b21ff40248f0f1b8a428c71688d111ae2224c1d93bb20fe3db44e095129b8b1ff40248f0f046e161c812803121260a547148e2b1d1a01642108fa11c123c9cc1d95a320fe37147f74f27910a485c1288f19a13225d642190a68ffb08dc2c390250062424c14a8e291c563a3402c8fa1006e10847038f191e1e25d4851875326fe148c29a907120fe4f8c3cb87fd307525d602c803121260a547d084211c5a234446b8889307641fc29a89750b113c6611b8587204a00c484982951c5238ac74687391f423c648518e2d242e260c3c64f198062424c14a8fa1006e10843a984d926fe1644291907f20e238c617587971ed938ae7d080370842010c29e930505924fac9ed80b1158629b48518f6d1fde014c7878e2d017249a2714c587204a00c484989031d1a010c16485a4920713cc0189093052a09ac02c85070a3241c483f8975009216bc7878db311a2236c48182729b6710841288e2a92eb36cc84c897505da261e7938f0e92eb00c484982951f4200dc135808511a2236c13985af120716c44e54587b06e161a2d2c4f301626134037907f09fe41c22c3c757084200c48498587053649cc7464587809e1d5c15e82651c12099cb0684a3203e3c3ca1d90a3084200c48498fa10b0e3a3429e8ce48b0f1cd42c38987290d161e0ea8427079e3fba210c0312126422c4ba904f120600c4849842120e225d48278dd52116161c7468fa100561ce41508e29207601642d288851106485c46d825304ea0dbc1d78423095a429a714c0312126161c74682a10e7210848388975209e37547d0908b03c6146c01593c705623fbc5d290e700ae14841918e11aaf250d26eac7610eb640ec84f807b157f0ac49a849758062504484944219f42422c2c38e8d0062424c28d805b0842413c151892d925a614a210c03121263e8484585871d1a1084481d025009e50ec26b442187e2016c3af84db03c6146c0158e070e720a8404d88851106429c90b9265095a094c2718e1506de3f8c481903b05620f4c2104587a11600c48498fa112ea409455f858720e220dc82790a7059237542568933126e22b44728e111fde4ef4213903b075e0a549974e1180ca187c98e93aa9bab00c4849875f008638547f792fd1ffe14e40ae8d8da0fe2ba47b64587a11600c42c39092957f010c018909309e6140c28a907120fe01bc0b3933d015d25d6018909321164bdc05a84d692cf4a5481d4587a7de135e41890a2839f14642d8907e812b141c55f407d8b0e3c3a018c1cf0e923e8403e853b0062025474690c3285902567d081cf00fa00c483f8f6d012a135ca18930a8e0f437484f44d78e92496204ac14d0056015414782cb05820ad482790252076135c1bc8095110a1c3c90b8fef04a64bd438390710f2f140478c40318a763db44ce95e31e1e413c0188b071d1a135c3cb828f05820ad4812837912cd1e5e4ce8f0f0e924f9c3cb934d0eea427c838903b052e427203ec1cf1eda1d247d0908b00fa3a3486180430a7e0b344ba9071213e12cc030876511c2267471881671e1e40ec0578031017208dc0358fef1fc605b47fd48e1a1861d2429f942c80fb422c0e78f6d1f4201fc02a802b03c601f4470828f05960b0415a904f204a0de44b3907f2af2145c04b88a7110a41c490b852504a62c8439e94b902d1259e81d8f6d00aa2674787986d110a220c90b88db049a094c12882e30e0e426413995a7139523867b6874911c2267429b8797269a3c3c84f90710a0a437a470cf6d00fe41fcabc8517114e4d3483848a780aa025c4419265252a437481d9321213d01f67d0908b03c600ac0e78f6d00aa01fc004807d1fde01e403b9071207614143b688a711c255e49a348e18e92267429b87971e1e437c84f48a78a0a00ac02a828f05960b049da8f19209e4094442907f242e2674708941f1e1e0bb484c407d9f42422c0f1802b039e3db402a807f034601f414782cb056a413c81d870f2b060254787899d2af101f603f908b0b7e4094446903b00fa0a4c3b98525174a4f9c28b907e911b3db402a807f0eea01ec9f390711fc655e428293908b7f01fc8458f6d2c463c3c0a485b500fa) (q (ReplayFast.packedGroup 6 0x428c1cd8424851b427c1ce8be8845b0044abb8e8c834f05cc0088e8d006214e483f853d211613cc02990710ebe00ac70a8ae91fde3db40ae8de082e70044ab28e8c80fb00ac03e90a32b7255041d0919f033501f601880111d1a14f4210405380223a3486185270062424a008c053212601f481280110b6a41c2008c02b00a6424c03e9025280e413c704804d034e3fbc8df903b052e016411b932d2116079c11e81811c0e12cc282822d1eda57e40088f0f016e00a4a43886f135e525444288830c36223c46d932f07660ec40b9942728c614dc2b4907f029e0384071845d05a610e2116c07d204a014c8498e09005601340d38fef237e40ec3b6932d21161414a03904f052e268484f876f0582588c9f38f0f20fe00a43cb41a78056014c849932d211601f48129407209e079c70481a3034e41c44cf903b1d5a0abc03985be834f00ac0299093265a01f481294072116413c292940b013b20d4851407d8056014c8498749009a01f4a04907080fb00b4015805321264cb4845807f0a0a01f41478293053a40ec82793670eea3d8c7b693e71fde55e40ee888d114d01f6015805321264cb4845850500b6136c016807d1fde3f8c0ee984280fb027481d802b00a6424c996908b0a0a00b403f8f6300ee413c0f3807d2146502c29b93671eda55e4453409d8056014c8498749009a027483f853726fd0276016802b00a6424c996908b2b7e1db47f787971eda01c4439407d8e8200b4ac9837b053a51ca029c02b0062014cadc90a300fa14d4210407d80a641fc15594632049014e0d3903b00a641c401884f300fe00ac265828d20fe0aac812807d045a01cc03b904f1eda55e47f78ae924ea0272155c1a72076014c838875f054200b43cb8f6d00e601f2146c58d0b22069c81d802b009a01f400a89ad0331069e01881a709960a3401582b70556409215bc2b71112261414d8761006213ccc3441a7853600c401595b9214620c484585230a6a518c838907f034e409215bc059053600c4279807f00560e4c812802d1602026c1758535211607747f782b702ea01342c8858d135a043a175d07f05d655e21c9c28d00561d5c155c2bd28090a3614d803109e600ac8278f75204a0aac1468f0f06025504aa842ab8056220c46d8f7110663fbc85181752b7255048cf95a4851b00a402c84f330765654146405380f6014a146d07f0a6a422a116c2ab280901f6015804d1c1201f415182a1209e43ac812407d80a641c43af823f006213cc0158e0900fa427c3bd832526a22afc154904f204a20dc016908b0a6a41fc3cb8f6d0726051c0a78f0f2bf208b414692b4872700b4ac2407d80a641c43af807f006213cc3c2802b009a382403e908b0aa220dc82782b121d640941c98f0f09ae3fbc0ee8e1524ea2e7a26bc23f005601340ba950b07a60a14186813730723db21c9c07d211600ac2c882b7ab72135a0e7d35b1ed901f602d80310a6a41fc5f493e30e6601f2029c23f006213cc0158e090a461484845907f00a6427c3ad8e39204a0a840169869130a2224c358f6d0646439c158904f03ce619ca438fef2bf23c3a029c053157e413a029c0310a465042018c02b2816428c4198587209e014c01882b1207500c6827802b2816428c210805305923a3402c8761039e00c4015804d1c1248f4a6a909907260adc2c885810b1a05e40ba8f0f0cfa3fbc1288d1920e2048c46841cf80a600ac70482c91d1a146c2838519211641c483f82b7247a05e42c0858d0cf9014e0158e0900a63a340e7903b0b2e146c2838519211641c483f9683253e18ac2d885af0b2a48f22cbc1cf207608fc018802b2816428c0268597247a4dfca6a87130e2a1a1435c87ff27f233122cbc02b2816108485141cf8056502c85181cf084320c484541cf839e014c746802b009a382491e937f0e261084283851920e241fca1284f0884300ac02694d5213248f40298e8d00b21d840188e09174a0e4c15b85910b0216340bc8f0f0cfa094483888d1024605d47f743939d1a01643b0802d006200aca0590a30e6a41fc1758e10839f014c74680310056013400a81cf20e201d491482b7247a06641c9907f2af25e2c5a142b7809a48a491e8199072616442c68216839f005402c8761005a00c4015940b21461cd42838ba5034e41fc0e78f6d00e23fbc09188d128fe48a20e7c9a1213e073c5a28149130d073e0a3816525023c3c17182ed2b4e42620d3c761005a38c2029c235006200ac02682b725fa4e7481d8fef00a601a403780b31eda41c4259984d02c241fc78784ff15d202e40198ba5125e069c992403180560a3c210904f0062409415082951d1a0adc81d40318eae5012015c031212600ac8278597039e108614f8586839f00ac8278031212655442cb81cf20e200ac82784210062424c7d093051d1a509c283985311a640922cbc1cf20e200ac82784210062424c7d084f30a7a3a34151805b1259073e2108523039e161ea139024839f1084015904f0062424c0e7955d1d19073e2c3802b209e00c484981cf2076240c7ba41cf8056413c7d0807f0062424c92688d711120a7c21085231c125104b41929f1fde18acc3394c7039e051cabc85af0b4e60cc2ca85f48b0f00ac82784210062424c7d08e090ebe1d843ad90712076427c2918e3928824a7ca218325204a3fbc30c8e8d23fa) (ReplayFast.packedGroup 6 0xc1c1a74173802241843a18745213242d42b68e128253422c04b904f005640ec07190252bc641fc165801120c20f2c84c879b216a14bc2c4892281c7025c827908b0e960b1492c9071012e413c015903b00b2004483096232bc63c3c83f814f12890386853860d016f210c8514097805640ec02c801120c200bc14b80b7012e238c44489352b2a026c84581db1fde4bd409340b7816e4094008906109e613ec83887732bd5025e015903b052e01640089061005e025c491892b1116565404d908b03b63fbc97a8588812f025c83880b7204a00ac81d829700b20044830802f00fe03847b680f50b5e41fcabc809901c63fbc4b9870f09923e842b682c11b764262071c01120c2025c83880b7204a4bd484586092146038c08fc60b1f41038e160946881c3025c83880b7204a00ac81d8297002241842e0909f0ece433c7f782c12c464bd4787908b0e76182c84c8dbb1f41025e05b9025047a00ac81d829700b20044830802f12be523c9978fef061a0ebc07089371116565404b809921163e840a3804b02ea038c93f945e81c702dc812802b20760a5c02c807f2af203d42a091b881c300ac4b340b7805640ec14b8059002241840178743016e23147d080e1110a220c8fc921724ca386c12993ed05c60dc41bb80e320fe047c2d88127a52a41c208fd0a30e8e0b8c008906127ee15a493288db005640ec3a182370962381c7b680f5013e426417387b50b5e41c43b6948f252225e418985f912221f9a07ad03b213e272c99840e3802241849fb8569005640ec02c802f161642d47879099008a4e3c7a3909f25de3db2070c02b207601640089061016e23147d0829707e200bc03f959530ce02648458fef02ea4bd483880e120fe55e4954800f039638dc30c892f25210386015903b002241843a18541217a094c9f6836f214655bca0140b7805640ec14b80590022418401784f309f614442869071211641fc3b992f50b623fbca0183b521464fb446888db04de16bc4e5402b856a00aa04bc4fb30a500ae008906100563e840718e8d012e40949b38f6d00aa02dc827938d1189025e04b80e31d1a4d9cb118f6d02923c3a04bc0e101ea038c746801120c200ac7d080390eea4d9c7b68055012e221490b8173209e047ca429024823f0a746ee4097a71a025a070c02b1f42004483080e31d1a41fc286811f016e413c216902501ea00e49b396231eda3c3c02a80b90ade025c44291f9111e1324070870b030d047e9b39578816f0044830802b1f42183405b40f581c63a340158fa103c207548278f631fdd038e008906100563e8401c8e09058e01b48129589061a047c78793671eda02e4583907f0ade052ca21909f024e038c17690992a2a13cc29980f520e1049e2b78743112622444c789270f7a4c3c84c84f32a29047e01e801120c201b40158fa10c16422c2a380b080fb182c8454053a886427a015c775047e3824015861900a63a3415d806d2d6200fca19908b2b12123c7f181751bc257041ec8025024e46cc16d869f089e0324106810e80a701f483f801120c2382403f802f0a1a047c7f7805700a64094a038ead28d2413c03990a303b655e439f8097110a47e4264856d0ade426470c8f0e80a701f4029411f80fa41fc3ba823f1c1205d47b180772c8a413c756830d02524094116907125ea422c0f3811f00224184286802f00aa0534b16809b1e1e220c022889527320092116ce0900ee3ab48128f63209e1dd4b22812902ea0044830807d20fe1434017807f047e016cb1692a91e1e55e402280991c6e221203ec775002241843cd85412116182491790a2805700ac03e81738022418495c8172834f1824851407d80224184015807d1d1a0aec0b9d08b0c1202de15c90a280fb00aca03902500a7047c83f814d0022418428680530ada258cb91402b8f3600ac746904f1c1201f4838852f0a5601ec873908b1d5a04a481293670022418430490a31d1a41fcabc941d110a47e485a8f1880fb13cc008906100563a34017904f0eea136c02d807d30025624b2282871eda3fbcab681db016e55e49c840b78a8219345e18b97023217a4592407da6ce413c0158e8d025213cc05b807c8253382414e90250096431c93783210716471205bc02b1d1a016c279904f002241842a0908b09be24dc44586092b26428ca34902480fb3a3402d801120c200bcabc938b013100ae11f806d007e5624186802b304a05d46f084f30a6600940a3812920e202dc7b6806126f2137a015c06d2b121dd4b58848f1c120b1c8128fef21920fa401584f30a8a14cc83f907100ca01f208fd3671ed901f6008906109be24bc8fc972300a725a484c402b807e08fc03687752d620da401284492b12123c704944b2306535a008c02b21260044746853f00a6125cc2688e080a700ac849801100630b34746402b80a641c40088e8d005600c4279807d204a05cc0d38931113208b47b68061055601ac6f08ce1028e3c3c05c811f043657049038619075e0a3481d829526290a3602990710ebe00c4279822d1eda0044746817300560aac6f081470a7241fc035807d204a338478780b926f60c3403087392886589c14642ab80223a34018853900a608b415590ad20750aae02980111d1a00c429e908b1fc63fbc0d3893711ca05cc03e902509e641c401582951ee24c54418904f075e))) (q (ReplayFast.packedGroup 6 0x114ad68fa0806300c4746801120c200ac8498737006a47e40709071016e038c07a90a3012e426439d8f0f023e1e344c28889030e413c41b8e512116429c7f786f90cf5061e0709071016e038c00890610056424c39b80311d1a03d4851803523f2025c84c873b1e1e047c3c689851112260446d8ce5005e36f42b49217030e409470d825305c60dbc0b282b10bea40ec53e8ae6830f004483080311d1a03d4851803523f2025c84c873b1e1e047c15e8ce4823f00ac849828f05460a84827825f2049025e04b80f5816e004483086092116429c37c868481c700ac849875b28f902de85380311d1a0044830802b212600bc01a91f91b7a41fc2b78f0f194e426407185690e6e03d484f875b0f1a2614444986b1eda02dcc1f9024816f485c00890610056424c39b82530ffe02da071c02b21260a3c07140f5802241840188e8d005e00d48fc802b212641fc653909901c241c439b8e090b82210c7b6957921460154419860d0ffe413c7d08d65009e212c1cb943525f62a6a070c02b2126004483080311d1a1d7c070903b05360f1484594150ebe260493284e30c321a02070c02b2126004483080311d1a00bc01a91f91b7a15a407a904f161a20cc84590a3214e210c84c984520fe1be439d80e10be903d60188e8d00b600ac849801120c200bc01a91f91b7a1cdc158811f213e061c83f8be90ade329c07a4187823e427c158802b21261d7c008906100623a34017803523f236f42b49217030e069c787820d30e24e7ca358f6d23ca3fbcc1c90df061a075414497651f4108360159093002241841718303204a0a8470d41a78562059418385f530e20d54bb1934f083229f20c3c01120c200d48fc90990f3e1cec787802b212600c4746801120c200d439b84b119ca2bc4150897b204a1fdc12f90a2823f0ac40188e8d00b600ac849801120c200bc01a91f91b7a15a490b8e090ef63c4c55f8325050e3db40098009078e0f349dc89371116047c83f818721321cec7878165060a04220c3c01120c200bc01590930e6e38243d28e2123ee409485182a1156d047e0089061005e00ac849856f194e61ac07acf0f2132038e1508db1204903860b28f0e806b00c4746802b21260044830892f132600d414782a305360a843c3904f207640940708e0921ce4bec186832505fe0e4484f94fd0fae1e7c84c405780b2015c81d93c71fdd0386ac89070809f00ac0279092806b260c442801120c200ac84987370f1a1d7c3ad9071213e004483080311d1a00bc01590930b823db4c35948a80630044830802b212600c481d9443213e038ca2c8f0f006a536484c82b300da4e740708fa081c7038c8388031207600ac849801120c20a3c08f9025053e413ca2c8f0f27d6613407a411f81c641c4018903b055a0104008906128b2265c0b38f0f01eb3db4c2d907e81c700c481d929f2d0601b411f801120c20acca2c90e702760274845811f007e609401281790c950276a2c82b321ce04ec190830d27060ebc3c093f31eda4a7c30c806d047e00ac8498c0d0c723e847f7816d00ba0274827958703ae0da40db80251156010490b924d20490276a2c8f0f017200448308035096238249f8931f204a051c11a8870806300c48128041013a0a3c071907100de02c2071c01120c200c4812802b21260274722909901c63c3c39d892324ca0a64827931f27d6059c6c640e38056424c04e82991586413a04ec031204a0274057ce452131027601890250056424c3b0801120c21cdc3c6898323f21cec787809d20e20afc0b090ba813b0044830802b21261d847be40318056424c3b0801120c20a5401889832829025e4ba90a2806300c4838806f0022418401d802b21260a5470491f9242e36f4042856905c6025c4c088db013a4264c3884f101c641fc2ef8f0f007a0584084810b015e030ca9c820f267a508484540e384d616bc2d88f6d00be03d204ec02b21260a5400890610e6e00ec90b8253010a47e46de8761046e01fc2588ca7234a15cc3fd907f0bf60d743f38167114a055c5b740978056424c3b08011282a418203ec01120c200ac84982950ec22912018c01120c200ec0159093052a1cdc01882c9209e01f44978937242e239412983f9265d01f6015909300ce4ee2018c067002241840159093006241fc0b393b900760a544978937242e2394042948f05c60c341a74031802241840159093052a383a015c01120c200ac81d80971d1a00c4071809d204a01f47d08187273a02ccc26806f02c241fc8388f0f252a4c6c9874187805640ec04e9025012e3a340718031002241842a2853320fe41c494a892f124a47e484c93f7261e15a478781611f5501f6008906100fa00c404b8e8d02e7151c3cd4129872a427a04ec0971d1a0274845854700621e6a04ec1291f42501c04e41298022182c830409da09e00c4a34809c81c7038c018c0970061038e27980971d1a004483080e320e213d4583907e81c7004483080971d1a01bc3b9939d25f23e8430690a2812f00448308097209e038c288850d2116578c83f40e381c6004483081290e8e069a094c01120c2038c0d38097209e04a4165934b0e3e1e52094c0e30022047c83040e3812e413c015903b00b20044830802f2116038c81282930596578c83f8b0b1e1e04a484f92ef1eda056c0b9925920e2379c492830d2132) (q (ReplayFast.packedGroup 6 0x24543a080bb120e0dd412988d71112565c58041e1820e05bc0e785e502424e5a0e7c0fb149505be4e9816e83972b8c0718a2923a22a520b7c187039e072c09081e123c229dc39187291c5e4a4c23881070e3608fc396823d003a219c2f58e9d02de54e40ad934b0b8e0b44297940283c3061c0e78ae3141e2b8c514847b093a245c45d8a952afe2bf20e7c1cb020e1ca4391823f0482090c11e8fa906760d14b25846f14c60c2c0ad87dd1471072e08387290e361f3c0cbc34514ed048608387290e3604840cb87cf068a073a0cbc10702c205740b38187028e1ca4391823f032e1a84931936b1bde372c6e0986300be02e46fe87610fba0c349c341978242041c0b0815d02ce072c0cb86bf24a9072e39487230b8e4a4c42591da832f1c6c3274121820e05840ae81670e3604849ef859f0c9e471a090c10702c205740b38241047a048422084a92bb20c2c6e38dc11bfe2a1a090c10702c205740b387290e461c6c007802123ca072c8ed92930b8e193c0e782c9032e066409041cf830e29da0cbc10702c247940b3800f00420b340cb41cb820e05848f28167030e1ca4391871b001e11ac53b833f01520b3426a87dd001e00840cbc19713c63ba20c3c9d3039e041c0e5815d02ce0a3c11f823d030e1a6c35084410d4e4d945b585c910b24e046fe4187851e061c08381cb039e0584391871b0e5a090c0f0834d23ca0834145884d1096551c3ca823f047a29c44fe841301c1083ebe88f0920b50836083815d051e059c39487232526219c2e3800f002e4dcc29880b083c3041c12082431f52592a0e7c187095a041c0e5815d02ce0a3c3948723001e005c43386bb075a02c4214853108d612a42e3929323b5072e11f823d1e0e2a6a0d3d6c121e643141498eb0830f0a3c11f823d1e02409c094d095052a40f2093c2912209047e89590f3052a431207aca7b23a22a8a071c47708f228d2070ca7f142a037c56c40b795125944859829b21d902d60a682a4815f1d84af4409d901e000204bc80d000101f688691290a16447202ec1a32e4d015e4b594f880a7528c8d089cc809f3dbc5458f10806b1afc42c40318cf24b92015c3df07b2113a009c56f09ea4fdc98d89608023017405c887080030044830802b2126000427984f90a16144c287907120fe3a348458013013a387c55d40138056424c00890610002144c746850b20fe13e483880131c3e4092009c013209e0004279801120c200ac849850b20fe13e483880e30a263a34037850f211602740b3903b270a02b47d0800d249a234446d90cf1fde18e42d89328802700ac849801120c200042898e8d0a1641fc2798aac80030044830802b2126004c746807d20fe00d48278001110a47e4c229099214e210caa84001806a413c0158011002600c403e854d20fe4184746802f0002424c39b986b1ca23db47f7804f00b240ec11f87810646591402982a9213e40943ad92df0ade1e3478789832bf2485c9268fa0809f00ac0188011002601f42a685531d1a00d48279061212639447f78639005e000483f986b1eda026cc1d81e11e1e072c94e4035805600c4008801300fa153483f90611d1a00bc0009093009e015c04b8983130a47e44448dbd308a177c04c856921323c3c01a9578812f00ac008804f20c20004a0a909280fb004c746800100620044830802b2126179c03e888311b64994c2a90710a5216bc2d884e72116427c7b693e9207620dc3338659209e0ac4675407d80263a3400080310056424c008906100fa14a42d884e709d6422c7b680550c16514c7d081dd28023fba03ec01120c2004c74680010056424c838805b1f49014e02a94da8027000400890610056424c39b8013213201f483f856d00a61e3474a8eeb1302009c01c803b1e1e236c7d0902502c20c0415f8ffd1bc20e5c7f7904f1ee2025a029c02b21261d843ad8053207501f600080310056424c00890610a86059c296908b20e24cf441b8831209e428c85384ad016a0d5481282e327664e22009ce45204a004c84f9443207601f40159093006225d48518831211614c40934013802241847229025000200ac84987370eb61e344c09265002641fc7758f0f007a05847928f6d158e025e7fa903a80270004018802b2126004483085430a5a422c83893ad039d00060009099002602bc7464013802640ec147802b2126382415182a1209e025c81240af80024264009903b00620a3c01590930022418403680af204a0a7c82788470a62150c838907f12fe3c3c987985b12463db493283232772589c0328fee815f000405740138056424c14d82951d1a39148124001851e00c400890610056424c000903b05360a5414c8e8d204a413c4238041016a14c42a1897d214641c483f8f6d30b63c3c18092db0c1a0e5c7d0400180620044830802b2126004c81282a11d1a211ca2185310a86427c838800120fd004e01880b7051e0044830802b21261cdc704801326a2427c3cf90eb008e3c3c39d85730f7102de0159093209e0e748fa4013851e00ac849801120c23824009800900e601b403d8f6d1d1a41c4151904f21d202dc18082f91e1e5384094873a816f43a41308265070a1c4c38a9211050e0b849f040978ea20c0c7108263001600241c883851362484438e82e127c20a1201ac01120c200ac849873700ae60fc7a39453204a) (ReplayFast.packedGroup 6 0x4e840a19451057a1f6c90d97e48cf7620c575464f88763a7212fc46d233a03ac10a80fd04bd1146327851f08a2193c2b48421096254e491e90568c9f10843358af28c370e84a33451d896212cc047851c8a3f147c51546158346086205dc3af0175163640f80008a53023c45a445188a2297421086810ca612c425995710b1a414c31b85288b1b15a421084d10e2e1c4c40e85298002203c567851f8b1a280a228c6d103e611ec32984b1096e12d428f86bd0d66242448a894b0c22060410a84510939147e359851f0da207cc25b84b512120e8448a894b136e557c32984b1096e276c30788290971147e36881f3096e12d428f8a2b0d6e242448a852a8a3f108436881f308f6194c25884b7096612d430a86b312120e8429489151272252c4db85a32abe2ad43078611104a075428f46158d661b4425a84b703e624244a586bd0ca612c48db460b8086182603780ac8bf71ecc2efc7f523c112ee2ba84bb0c1d1776329858c8b7f061c34045b5831a22d22d2c6bb0061165e35e846d233a099410a442188421aecc04453388f61622210c5330ca619e4210847b0b1216344fb45958ffe58fa2c6c4b1096e1ad40c598792d2d02ee40f80ba884314cc23d86790ca610842c48a5114463124248881f013a2b122c4c4b709662034a6586cd2e71161e1d089590c4d14fea66966a8a731b5c35e87008a67179c572852d8d76219497143df8da2121c1ef92968a57105425c44218d761082294c1f3096e12d434988cf0441149621c8111044652dc466880713765d2c2f3852189ce4d24b6544e38d9e5fa41efc663119247c41ef44d78d72277a24bc6b9240910e627394aa88431084c04442d88720e5a210c6530cf210844fb86cf096e12cc40684390c49108633c842d129a108432986cf07be10e68f889b93009108635d84210d661ad457b8a2308722b6c8cf8a8d0897634c220d4f1122910b633c8653122e256421686ab0d0e0f7c35a8a2308724cdc56d443989622194a8891ed1b9a418a216c6790da2256432981f3096e12d41ef890d0843194c25884b70c2206040c5953914450f7e25b84b3035e189a1e3c08d081607b21e2c45f25190f0630a86890c2d0eee37495612ae509c623d82d308aa09c21dac3b522a213ec8b543b58a26141c89e43b3858e47cc44e43b1a9623d5c1e043a1896a12dc47d439d8bc649121cbc6890d0e203431243958f8a03d21c9c94914210e465838e8287170ffc20283f917950e1681f904709f24102107c6bb10b103261208f730191003e107800e86ef0a4494c4375808614fca174371808a59e40cc435d8dae0c86112857e86271db46668b9e85ff1b742ae86c103420bae0fc8a9f0d510b9e2318ad0858f1abc4e242c588e25eda15ec5e325a90aeeb4f8d62857311b410b42b78daa178c9e642af80ce271c94a42ad9f220aae155818d03222e02155cc3703162f32146c7a52ecd0a1e034816284e70564b714003800641ea132c0032bf1098e001877884c3000cad9425f80064b42121c0032c6d090600189f881d3000c074423f8006112a11ec00327f108b600193ce844b000c9c9420d80064c320f7c00325e1078600192c6839f000c52f41cb80062a7209ec00302790686001927e826f000c09b4197800648e20c3c003239d05be00191cc8243000c8c0410d80062592083c003034103d6001872e804b000c01240e380c64cd2070c69110a102ee408800080ab19d4924401d848e0e0a00cc4692f15005ec578854801f3c2477f40038006061c11f8241047a274c00e8df10586005c0078a6914e60d345308a0d141e1ac48ff902708f628bc24e8915258646ac8d393610776123c533400f8006041c3948723047e0cfc81e800f00aa3dba007c003020e00742f290811c1608f4813823f207a1afc0c38147022205740ad8e8f2a8e3c4492a8059001e414416590950a323c82007c23f1d1e08f481383f105a2003c42a90a508d60dec55e400f9c1a1c6c007884f23b600649f1940920e50156b5c83151555008607c86c10dba04ccafa401d847e000c81e8e0d13a6061c08380170042476c2398019003a04cc2498f6f15c628a418a80f5068a298a00ec107032e38348ed8019002e08f481387290e461c6c007872d003a1f3c086909b10ae3c4435586bb01c20bb48d48a8f141e60b451840218006005c11e902713a6061c08387290e36003c00e843b08de49f43e7810d21363c4453b82ed067e072c543401788e20892001c9d302de157408385e50ad204840c381470e521c8c11f80170176056c01092931d5213cc00c81ef000639e4730876700be0c5413980e311bd000e2798569047e08f400190111ebe00b402a81cf0131000e27981e11eba4bbc00195cc83c313cc2b481e083df08fc11e90191d023d948178b0100be1d9c18a9286804305bc08380bb02b615742f28121030e051c38d800f03de476c425836726fe008439693590c0a4a3c9af41ef8ad21c6c11f800f047a37bc6f68df91b5e07bc50e937f1be907be279823f047a37bc6f68df91b5e078658081cf910e038e49e85dc81772b8c391872901764a4c223810702de1afcaa385e52976219a05dc10703c20cfc0b786bf2a8e210c42585e524aa073c2b48121030e38bc8ed8a0f03f636bc07180171b8607bc08381470e3608fc007823d093a37047028def1bda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f4a98490b8ffe0634a79490396e65aec485890317ea36640f58d6b18ba32c4203890f88f24352481c90b2d76366c4818b72921747fc485490d8d621abc62b490b8e32366cb5d8b731aa6317c32b8da8921362c45b949058f961f1c07a490398be1fdc65948fb8ffe06348d748e3901e35d2470c80f1b110fe61ac83f9071d237e4078cd08413116c10448d3abfe46ac4b586cb1c91233e35884570d92199c92448ab903e22ac00048a78216229c78848c981fe47ba462c55b1125230e43a88929183203c68648ab901e60d2454c80f1b01229e45380d901ae3082453cd1f01aa315a440c6cb110257fa452c18d03d122560598e90813b02745ec4397899623ba12fc6bd04bd00461cb80108ff30e5c3fc4007872e001a43bc39710ed21a61cb886891270e5c4874711872e1c4243ac39710e921b61cb886c912311e423b8c86911f3de4a6a9202911b19bc919400f801e5f422bbc0d70ba619b42bb4889a9e222e2443c08f2ea121f6059879b2cd121ce43e95d290e3519491e93a490df418c42ec6f920ad21462b2970080ab1b2402a484f8d921ef2426c6753189211e2ea8da88ffb35b4a8b8c5e8ff70ff4b084393adf20e4c48e47f794a6290a02ac47b00a91fae25690128fcf469caaf880723565d6c0d183eb04fe3d2c1b480fe8fbf199cab447bd8cd255a23dcd575192d1ed624381f32c36046416994b7100e59ca3c6c80f192d1e1ea8f828500ee51523c0c9dd2fce29223bcc6bd1d3a0854022835d89220d7405f93ca8ec354e413291e48eb75aac92347578d7e475c2ae87cd0d521facb2c93df0ea6487400686048e770634be24737891a1b7417382c523651cae39593528e5f11dc921471b88a61c6a396c36308365972081c3370205027640f809c8e53219442e4723923a2524c17471b8cce4b62387c4451e951c2e46389b72abe5d6c383c8070346277225bc6bf0b4112d623782c309a257bc3a9885288431d4c268439788421b241cb86b1096e12d40f88667128d089616d82248d5717fc588465788ee59da1d3c4e70aba1784b5e43978cae0e5c1d3866f13f51a8636085ef03f2157436c93591ed61aa4095812f0c02009234dc0cb03022792299c48d0db614cc44d42318db6061c1184693aab65782344c7710b1319ec3ca43c188e20f049e9858913c903fe07680ff004919ee3a3874523c119ae277977c8caf199c1d3452190be218440387d10a410f06026940b29aa47821d3c42107820e9ca9c44b186f241121d3c6c9030212c425b83a68c4f1b6c28e461b920a19aa2c4cdcd23c114a622987ff0a52126a2bac6db113612348f295390a6709942bf451d8d8604cc11595f52af603940c344e3adce068225dc601037a064ca2643c1872e289c3568397144e1b2425b84b509760f045118397144e2824ab89575142510861cb8b0e874f1ab41d3861087830f041cb842113f504b6096956c897707cc4a344b38922541a21ac4911f4d0f7e406867a87830e5c1ef8421144e295421a839709621b0c2388451042a47940c08dcd006a1fd41e0894b234e529456484912d91114623886c3297e279402695b909b21d3c8f044358c320e5c258867f20ad108621a86ad0a390f0e13683c2874f253493343a1831a14ca1cbc451096212dc25d86cd072e07c435a869312960e84210865709c6186c308860f034620540c081910fea60ac51e83a7147510862288421148e60ac0d184e30cb627b21d0c4bb0d9a0e5c35a81f10742231c2108487252e27b41cb84bb0d6a07c432b851c872f1a246f8839709761b342c48451084212c425b84b52a221eccaf784b30cae2bac6f9890a89671144c0587f52a221ecc36684b1096e12cc25a860f129625444ab86931286189c0f98575034660ac526439789761a2422884b109661aac359869b1be2287ca2b980b03021fd41e0894b12ae0e5a34dc6b30d12108432986570e062864a9b8aea897712ec58445898d121a6a21ac4350b111a6e2e798da8d2712dc25a86cd1211186e25b84b30c3519ee207883a8cd726e4aaf451d896e12cc25a86cd101a256a271c6cd09c512ee344851d0da61aec25d85cf0e01147633d851d08a219ac32984b1096e1a4c4e889c30d6a062c308895511865e044e4886505851a4ea8484508d132194228467b8cf6173c22886d314561af4348467b897628ac57f84510a3a53d44ea451d88a219ac32984b10cf61a4c34d86a113e6147449d894d0d121aecc058a1f28ae1fd40c083c08d431a4c25d469b8d2619ec2108aeb09771acc228866b0ca612c425b84b52a22602c3d987f509751a4e33d842115e6174c57f46898d6a11443358653096212dc344860e8d23219438046898fea602a33dc45110ca37c2335c66b08a31144572466b8da6147a2c3c4650f8a041a28fc6bb10ca1bfa271c4b70966161a228c45109c6620c329851e8bbb1054a78968e8a53244c1e044e389c6105450144e389c619ac228919f152e54ec4ea95390302115423d8529140514ce3ff83c088a3114457f44e38842114457585dd1432138c3448653233e2a0c22a81f90d7212c4259847b0a662bb44f6841523ca54e424d8181122e25341e087f523c2162c2cc942120a5138e21086d70da6291c57684e313d91776210867b0bba27b233dc42108a219ea344c6b92a4519f60c3943c857b157435c81fb0daa) (q (ReplayFast.packedGroup 6 0x15aea27956f0d5a1b7c4e688671c1a066c7d182e30ad6426c482836b105a41441e791f68ad71ccc2b585d50e1115ae705865309e6420429a906300721324303856b0d92251a4c7c61909ba137c3b48065131d274e90b860d15ba418ca31902693a319a45cd49278dbe249a4e5c6df0d0a0ae436f871913952736211838b2ce11cbe22b872e9397066c36f95290bea41d47cb866505552726c5a80430709271e7b381491e09271620a96629387108c1c59044933f17d44cf49af862a40c24cfd52920e911b62368214932f1b2c7274211a47a519410849878716108c821473b929a1cea204c90504790e2e4c3838b0811264e0e381bf0049263e000863b1fe1102620a84091791261e1c58bd7081e355a4c2c5d51b2d26062028cca8f83230c8f242b98cce1f04356898105724d4c4bb891f136a4cdc58e42b98dbe21044c087c10d5a4d4c4bb891f3142201c361846d042a0ae40c9839b1186203c4c281f90662071c1f5827b06a5261699b8b1e93031f045b4497f88f625ac9d7897687f70fec58f490d834624324bdc36307dd25e640c88171c2d05560aa86e892eb553c70198c9226903f623d84852ff503ae07580fc92e7068430093a92ef925a6374956102ad259e8888eb109f6445a1dac3b531a103f607e818692cb00fc4f2496385b20c2a349d3070d2525569d48650928b1a74bbe49418cce4d4a49cc977123e319424f48c381d6230a496c7cb10090da61b4964a8f831f0424386df0cce1ab42cd92372162556440387d1034604449eb9307124f219c3ef490d8fa24f5a481c46d0d2e180415c821501fa0672423c06f2d891f0642387c10cce1ab49a98977123e4cdc5cd47c1a33e07e45c88c9d0d5e271433a957512de324c45987c12dce54e48f283310302064c0758c8312020094bff8c67038e09ec403841b07d51f068cf8c9d0baa1f02475d31520611f068f280cb2a72060464687ff0f8121469ec9414908f138cab886db03f21b7c361973b0c0206f411593a90ca23544420c8672a911fae203866905c904de36d8493236615fc0de8136841b0834221952c8fbf199c84647c18d5a1b7c364886729f253bc4b687b32a31138e25d96e7041a06840e18187223621421ddc4bb09c503b65b9805701a60b0c62f86df108e24340768bf70d9251c2069c03710ca36b4069805716e6317c69386c90fbd034e01b8339006e21945b980571b5a2194232893909120eec20c80d28777317c5fb8a0b1ad9034e62f86b106c6034c1dd86c919661afc3e6867f0f461fac6fd830511d5034e1b1836f0d620b8c0fd883d060a0bf417c8a05074a19fc3d18181108a421480d8f0511d61cf406980d72f6609544b688d51176263410387c108561e7c90647eb91261b9a1ddcdad0d92211c4868cb30dce317c6d4896b12da46ac8d388bb2bfe227469894a3128234e2076cc5f01ae36a202bd57b2a721b0c01b91ed03f211941dd80572a4255243a680ed2a565d04212848929224c5c9a593192ade05dc3f489b107dd1f9e36f892681db00dc02b84652e6a24e202bc3bb2a7200dc5b9886501da015c5fa8ceb1a4a105c0f58f510fd635aa02bcb73108254e4361803723da21940768939125a122c0c08057108e32cc5fb8ced132a24043f388ae80af210401b86c916e61b0c8f6886501da24e44968cb300ae240a4a1c40d0fd7091c3f540578916015c3f3c4ad0fcd240e5b980ed006e1b0c8f680cb120625c44508bf72ae633b2496c0cb1b5a32cc5fb8d5319da023449640ed806e0cf401b83bb0d8647b44208b73128603b449c8489083a25146938cb31ada354c3dac4590f69251620e848903f208fc1e2827b05c24ffc392871d1035250e5b98841006e21946d686c323da032c4238cb32c06354a1ddd4c5128600dc8cf86c323da21045b98865108e0ce41dd8dac92870d0c01b493b802a00240ce492dabfe04641af43bb819633b46599603178619d41dd491383aa3efa475c5cf27be211a474c27d069d211e4238dac91273d2c4b548418d8600dc3e1c48d28ae55ec0e547a38cce19bc5fa41cb8dba4dc40e5478991d623ba0a2c28102890e4e2148f4a854f159411640379b360a9c6598479006e0e4ca7889150f122f1462f4789a33e244a3abc40703121f0a153c3931b3600dc5b982a71a4e24ec44f8c5e854f07ec36b919f0eae317c06586b531b22fda152c47b233108ce3ff8840806f366c5b98da908f625541c9894512b632cc6cd8b731286127c48a91a72abe23845fb894312b632ccbc98111093e24548d3955f100e46acbad81a32a3a1f44b2f8ced23be0a0413f826b1016202448c88b3123623a4089811703e611ec58286d50d76069404682a7054a1e2c3c4882b1b4607b42f380370b9221d42b28563112624b43d18d6d08a608ca4b0d21123bd256e2498c48928b366c1c98b731b52354c23b894512ab59dc62f49459286127c49d89152e2632ca4a1c41517ed24ee62484911273207c4708000926b1e9c2e4492d88e20d8c396822d02de08f4b1489e4925700542784529880e19bc0c68528924f199cc62492588ae28da489d6f9093e10545da49118cea1c82484c4152bb5240e16386e90cea2fba461c0fd0049092e124824b118506de0db88ad000d0e4e1c989088e7719bc39d43939222240c364847b17ee0e4c693491197c22136433884c82fb) (ReplayFast.packedGroup 6 0x4ec49a892bf28dd192636c864d0c9225141ed877f0d4a5c32424ca190bc2139c36c92af00ee4d44918869d2e7a191c3538543005520de01c84ad106e21162a185412dd520de3338391a08a40c451282970721137e18780290072173c528888b022220dc35684df0dd225ac8d595d318e120de014803914a20c3c2e784ad111616ac08884e70db21294279846103f628e42bf9571143215d40d186190cce558c0658ba9106e097447586351092211490f48eba08a23ac833488b89ce226c35684df11161ba2475c40511d5243636486e7111725ac8d591a718e2605cbad951d100e243241bc6e912de22cc25b89eb03d105fe224817f2235137e33a8a0c805320dc0148a51061e00e4256888b00d2137c13980ab2ef25e5c02181272ae2257c5189775074d28c62ea8bf313da594c6c2495fa05e5dc4821488b807212b441b802914a201a401c84612dca02acbcb803f2ae22ea460b8cd5080a5792014ca51106e137c01c84ad0052626c51485d50ce23d645f944df8db2547cab887be805300e425284ad106e0c3c528802907f632fc5d483a7233e19d43e88c170d626292014c4e70db213cc30c90651d02410c02d84df125e24dc90b88e51116614c7cb80290afe3f943df895f205d00a6171826502ea1d847818029033606641b7825d049a406241bc03911360c3c27385c726b229442308a3b106e151c501806b0c765b4cb719779095a510c9ff812706160fec52f4a0389ce12a4501483788c220dc7734a03948a290a41bc4e727f612a49ac86d9148d1efe8738f1300e64b323cec7170f3908c697f96a1046112de202840f19810c3e52880b30dbe00e418785f514a21e6c256867125ba1a1425b46718d7e1f343df44b78ce2604c741430f94a200e43cd84a5095a280c088830f2dae5e5c518904320ee3a0441b9563019629842ae87cd096d28c63cd8a3094c31e6c83b90430546134c82a8cdf20f2297e4219794946328c4a94430f8db21e6cb74857f2ae202cc14296eb061e19c4821907720ea18ec41680009407294401c80b314052976a21971a94071e6c2568ee706024b7418786df0ce2280a52ac77b27ad294e95b953894a30d0c01c4a4d8baa55d46c24a4baabe2e3218cc5ff0631291e51e85c7297e3c543b7854c948b1b6451e85c727f6194440c8f1494871b642e393fb2626194251ec4e7238d28ee36c85c70b8a4d242b194fa8633205c18c429fa5e6596c14f4a398db215fc0de81a093fb19a45c4429facf20722093c9fd024e0a64b5f4127a03a0a44819411f823e049c14c829f216528de80c8a37053e0a4487f4a37a2320a548774127824e43b251ace8f1e22053c8404a318b9e0c3c4df92dc83a307447338e7b03ca3a0a517c89b007128ae8228e83052e40c23f8c6a50fe128a68218e81052e40ba513c6ad18e2121c4cb4a25a1060a648184a23b11a419a46cc1fd11b1287e8fe92b10c992876b2d9698943347f4a8f94d1050a54bcb514a158cca2efa509c639238d28365ce888117151fc63f8844e80575bac96e90e705f200ac32849ed8baa353a493c46105f251e21fdc5d519d10db628d850f1d690ae60de836c843f27b484a4039924e0ae4333821f0d5a3c7c01c8e0d2aea0cc45b042b99e3e0b0c01c8927057247fc78f8e0d0662087c30c86ad130a1c24bd9908109e6139c4b5896d20e646ac45d8333125e24dc90b888b0fbe150c2a0853514260fec747909520c6109c506975a87f7300c5c898771939087e10f8f1f0072249c7068331066e0fea4c7c56b0279249e78f82c30072249c36f8f1f0e1213cc9839073131e24bc90b835314270dbc171828f04ae409c1278e1b0e72418c29d9094941f4bcc0874a098cce22b21fdc42720a22d041fd8b1693f313443a98a248d1b1a3433949db88ae4c2435889db123925060c3952c843f087c22b847b2482087c358894092731dcc32645cb874e0cac9ac421f8b96087c27384f30dbe0ae4504982f12d646ac01c836f05c618644fd88671c1a420483989f906620ccc4978937242e222c333908d0a6a150c2a090631d1e4254570902704ae24e421386eb141b39448284a099412139c27986df057247fc01c836f05c618644fd88672ae241cc1a9828f04ae42041999027125e485c126824f15c2009c398921d20c5282615c86672f961b7c2fa8a038d0a41d24fdc5d518b527e660495ff186527de35f823c93e752d429049ed89f241ca4f1c6c92f1d277e61a818b179524b623786970bfe2154496885693b725244a049d5aae2108c1c5905093a755c462049cd833637447d149cba0ca41dc27c850720aa010c740476580865032384c6df0e110cce26f929509ba018481e87651ede0ccc85045b98b7250824cfc7ff165524ce5988b0316b522b636f899e8e1354a4b3246078c0e1c2427c98b28e1341a42898e7e8c0f414c82c85071cf9172e78f82c28ad707f4b9b421f8dbe54a42fa8f1f210100e615c86df033600e46e888671f4500e64e584e709e60ae40cd86df0c32249c43389cd1f4641cc1d7898f125e24cc8fc88ad00723a3c02d93691fe20b0c10f403989e614f42a3854320c6425484080390baa36f210fc6df1396249c43382b905c613cc0cd8fa309ce41cc4c7892f13a6429435691f90b962734ab88653034618ec000856b212a15042a390811d1e17540a6821f195d))) (q (ReplayFast.packedGroup 6 0x4bfc23d83db0cea1c8461697a918510f6e5bd8bbb0d620f6a029c3d302664bfc36d851d07f6007c0298b8316fa203c35789e280a71ac402986c90c110fee1fd8d3f0d5e1b24373896d1176152467a957f094630aa2a4cd3f0d5e1b24373896b234e00e409992ff294634da1fdc3fb07a5118643394ef2a921d343e787250f5252321fdc13325fe1b6c28e854907f611822b3c6b11a2e365c553957e87f704cc97f86db0a3a15241fd86750d621ba44b5896d234e22ec2b395751ae5159ea51866a8a930fec5ef8baf0d5e1b24373896d117655fc5bf84a38c4e0f4a230cc4b0d5e128a1fdc03902664bfc1fd85670a92312c6b986b108c1152601c813325fe159c35784a30cce1ba44b788b30432199c01c813325fe068c0c5854887f72f7c357848507f64342335cd091881192633a8415300d18263978b7c8acf530c01c454983d2101420b8345199515060c3857e89bf11740f883591e3912feaa6823e89473104230c675084b1b2425f43fb901e2f5a1edc80f21a10f664b68bf112e10f4e014835085bf159c16f426987761822023c2690096011c4f243bb807a25921dbc6d929650e4695f8262805300e419c8028853747f414d977c86671dcc3234231aa3e08c218ec09329310a763e89660852f2cfc243831c80571224c604029805600a401c84610d5a199c14b8489298a12bc20c89cc852f00a41874291a1ce4f441e9864c805700e4256802914a20a445a490e708c21b7c50c9571005602cc03694432d5e0ccc42485c6805700a43338039095a29441488b49052e0a7401593670eea150408f402b943255c436c84a5095a118496e830305f2438c49383e1078a0f6401597970d2e433442c429da08a3a0c151829d2106406c3a59332852f1b7c3cd8685141219c496e4291805229445a486670dbe1b6401c8461095a12941488685260e211414b85470722049a14bc8452dd6626c95e853b06060be418086710e96170c9558859001e1ab43ca86a72aea1c7ca468b62852341148188291052e3a0a1c8d77900d201ac50142918166139c8228391206228ec14889290082406a118d2ff2e0e08c2199c3b714aa0a2218ec997167d0c3eaba8b64853747f4bd3411f89ce12a408f425d8cf61e4a0aad6610ef6047e27386d92cc228f49fd8f14816f1a14456402980720ce401440859daa402c0ea8fd0809f244c8024029809e00a41614071814e13342a6404f80720d0c02780710166139c034811f0052118405597792f2e00fc2469571095e10940428547160e5b2c9a48771016d021601c804f00e201a41a180ab2f2e123401484612ef212bcab8842506de09cc04240b7903a5bb4b0c4085a12a409c39c833280e3013c0888039005201c49b380852f2e0d0c7068e8f207a02dc14b8a8520a20be493784a31d2502de1fd8a26810b00e41a180710f36139c279804f26ce00a423082e3091a55c451c84af084a009c1b7825d207a41cc54290bf204d01c6027803900520d0c2308071010a4a8c7068e8f2ee60552042c04f007200a41a1846105c61234ab88a39095e547c013842504ba2a6c384909528c2409c27984e7010a42f48394071809e00e4014834308c207e403880b70b9e05560888e8f212a289c14d82a3207a4144a8f832d27c102de01c80290686013c03886d90f7e1c2418784e70a9a518c54d4071aafa55c41dd8424809f00e408f80290db20d0c23086df2e7a1a8c34c804f0f36139c2e385410c8e4ddc42a404f809e00e408f86df2e7a1a8c01486d906861184059831d09ce171c2a1977d0c8e226cb6d848907ae12ba027c039023e1b7cb9e86a70d4600a41a18461145e05542e785a700e2013c18082fb0db202dc50c93e107c200aa0aac0290b8e139c38441498eda139208fc03906864af426f814900720d0c78985c10b6e044401483db00fe02cc03480ab2ef2010c2a48653023e0fec0aa43db829217042db92bf07b5137e0a48039068617042db8111257a4afc1ed807f016625f4bcb80432ae2152432986ad149a05521edc02907b6153426c804914690f6e0148708861f0fec840414b891248b208bc117022621d20a4c03906864afc93684df02920c04b2d935107b5052601c8343257e49b40a4848d0912128c50c8039068600a482887091ede425481e8f1109ce0a640a58070829300e495f83430052118418784af1c1a3dbc788960d04ce05240208e8e861f00e41a192bf24da4c441878461061649dc01c83db91360f6a26fc02929890f6e01c83430052409c384812909ce0fec03843d99432439c1ed83d90d490c3e17c82fd05f60b6401c834300525c44187836f257e1f7493687771492426c199873321290cce17186191e22409c384803309e6139c12a907311a24994199430f85fa0b6401c802908c21f74ab78852823f069c975811e80e70decc0f402980720ce401440718d5a2432014c02900721294256830f14a2137c32480712a3e60040398db52ae20a24bcb924b0e2602ac1e2826725b901c627384ad08c221143bf807100d219ac326989b2dd61a5c9bb830310b11dfe25688450b5616dc23095b10efe626cb75830305f21d2c49387b10f2a1fbc38f92e70d2e21641c688048eff1514bbc81268c93137c18784e70dbe00a401c84a5095a294423088371432212432485430a824b7417c86a521c60f82352ca1927ae) (q (ReplayFast.packedGroup 6 0x1a4c02e41df88ae1c443ee8e331172077cba44711a32e115c3ee81e51c6519ae30487b70e220bdc33587608e231edc304884505ef0bdc383c6c90e210bde4b688bb05ee105438348458072123c3db86090dbe219c3b0896b12da25dc45d891f0e420d8c19f884518a211e424f96f90822302a422c8452afe12e468b484587e23d2a3dbc33b00711c4635787108ec31b2c3578a208e430cfc338471193a21b92335c96d117619d4ae1866b082a1b2c357847f0dca25b44bb88bb123e19ac25c97c108aa306a383c6750d921abc372896d12ee22ec48f82f708f6126c011845517f519c62149051081727bc20592d68c130d0401c42e18d960b822fed53908c607e424483c511b25cea2bdc6c9246a216a2bac5d516b1027e04f973c8a8706b420296ce865f55fc06f964c85c319a4c14415383e20cbcaa9405198e2575464040398d5a0144170854316aa27b40148cf700721b7c36486e72ace25ac61685752356469c65795d32eb6557ca8e81110346201c3e8973d02a64c1caad45438d5a014417080290a862c8c01c8667176612142bd8b832fd61cdc5ca457b8d92554cab495671172194c2e786708a87150c1708051007219d45b897eb0aea32ba2a1c05105c200a433a86c90dca25b45b888bb1a46554c62d453587b2284228ec6c9098b1b941ecc96d11765e021c6c1c513b90b860288d4f0d5a00e492d8051195e01445f980510072121436486752aea11942cd97a51b0a201c0d189dd1ad2566462d86c30c12059410b429d81b25e7a14bc4e700b907d608588a31e21055636f84c4822b1b7c334981480a3199c02840b78cea2852028c051022a1b7c05b411580a21abc01c925b022a173c2e88d490c1232aa08ac0510dbe1a1408a91e502ca41d208ac6af0072496c0aa8115178d055602886df0d0a1abc36486e512d646ac01c925b090a48dc1a3834911f60174ae990e7135d047e95f90b8822b1ba44b591a7235630cc6458849314e5d6caaf87071a6901463578039023e00a436480510b9e17545938b590cea1214372829d12da2cfc45d8575061d014602886670d5e139c36486e712d6017408a8c8a80a3199c028405da34e46ac36c95572eb60174aaf41538d921b9c4b591ab0db2555cc0b975b00bb1a8c02e41158d5e1b2437389711142047c01484e70db21b7c24297ff241a201c3b187d10fa605544408c811736296406c880912d20f640a9808101121edc08881150e225cf443b855503ea17f44a341558d921b9c4b591ab052e2cfc08889e12eb50146364811f005200e42ba889b023e00a401c85750216123435786c90dce25b449f88bb09ce119436f84852ffe483440387d102aa0c3c9078f050a8614d450d81fb25fe08a4b9e96e1037a070c2aa85630aca00942bd82e10f66113c42c8e3d28da0e34028430f966a55fc5a8415583f600a427386d90d5e5984b6592ab0d4625540e2830f241e3c0a08fc03924b617a40aa88450a3a194c390811e82ab17a401c925b09ce055428e865314761c860888721090a121c64547218ca619d4390451d8d9217a492d84e70db21abc372896b12da25bc2b388bb129a22cc5cd8c8b090a5ffc28e88070fa25b2cb3092ab0d461a9c4aa81a3121a1d84604490d840a062c2b781e910525c820aac0390d9217a435786e712d6159c92d8347095a0d2447d8df92af64794638983d02c2055451448fb8d5e1b24373896d117623ae640957f181122b60b78b109147228c06b80d91831228ead58b2891372d64619888daad233f2445c48517192126645847f1a7921162f49080906f175459346718ce22f9a2d9c1d70b65207620a88fa8fdf1ffc44645878d7e161a3eec6b120b9014e032805287234c441c8429185225a7225bc417096d1efe32a9810874319bc1d04737a4b61cda157c76d055d0f1624483c48177186405d409585420252076c02901d9182e293860a84e701a4139477f891e39ca23ec6d914c90c4623e83108ef711e4ae341238da62a02029c76d024500e602980390e731054bea982e8e5f2444602472b88ee11e4642403980722fca390cb9b0d9627ca08fd661023e1ddc45140398072014c33a86af0e551a2e20a86cb0d151a9623b8479191519c68d38520807300e42e780530ba21abc3388bc717da11dc2a48b9a8ce300e42ea8b2702664bfc5ee8ab900a5159e24385668c13121436f97ff246e556485887d10222068c40386930b8d159e27386d92356469c11182210222068cb3093fb0fa25ad432845498cce0a76aac923702220a7228ec675246d0f6e235816f10a9014e6cb803917ca014c4c285d10d5e36446518b691a8a120c33a95c3216255646bc81a302220f6a029c9851b2e1b6c2e785d10d5e36445b4813309ce4bfc08f96610b8a35e43bb8a170ca655d201cc039003e014a251c01f1719014e0298d4487f7115c8cb81d71c65014e01c801f0d5a014c24186c90dce25ac8d582210346265c0888039248e22044b6894d127e1b7c4338d971af243445b4880707b636441fd856718a253bcaa487b30fea52ba1fdc6751b2e1b7c43383fb1abe28fc62881f90d862104a77874d076e1a14aad43fb9b2227e4b7843db89ce17a42548a4480a7014c65140398d5a2f940298b9b0d961b9c4bb891f2caa2ea436586e712ee247cbdd8bb9068a00e2029c05307f60f4c36d81330a3a) (ReplayFast.packedGroup 6 0x5bc400819309d21e3c302854d0d52028c153436985aa123c1b44845af7a44dc759481596fe06445e547fda2223ccc2b791208ff728643fbc4272c9d1f960fc967717111f0e0d881af19291ee64f68b5481ef10e407b4609803e182436f884c839712340e546098f861f9424681cb00a2316c99f896b234e1b243dc860906725b0c6a747e58f860144b448cae8f87014400f8da88f735b0c1a08d4e88c352940d884608f6f22e44ab91c88f330b846ba472f8716108c7ef4711836220548e4470982b64792383c41b2de91b9e20c889685df007c02b82ee8d3f10ac72546838bd21a0a34ac18b031a30ea345c2f9140919ae2138fde86ff0b6c42440c98262624c09680f70d2a1a7c0dd80c9047d0bc61b1841b04ae0e8cb97947680a3014424a86af003e0dfc02886af05e219aa112c225107919ae3738051003e2dcc34586af0cd61abc42288c12f066282345c051003e1abc33586af2f76540c63e97830d151b9e02886af003e0bc45b994c31222317a335c91d12921e621bfc1470baa00dc40689e285e3197c40698a08497114c12382f1086e0dfa028c01f0496014401b865f0dbe0c3a324c96f10f6197c406840f298116ce95b8d1503390c3e43398c483971b0cabd81cb2a710146125830f0d861f0c02842c79c360f1c57040518b66192400f80570d5e0a94163896b234e5b0c645833d058e25c445085d500a119262d982c712d6469c357801f00ae5b0c00f8057054a0ce464545b3803e015c35782a50d8655eca9c8b3f091a072a230c81529b90c3e12585b30c92197c36486af0dca25b445d84610baa0c3a230c6490b6619ac230866b0d5e1b2432f86e512e2228461295d512d6469cb618c17067a30ca335c6af0d92197c372896d11760c3a230c6af0d92197c23086e48b6719242d985d5166a4cfc4b591a706721b9a2d9c5b323fe192433586af0d92197c370896b234e25b445d81df16691b9eb618b588cd71b2432f86af0dc225ac8d384612d8630ca230c96b234e25b445d84608c93007c17745b3803e0bbc35786c90cbe1b944b688bb12d6469c1528c09167e1186725842b29950bbe5b980d301da229a125c461003e1b2412582ef01e25cac6cd4535937247c48e442ef8496007ca8186af19460a946cd424b88c2496c00f824b0d5e03c424082ef0cbe20542cd42ef8d5e32cc4ca847e84970d1c1a086af003e4794065824b0cbe0a9404f8c8a84971b246598b051a4e354c4ca81f3090e0b4cbff97a52f121b9491b8807034606940d5811b12da1f4c3ea89dd11da35b422c974705de1f9412544618a6a118492d865f0d8e1abc372896b234e5294a818d7887af0f5c04b4535803e366c92d8461803e1b243578461054a328c357865f0dca25b445d82a5068e23aa230cd9b08c219d435787b90d5e11fc6c444618d9232cc33a86af0dca25b445d896b234e46acbad955f0346201c4ee87fc887355ec529431b903e025a152c4871a21077ebae94ca813f2034bff401f803e1b9a01cc9152df1007e21c81df0052027c01c81df005219ac00f41df807212f400f81df2986027e04f82a50636118463d8c9508aa296cbab4461813e0a9420a86df2b86342c22a97c10c9224542e78692863711d423c8c9485cb11e43fd42a5813e15246cb41df8a92118400fc2e50636027c0ef8b3313f6007a0efc09f06360b9401c81df23fe1ac40148b3d054a31ea172c549063600a404f803916ce344c62586b12aa622ec4b691ff0e2232720efc4570d621b2c23c81df0dca0b942d990b08a571b2429a431b8072027c2a4831b02624bfc19d87088637152404f870706361ab4295871086370c6c4b586ad0e210c6e01c85490dbe219c24784870d9246ac8d382230442557c43081110346201c3e8965f23be0c6c3db47118d962882384c7090d62312c6218c1f082a1154a5191a12f811c263648a210a5725dc48f86752aea35cc2958c428e0f1cbc64e45498a921b9e04f8bf28a9300e48ff85488c13316c5b887bd1a45152604f8caf0c1219d437385cf2a521ab42a446e780720cf436f86e912d646ac02e88fb0e125d6c27384ad016621da2a4c4870a9116161fb88a4887347fc01c409f807247fc04f401d881e116400e409f8872027c5cd44398d96027c3578707087200a441b86e70b0a00a436f8487241a11c436191e5058a1f4444d95808873027c21c896b0e0e1b7c43386df0e211d865dc957f17111c1e04f8609106e1b7c30486af0d961b9c486896a8ba315acb9d44398d961abc01c86e70dca173c2e8865317da04d421c466b88e21b0cac082db23ca5f4c0fc88492e7516164bb891f12da22ec2c2957f31a62dfa2c2cb1916f21fdc5d742f7908641f204fc09f0ec21c1a04fc929124e1754489866b00521b7c17b886723ca55ec162954929de42042c2874d013d24a601c866b005225c44508913124e175464095d5067a31c2493c9130cd62cfa489c66b12d61b7c486c8fb0d27469caaf88072a3a1f448d595d302225d6c0d1869291f70a5c2fa4709852e1c2244dc0c32e7921de82181db1d01216ebe9819c9093123c94647dda60e01723dbce0d277e19c2335c7b70fba19ac35780f113a255d2422c455082a5f023eec6af0d96288433587b70d9625ac8d5924701e11ede335860908c300e436f848f03f20cec23047118cce0174983908c8d27)))) (q (q (ReplayFast.packedGroup 6 0x66c33f87a30bbe1c82452cc3d1a661fee23b90d48f471c6433f819b17c6063439086b72c3d1c8638c8be301e231743318fb7068a10a21e1c19b07863e440c58c3c8e3303c41a380f10e3200e22e4c0fb0f9a1722388c0fb0f9a551a386d4c301e11b16a1580248c371b3438845fd8bf2196431244b9973212e22efc32f1b4d0f6e22e81c087631adc1d843c3833606347c8423383363e42078c0f11b3a2fe42fe82331b160f0c6aa95c3196a624c25e86c52e5636b21e1c5df1b16203c6778bf9080206b430d83c2846703c46ce83db083234a45fc85fd19de0d043378417208a19fcab88cb50e1622ecbc0823318c10f6e5fc8d6f081e17f40788d9d17f231a43478cef1ade34a425683db2026011c63045fd81e20d246ce45dfa4b632d22e4c6bf2a8d12be20c83632f6a1e54adb8771149108ce232841906920d8c24484af0bbe1b0c8f281570e1217f48f081651e2e3bd440085c72a9a1c7440d807913b905f6337823282771afc09d4131892604c40fd86dd274215742f288a502f90f6e256870c84971a84c5b41c1835a10147ed412d8cc61e8a078c0f12aaa04b46c583ff1a5204b46c5845529a504b6078812d1b561afc0018cb508f603c424a8bf903823184125872d1ed24352125c72117f107065fc86d101e2123c0968dab0d7e12540fc8471316e06040e0836326721cb4433866f07b63da4aa496d505020e6c74c41c19ade26d40968dab08e262dc0c080f10d7e34a45fc891711fa23b4203847104960cfc67740f1825a36ac35f84950b92070465a953b18c207c409d80f08b9304b46d586bf0382230c65a41c19a5204b46d58bf91aaa11dc35f855d2df224548d595d3153204443fd8dac83771b642b5413b914e04cc36e85e526d60e4496a400382624bfc36e93a10aba17942e481c103764b5407494130276495426680029187124409986dd045215742f285c9038206ec96a80e90722551a386c189048e1c347c848c1848e31ba390c49510ce1c82453c46b2dbd1bfe2ae86fe914b1aa431f92d482fb1b740fd855d026608a42f286a902fa4fea445c11120051fee36c86ff8ad61b642f2832725aa0e4427786fe8d5720043554761a7ba0a040b7470fa7ba03d2386cf512025092e12597052a351bfe07493de8d67105450346a181f215742f286a1146510be3e489f6825b12542b480390d6604b4b208d291b1632d4433880f0dfe55243139539103e27c4899412d8d6612542b4803910ce10bc65a812d0dff318435b80df31b110be24a88670d6615a401c8c7f082a11ec37f812d8d8604b40ab842e8dff435461146b3892a219c23c8569007234a422a9689082a126c6d6959f122a017414b8c610cde4c1c6d284512ddd011e23886c329ee011a10ec6b704391a4640f870d0001185e23d975e8bbf210c54845b38d6e2492078cd551a5235bc0788d8a8af3112438745418b8205a2217d4ef28f6552216bc2d729ad0ea62b1919486c30ea442195f0865f17e432c8594847308e411d8906854f179c153411d8da61aec18b811d0a3d06fe243888a81834004c0595110e9a219435d84652b0261c43e780c101861c943d281be862f1aec34842a789ce4aac018400786c2001a121c6db0a8109064068bc2847f10fc16d958082af11a4af381930482085a078c3f306b209c2048c5c90b8e1594275822c80732fe401c8091067203c45f98b89178e54443d988650d7654245938157118e586c5cd81fb0dae56ecc1583c9036f4b8c08e86fe82af035c35d893f25c6173c2f3857909862fb208ec5ab0c6903c6a888091060e4002048d80b2a221d343d988650d761f3c39287a50f4e2fcc5dc8091178e0b4c0db8b8908ba0cba048cbb917e65444c05874d0f9e1ea43d2987110ca119435d8341164e03640788761117222fc8d588a10daa47fc5cd95d30222047419e85cf0bce055c0488ba881e303c480041bf81e206de121900103f21b54a8086a92f7e5f4cb23950f0c0903c60fc848b068212bcbb1962113620cd201cc0f117ca11ec5dc8bf3007247445c4403997722fcc01c8bc706a22f9423d97bb122a469ca658bf7122e253435d85eb2a7247941d685a50302032c3298bed14821acc26187b30bbe185a01ccbe512b62e6c01c91ab234e5d6cae9951d2abe068c08887d1100e203c5ee848f2cbe477c13f83550d7654e48f2957b01ca08fc21485b2807311ec01c8bb8823b215442b874d0f9e1e9449a40f1854e03c45f9811d037e2e2208ecbc717ca2ea4b2a8915234e11dca658bf7122e22ec8d5841313fe2804b0780dd019e04745cd95710ff62f7208ed75b2ba6557c0b6811d101e06da0dfd4c906a503c61538bc717ca2fcc23788a529922c9ca6281bf17361de407880bb101e2fdc00084e304d73544b5941bf88ee11bcb0d86d10232232cb1e94b72f2623dc2178453100e203440783f1062e2f545fb8bdd04d6095c9ff922b07d65f640df81c71086230c18548a597ca2f1c5c48657068a2c9a051c801032607e405186050ac61aa23f2c5e70cf259f219bc27d02dd0a9e19d8337164e2ea45f2846f08f62fcc16a965508261f94b3b8915054e2e248d591a704be532c5cd8bf72eb6557c0d1880713d211443cd8bed09861e2c885489b8d76494243bd4630615213623787cb0e8e21623c7d14122e2144476742a78852212421340a383f2) (q (ReplayFast.packedGroup 6 0x1b64516953d0ad6065c0b780250f8a0b7a031c055013e018c00f81f10c121c9c5e140638d7e1c4435f846b0dbe219c45388550cce1f243e2880102de1d640f081e51c1a1f9c84685cf0c3213b4342855d20e65af4279863509ba098493b8ff1126e000481e806311ca0ef413b41e18dbe1afc45387c508d6219c42a816f0cce62dc1cd822d08f60c3c0f08bab08aa08a20f0c6cb0326091407c8a110d9625ac4bb91ab234e247c37590f10446068c0f081112d164ec41f5844505061b12187c739171908b66418bbd2d121a846a042298d5a4b620f2c6670dd225ac4b68977235622ec48f822909461bac0f283fb31a63062114cbbd19ea5e0461541e5b1a62eaa0f0d8d319e5077e3118000813f0d4436f80ed013e00a4187409f8c32230a02ac055013e077c0f0925b1a5507860f0925b03e1078692d8bbd0cea006461586b10dbe1e8c36484c519e9077e04f8d350c22027c0ef801f0c122f045e18b1b0d5e15d4363865d084a1b845dd896b12da10648d388bb045a532c34f8b7a83bf2f1c0f288c303c2467c26080ed186625b445d896b234e077a0f0c1e103ca2d2c5b982e716520f6499f41e183ca078411484c198664cfc6a9422992d625b48d388bb045255ac0ef8cf8845325b44a6896b12ae469c24681fb185e1b24a5186ad0c5230a40d183c5045213043e280c483cb117c0f280290cea1c645a58b290d5a147238cc67500521c64364888c8e33117c0f28c328c23027c02a8d4483e32ef40288d3e83c307840f888aa8bab18cc67944e196362decab48baa813f138492d809f00aa357a2a4c0d701aa3402270c4e101da14ce356871889c3027c2708b5f17aa1b2468387bd187d138639b8350871b2e24ab48bb882772034471409f80aa04ec04f8055071a13840e58b88898315740fd86bf0dba1aa42fb846b006a1fd440091dd0c1e181411484c1001a4b248f5438d89c214cc1c688c1071a1ab4bff880d18bd0e3633a86ad2ffe201c407838d159d14ce27082e70c1113865f28c5115ae1822120c4051cbd08b6246845f0dba5c742bf96e9027208b4270983f112e5a4a10bc1e50a9107c624684192f2255b20f2c6c128ae14cc10b409f813e015409dc13b24b62f9209dc6090dbe496c09d409f83ca182400f86b1013e1c645b9409f8d92007c04f80ed17de2ed42ea956683cb07c435881e50cce5ffc40680ed1a4d07c636e81fb019b157435f86a90bee00a42b486b103e21b2424281e50cce48dcbff86e5128e1f4c3ea896d16a22ee454988bb129a062c10286130c2203343f0873f1189079636486b10cce1b94ab4896d11765e04593409f8cba1ac404f405583ca015469a41e580aa09040f288750c122f5243ad53b187d15ee32e880d0af5079602a86b103ca007c3048bd10e33197404f41e588ee1c6402a824102661b742f2936b0fa2115c35881e5246e19545e8471984821afc36d81330dfd0156120871900aa007c3048bc30d8e203443a89ce80ab00644ed8b7b092a1b7c356805508aa1e8c60c48c38cd219545e147198e320902460c6750cba2e12452d57f176921de40f887700011c6638c801f0c12199c35697ff101a2fda43bc80d11c121d64dc91f129d6086238cc4950dbe04ea0f2c6b10d9248dcb6c8f8703ca3a8a120c719048211ec39196f919e203b432e880d31421ac43578c27233e34ba120c71929ca03b432e8029092a1b7c3d1860904822f0435798a08e1b1c3448e47278cba1c9a431c6ad0e411c66a72871901d9214e2ea8bf28e331efc23b87189083219c3f347a38d7e1f344534721b0061c66af9896a8e1b25243df43bf877e3d2a1c0c40f07010c862488320850b0a141b6c70d06da1e3a386c5090a2a145c75c45e9859610a225acf991f0a077473343059d9e45642818ec0850b5fdc766423798fe2304647412982ba4a0c2e340f182ea4a2a027c0f10b9203c419d812924b6013a10ec61b12ba218a096c1e31cf1013e43382370e323da40788129298604b42138305096a17a487986db23fa54bc142960700ee19440048eb12f9e013a096c237043a219c078812929861c6438695711ed2318433f812d224a062c1cd8fd48e1b04a443380f1043a11bc41e82fd10a517a640f880f0cfe04b489144b59ed212d4182826d2c922b7c66d44b59a8630c4b0e90d4860b35dcb0e8304825303c41a38129046e5a542139670860b43546234237868a03c2094c0f106760d1c38c88670e1a08741b180f1068a3da43d18c610e4204a42228e0d01e20c1417e8f11213615c42b9908120c617a425a4129a0a2383410e80f106c61c64237964b258a4f841e780011fe206ac0d2836f08de04a4429839b07323e8c18581d502c23a3a094d03d046e0b8c18192a1204e0374067886d10ea237446b80e315c204a4542945d20c51feea31800e8f4732849fe8c068e57209400047219b2a1a4e39590d48bbf00047cc882b1f35159e3688566843b08741a380f0843b087419d80f0878757bc43b421d843a0f0c3868d771aba0fe462743c3843a0f0c38687191ab20ff445243c38e32101c386821d08460f0a10ec21d0bbe540c65045df8bbe087638c80f11b3a1a4c2438dab1ade0874630469390ce2104a7787cb0d8607e46b789b5220e24546d6869300ba169c1db45df8e1a1c645f185df2ae232243fd8c068bbf1c645f188a5031a) (ReplayFast.packedGroup 6 0xf0e3938609090e0f0c066801f0c120f4c5e7910717dd0f4e066801f0c121c6c1e98bd08e371abc38d872687a71abc16f872687872f7c1e983c28e4f1ce41a08727037f18245ca86af003e2e5c0df87208e731c9c30480cd171e2e4400f9107172d0fee00f83fa8e6f441c5da4727803e1824a81809c8e331b7ca81886708460e2c4069760898f203c6204059805a0162141c6ad05050f0e00f84c682fb51941e140f7881e05f2064c0c901ed118636684608aeb15d401c47158d6a372210bc463042d18a6366862886db194c1b647118e3e22b21ecc12f07b10da60fe8368865b018c69942d786de0cb2073c0e705ad0c4e27d83128dff07ec4b9407780ee48c2371c45b0dc51bae206978c8dd32acc00046e38d5a06441f046a197fe638c59b45898eea16221f0c6cb0d421b9219ac3e106691b8628982a128691a1633386ad08f21a12346c65d25b1156e3d087d70ab626621c8c55d076d081eb3d896c835306a41c893fa81b725ac8d5975b12da22ec358845d040e5fcc06d816d235607cc257c487047212ba342c6cb20d918fe22986c908f641b22f0cb2b220e2cba2bcd3c92395147658188bb12da199c346859489bb1d341db405186de01442608062898b1ac42418720895f5d6c00895d2853b0a748548c7a86ff07fc1bf439f873e4fd2066c0cd06de0cb419d842f819a00a41b7832d085e0cc436f867f0cce37ea217c0cd0baa03b21e2c609019a0dbc19686df06721e8a177d2370b365564b8590b084ff123c13f897a85b70a044bd41558d5a0a92066c155003e03342358155003e13741b7832d0dbe0d0419e82ef06c61064333867f1bf60f142bc82db13ce1d5408491e485df0dbc19683410baa0bba04ec5d5013909be00f84c5114a2e120edc45d2c9a5fca0aac667095e055425781db06de0cb421787e680b30164149960904dd12be36f81db06de29ac196442f826a4d621f2c7130e2a10ba145c6c526b1076e36f81db10ce1f7c0ed86df10ce1f9c1b7832d0b961a120edc28b08320d8c0ed86670dbe19fc1b7832d0916117c26e86bf067a12bc53a8dfb208a200c400948d0af2484451291e90346201c9748c70864b17842a8428b83b6199c36f867f211a076c2ea80d283b713741b7832d0dbe172c3428667211a12b414585cb0d0a157436c833d095a37ec35f86a90ad60f940ed8323064a4e0c34e43e58db24bcc31f813d0a3a4b520edc6850166411474190311fce28ac0ed90d885171afc19e836314ea200c400828b064a1d82145c3630916117c1f28a490c7620646fd828a8d8b1b642ae898e8d43295c4b644e189c2009234fd7bd108a44dc78598988d1714048b246758a8a167a332c6dd1c391846224843f1595175630c831a815701b405545ada01644840eb8fd0840f117435882068af30d8c22f9211315115d641b8853164514ceb4b8c108a575e0459a451d8d7e15742d696d10d521f6c3ec85ff13ee1f2407a4131800604c2270c2db285513761b791ff065900ae22f802a8983120c431447f97be0f4e3578720865b0144299806284974a5c8d5824a83cb1864066c6df1081014606681e50ad201445fb41e580aa0f4c06681e519650c9ea7a805683cb131419386b10d9626545fb86e508fe25ac0f28d88864f0c9ca7a8c5e864f034c3f340cd865a03340318667003e078408883270d5a13020f0c4830d5a5562066c3d300c6007c36c86bf0052120c36f86670d5a5facaac90b109ba04440d193590d0a37ec06681e11659137600f86d90d7e15742b591ef01fe13bc36589d70dc90cb61e9806300aa0cb400f86bf09ba1c4464044dd803e53d45cd852b18110cb6196802908fb32045cd8b3f109e3022196c6ad0cce007c36081f90dbe1b642ae86a9090a166c91b8807101e1f4464d83a7078a27745248685038e18fc196847d259913163048bee89831f44c524425817e00921e9c3bd07a610942608d9b18be199c26244c78c122f82262c6b12f35130621283bd07a6130433386cb0d5a1b944bb891f2f365eec6129655068a305a260c42500c60ef41e98c510cce1ac424195590222007c251c6d90d7e1bfa212c05500c60ef41e9842508ee233c604442580aa328a1e9c3d300320fee3048bf687b31b642f2952687a7006400f43bd87a600da187c79b25b90b7e3f19802850719942eb86e284ef15d43dc4261898e092e4b587be845b1574114c6d90ba1027e36084710495018e69a805500c608a45c6809f037e08b45bd86b10e422f0c00f8667048b5fb44459558845b53d400f86ad0e422f0a114c09f0c1208a430486bf0e2253d433a822d09120d8c20c86cb112637da116c6cb0cea08b435886e507b21752116d5c3185108a6a7a8bfd0d6219d436486e512da22eca7a8bfd2f020d1c63941e589120d8c20c8f4a813f027c30482ef171a2c6c42982e8813f322c36f809f03ca00a433f88c3115637ec244836308320f141a1868b2eca4b040f8cba331510796365866709c2284424386cb12d625b48d591a7117643c442f975b100e068c4ee8c2919e655ac5a9409f83f2322c3658667013e37dc4b591a71496203c0f28bba813f1ab404f41e5883215e41e2409f9916199cb448487013e015a0f0c11108be12241b183c513ba62a4b87881726ba5b4495f87ad216d027eaac81112162068c12286bf246e166c3e888070aba))) (q (ReplayFast.packedGroup 6 0x157436083c504521b2402b801f1422004200fc011078a007c4b591ab1532324200fc01f00221b24116401f8cce1ab400886090d8207e42ae801f0c920c9c36c86a90bee1b2405b401f803e051c0f2805723ca004430486c1078a07e436f88672a9253bc3e4858b076d007e02a80110c12011ca9d86c900422d84334801f1421011e02a80470022182405a809f0f32327a05acb3905c22d8202ac04700420154064976d16e5015602380110c121b7c4338055016a027c64f40f58d5a091205ac0110cce1b7c4338609078a5524a77944f2ade1f2407a836b013b121c010848f0d920f143568a1105de25ac13c839280ab199c1e280211672121c356867104f20bba023c6490021007e4b788b31a761612008c011019a02740108147003e0154391847b2df2011c24e401f813a00440a3801f00ae11ec06691070e421abc5e7409d813a2f9405a8ad517b902d60668bd50d861b240088147016a2e6ca2b8217030215e402b40b5875e0084008814700aa2ee40668bd50d860cf45d4824701fe173c2eb8bed0aba3dac14580110bae03345ea840d090e051c010830d00ae2654c02880d0e4210b44dc94b7055e239c05a40ff8022051c1748057090e03343568667132e605c90690b10222201c3e881a301fd02760088147003e015c2ba84710d8607e4010809d091e2fcc5f2880d0d5e15ec19c87d1047e0b1419a8000813b007c04e40f9a3fe008202ac3390205011e2298bac80231c9c217836f08e21b0c010830d0dbe015416f91ff0f5a03e4c5b81350b92027c433954312761c6c02386670cfe439491492c11e9e3e0c11a824902d60044806405586de00848ff805516e6199c58a801f0d5a5fb4243955921621f442cd81110346201c07f40558d5a600c4b591a7300a2c52028c3390043014436e86c9004218242ae860900a207ec02a86bf23850156356805100aa19a405bc18d142202dc4b64021978e044c3648a1100a2044c304802105ce157436e805503f625b445d894d2a2e27f4356818d0d7e1aa42fb97c48043044c08a814700421b240288055025637dc32f83bc825725b44bb88bb123e545c2ab8c50822b044c364805100aa5664089860900a20454173925b1669045636f886700a201541b78021022a275462f411580a201541b785d50bc10086089860900a2015401086490779044e089805107860152089c051039604540288113028e121436480550256015c5f2845330b2245448e91a7129221843e883a705062fb2095c05100aa2f94229870d30b10456028811300aa051c00f8037090a441c23f411380a20fec59340b7929a5f12031c6ad032d014605b811300c62e3436480512b322ff2028c0b702261b240288b8d00c61eb41168c828227044c05b82d7022a30245058c90822b044c05b805105ae32443d686ad090a1b240cb8ca282272e6c05bc11500c61b2c05b959900a2045405b86ad090e092c36582df022630bc334824482270b7c3d6809f00c6065c6a040b7822a01440898b7b00c60b7c33986e316062f0c05b88b90bde159a089c0630f5a044c5de411580a204540aa84c505be0b5c09581bf0d2a35b4358845b0cd20f82095c2df0aba1afc36f8bf707b21b64251856b022204ac074802503c2550c266981482ab045402881551712317c16f81bf8946044433481e082ab05545c4419788a61faa08ac0510f5a0b5c16f8115032e06fc04f8d6d0d9608b620394e2837f0b7c04f8bf6832f1eb408a82df013e366a08ac11502aa0b7c0cb845308aa17245d641978d5a1a3208ac15517c9044e229868480a301446458485022611f4356872101d9044e08986bf00a21ab4645855d090a1b240fc80cd19222e6c508896d129a1c8465986d90765044e02881be80bb23344dd94ca80a3014408a827700ba044c5e38d5300c619a4371822d1865044e2b484870d9607cc35686550bf2166caac9237128e204c089855a81ff07e435f855d0db20e9c516953d0d5215ac1e0819701fe1374b2c422d8d7e08b208ac6ad00ba22042e797eb0ca657fc46689bb235625ac24186cb022a1efc508852117ed017613b805d0d5a098458d8b730db2157424380630d9619a40c68a110dc648dc2cd9559216225b459486bf0fa2201c08881a3129a07e451686a9032e17dca9f405d96be09dc26080ed16e62d4422c82d30d5a157459386bf09061b2c0f9866914221b8cc1497ff314a556485892d912d62cd456788070fa2044418a81a316d20a5c02e81f9145a12245b783c1284209a412e83bf0cba107414843b38d5217dc48542778f7a1f4c13b801f07660ba46a543b380c6007c1d983d300ae30ba3e9c01f0232234ca5b880d1b511ef600f8b730f7a09dc17447bd8d5a120c00f872116e519ce32a86e28af31ab42bc86728f73475400047ada9ea0b7a28ec51d16ed10be2178b1c8f472034bd547a1ad4a06b4b794761afc65a62104c8bb0411054e16981528eab4b6c7a882128cbb440c87b85131d4112c680d84b11f3116562fc865d0b291ce60c588148e6f54ec30441318d7e04c238cc36f24b6186438c46c78cbe1b1c3728977123e421c152855718051926363864914211c9ea9d82de8bab540c2ea471b8e6e2eba1fdc02105bd0f0e28e8b8885bf0f0c1a083fb0e4e007c16f880d05d2197421694b70b9e136c08880011352171a1e9c6af05bd) (q (ReplayFast.packedGroup 6 0xf04a9c91e5287a40fcaee84c31cf635a4047953b16bd0506100966c807307840f58051028252f45af4003800600e215dc003057512f6001927a895f000cc3044a3800650fa24ec0030d1d10ce00184328773000c1dc44838006587223fc0030bb511f60018bb68893000c5ab442f800633ea216c003188d0fee0018d5887c3000c6c143d3800635da1e3c0031b410f160018d988787000c6d643bf800632a21dec003180d0ede0018cb48767000c6ca43938006363a1c6c0031a090db60018d6686d7000c5e9436980062f6a19ac00317f10c9e0018b868637000c5f543138006343a177c0031a410ba60018d2885cf000c5d342e1800633aa16fc003198d0b5e0018cbc854b000c65c4293800631ba148c00319a50a2e0018c22850b000c62c4283800630f213bc003182909be0018ce684d3000c677426580062d1a130c00319c509460018d4c8497000c618424980063552122c0031b5508de0018c60845b000c6c542298006369210bc00316d908260018d6283cb000c6a3414197aa079461f818b0da2079461f8209117222f48d588b3028234d419e866f12023322104c0031ade5c0c6b488650586341c0fbc45d155d07960018d6f0d7a2f54368848703ca2d7c0fb86d50412357ca5384632f7e4b8c0c086530bce150c6b28d5b011e5cd443e8cc88413000c0f28b5f17aa35bc20a96891ada127c48a891b123253c414b88a1116635a46b288870d365a9a103c6530a8507de0f581e083cb000c6b781e51abe219400195011add07ae00188651add079624a81e19abe078420a8bd483c3357c24f8915234e60146b6800317aa570c6ad8487082a435461f8d6f0da61aec36885d123ca55ecb9d85550d46030c0f08b5f2bb634d41b4855d021107860018d6f0d7611c410a818123ca032c369949b2f16341c6b484551c66245448b95a9127e253433c8d650afa17ecaa241bf8f3a478a08ec1fb079260ac08e95ba832f1b4429240b78f7202da0c7c42913de06164f58f9080f301e4035854c82d7153437c854e82ab41bc829860d1f29053e7cb8f9b09fe3e5209ad07d0c1a3e5a098ce8f03aa3e8a095c6d3043204cc5098700822b105c88a4113a47a013444741038cf21b4c24b40ff8cde150a07cc6cf035e196c91f8acd10525b3a07ad2a50d02157435e8f6b05fe50f4117866500f2500410a40bf85d6552c21d89210341026e22b91ac80b701bc27840538b765082011ce7b202600b4147902905a21db4011903f00a63d843cb805a80a7404c73d805300b7410c29b959d01e9014e001876d005a140494a9279125e24c40a3814f242e24f477e8049017e07dc824873d24c20b8c41185690bb1008e3b684fb004661449fb4023851e014c7b0876d309e13ec3a1805b005a220c4688b010136386c12980d905c6063477e80231f21014e27d874300b600b402984c90ad203e444188d11602026c9dd8e1b04a6051c77e82e3031a5f4c7c880451e4503e627d89c080a71db4c284023808a13ecc1e82650ad23f7c9fb802300a6248a07ad01320921cf411a899d1dfa581412888d101ea41343a4879325c21dc482580010f3e1f847fb40f5933a3bf412888d5131a1cf473d80f50a0a4114ada94030ad21dbcc0c904a81eb42f412840ed89f642f470d40db8d7a579a066c0fb1ef1032635c98dc809f000c02740b7a11242444158000816b0a141b680b50f1e14348a440b58a3244fa04ec003046d018e001869080ab11eca9a4051800635ba014c00303d5008e14983128043000cc58401f80062dd2008c3df134626948d388fd29da217a001c0cd0006004416f81310041000e0018c91004619a4014801f0d62008c15280031ad900a6243801101ea0b7a008c011000619a45ea4011803e000c008802300a203e40cd86df0d4231d466180290cfd014601180110336007c35886c90dca25ac00182a501da0144ab48d0319861b7c3ee40518006008418680db1699008e0018bd4803f000c0088c3e8007199c00f80210682014435886c90dca25b445d9517000655d45eb838b0045014600f800300a2018c3568021002218cc60084bd06363112028c01f028e014436581f300420c34358845b07c21b940c7818512d625b4044820880a3007c00180510d960044b44809d0d5a015204ecc452f561d6a028c02100222df4028834116fd0146008802106762de422c86cb12fe37da001c6c900a2000a044d1ab095d018e008802116ee1c6425e8b848007000c0108341003d0156243824505bd000e00180550d92007c00880210112635c626847b00c50226008819b00aa022400886ad0c7e300a044c40f090e0084356818d013a0bbc6e98f91087a11249f040638022018c6264003803e00841a0801f00aa0b7c35f80210006004435686c680ab00445c4401f8d92007c028c6b1040e1b9200fc6ad00a21b24372896d12de2534459887b00aa02d400f8569031a0f1c20780f70ffe0e84b5381ed10761d7404491e6816b03b405b405580222cd2028d1070b2a015435680510022066c36486e512da253405a86190dbe19fc05b818d1f3102de3648011071902d6589899f2e9d015600880210d5a2dfc8ff86c6803f1ab436486e512da22ec00f8609002203b4137401f8d5a1b24372896b234e03e43048011300a1472008c0110e6e03e400f40478aba4aca00fc0110c12) (ReplayFast.packedGroup 6 0x54e40c086b3190211544de405d981211e402e97e8833b063401c401f803e0072055c46705e1007e32d880d013a02ac0d18acf09224dbc027401d803e007459f81b30bf2067459a84710ef22d94593865908c106760d9801f003a2cfc30c83c916d2115c0ce89bc8367007c00e8b3f036604745b441b3803a2cfc5b9957116ca007c24a8475164e391c59a895b23ca06cc07583508367007c35d8b73003a2cfcab88b6508ea2c9c7238b352a724794abd819d092a1b5c11582ff13b206842288b6f2bba0bac0c986010b76108c32881bf1d4d067620a8b26803b007459341758c02067200ec175003a2da408ac66f031a1ffc203847908a61b444da94a92d9e245c48c8529116a202c0d588fd10f600bc1c180f70e861b8200ec11516e605d40d7801f3016219435d95210e9a1fd4232836f1c0206345b284892e6a20145a486290fda57dc4ac844f11fa0bf400e8b50822b007c369980b10ca1aeca90874d02ea0dbc08a8b35294e4004bdf8dcd062e55ec33c956f0ba224ec5b780ad0f26169c303411582ea5d145b28489081e062422d801f0da6602c43286bb2a421d34232836f16060e3c7ed944f100a55bc45e83570346041c2ff88b307d2192c20e8679169204545b741758da2121c0fa8b6502ea2cd4593818b01fd05d600f81f516ca05d45b481b316e61b4c43284870da2529cbdf8b270302081a0fac17516d207d45a4823306862d42119c03902ea2da438588bb091208cc00f41f5807205d45b4870b1176122400f81f506722d44119c7290a562c9a0fac17516d200e400f819f851e12241b1845f0d762194a9095f724a60d3a0bac48702ea2cd47238b2682eb00e40cf963503ea00e4593819f2b862d9424386d102ea068c11941f580722c9cae18b65083607d2119c7f5164e105424a866f2a0a201c864835283eb007c01c8b272b862d940ba81a3033e1fd41b1968916e6105435e81f9090e1b4447c806316de19dca82880707d609ec13e9303015a05bc12e85631d4e5084822419f803e00e459386bd2fb6570c5b2836308d23a740cf83a508360c1ca4e419f81961ecc01c8db106121cb45a88a4116b1065e35d964282eb5d6c8d58aa8826f1aec37e412b8bd604ac38140ab8bf2118204ec6cd0a6a537a031c6790bce065a00bc17504ca07d40318269002e10341444017833e005c19c823280c705d413281f5033e005c19c80ab00c60ee409b802920260e341899745013908ce0148276826f018c1dc80292026091c1fd95c3013b47fc04e4063854a0a44202802900c6570c16f82810526062406a81371f22011477e40ab82ea09940fa819f002e0ce401480ab0466105c13bc49d202508ce100823305bd02ae0fa817504ca00a41d78433033e005c1a08339051a02ac16f8277081e54e48f2957b2d120b841459047095e172c42d428b8cf61e6c99984f309ce40a41579040815702ac1418943051502ae055989b0b124b72055d53901563784093868907d50a361408417051a072c8f2809d1ce10a368ff83bc850309dc0e5829284cb0a040ba419f868212b4219801e8323117447982f4802f0d0419c848b032212b42538e27086609940cf81d3301e53f43a88e9305ba005a0cfc7b30701064619c819f25b6525c7a88ffd051a10cc255977b04d20ba411b803901aa06447788eef0546394a146c339033e53f41a0838085030d0400f419f86820a020bac04f089210cc224802903ea12b41a4824b05ae0cb40ba840d03223e420bac1f5095a0b5c0ba8009007e012cc4d958925b905d619681f505ae10340fa84ad0692092c146842f0956129422482d7033e005446c817702ea0be417e82fb17463bf4093989b01ae54947bb867504a1067e1a4819e80ef49bc03b989a86930a3421784ab094a07e48f295392af65acc17d839f11b20672146c1f505c60d3a0fac33d03ea0922119c189081e08ca0fac52d067a107c1a4811d051a400443283430bc607d4642428d90ca130438183492a22602c3a683430b260f8c14687ce89830cf41a486bb2a22602c432846506864b8c2c983e330e25f4cbb194a72af65cd4b159541262e482cac782d0883f21946f8834309ba0d2419e851d2a22602c3a687cf0ac61e9436a86bb10ca4b8c2e7828d083e173408884c110e5107e43284652e6a22ac36a851f10ca1aec971942314fa111c20f428d8daa147c2b187250d765444232828c8a3b5444c05874d0f9e158c39286d50d7621942328b550a3e07d4146c1f92002588435497d329420a3226ec343067a2194232811d18e65cd467995c3175513162f186b90f123de2260c8a301aa30b21f3c6b911dd0e06a88801e85e7376c0ea8de885b7374c6d781d51bc902ae1dd80aa851300a41b542818052007a11cc04f06a507ae3ca926d2df507868ee97da83b711ac41e84910dae07ec35d83630e4a1c743d487af10365f6c35491dd0c0a0fa44bd801508360a220b8c48f10320b6a08bc4870cde07cc22e86b503165e0445c88bf117a46ac11c88f1116623fc4a795d32eb62404b90861302e2035422e81db05e610dc3a1803b022e235c1c0825280a30d8c244841910320f9c14088e88073014401c8c91017604746af40bb97aa07846b680bb2f8630fa05dc0391922014423887790176356a0f0c4150cde125401c8c912ae2108c02889c30cf235940a08c3f0872))))) (q (q (q (ReplayFast.packedGroup 6 0xcec079815b021e06141f54121a992119c44b976506c60a0437a86d5068a069c128823d272a158c132856b024109462f588190eee1df434096fb02ba05aa073c09b06c6119c027830305120e92064c3f1009e17ac36a8239068a094407d855d01923de4073858f06064b72128c41700050876a3183ab0e9e38d20e0d7c90e2210220d6c9531b25069e9049374830b439c9b1413b8ade11fa04dc04f0b92000c03e8239068a0d1ca64809b084e04ec33c818518ce570c66541858f36105424f9047122a245c8d588bb0a666194b528cd48277207c000880d11bd049e18083030ff5026e1a28239027605cc1a38427067617acb4d81270bd604ec11c8347068a172404d833b2d36109c0b08173030a14f4722800e830b049c7229219001d04ee1a38345084e0cec2f5969b31360d1411c85c9067617acb4d8347084e04ec04d83010606003a09dc58f28c63a42073c55d0bca057429e804324ba02c204dc07d0472194c1a283470006039c04d813b030a0f846b994c90cf2310c6bd84570639061603e809b02760d1419d8a19068e000c07381850fee09420c2c23900fa026c09d8345067628641a3800301ce532433c84270f36061464e86931809061600180e7035a3f7ca5696ea8277000c1a2834719ae31ac1378ccf29920704609409b868a0d1c00180e700fa073409d804f299206146c08c43013632520c2c07d068a0d1c00181a7039a06120d3c7c3035a32b20c2c00301ce19aa09dc00300fa0d1419d83470766335c69f8d73193a17ac0d6826d2d363f72073c0e7082210046b940e799ae0ff4667407d868e0cec1a2823900fa013ca64821d0432540c8e980e700060a4418081610bd649f421d844329fe04cc213813b030a0a8c0d342918bd604cca81865302d20b5c03f87d105220a4c22b841529310876027807d0266086411c8639073a001a073c1330dba179407d92d526d605a40378531282501f610e8569000649f4239843b08860ceca818345043253fc099823901ce0d1c213804f299217ac20a807d019605840798301030e207c2d987a322660a8e21386f503d63a440c2c415084e043c157818483d71e6c42681ea80fb0d1c02783452a0615a4001821d082a17aca64842724fa11cc222843b08860cec10c94ff026608e4073816927b61ff41528639030e1694151803f00821e6c18582af108627ac1558a3700fa432c1be8038854b207c15287a30b6640fc2b79042843b540c10c80e7068e087407981870277207c09d42af884e0e8a10ec5690432540c11c8345055e474c10e87d105ae17ac34142d7826608640b485c70a624bf2157c00302660864a81823901ce0d141a38187009e53242f5867902560a8c2138169304a0634020836113bd0a8e11c82190c76039c0c3927d088a10eca81834502660d1c2f5867902561e6c2138169304a0104185836110860e2c7de8fbb104a3ee210ec569000604cc10c950304720d1419d834723a60a8c10e85eb02d24bf429885c7262604ea152d11f1e6215bc887421d843a0f4a151c2192a06474c2b4800306760d14a7f813304720d1c1e28cd91a8235d4a6485eb04da043c626816903164f6c7768fb10ade3eba149cd73043a364a148cc57043a310a146c5eb009d08e61a2833b068e4d5c11c41d9896a07640ea81e31fcd076674181d91cd90a2e3a9820e8513210ca5e428188de5c241074277a84e5fd2138c97504e2143427a8ec484e33ae4280913884cb11bc3e38962827704ec0004245a9aa134c98180348467003c003408b8d32511200fcc51003e317a003c08b195e001c6d48117ad12000a003c117048a1b4c003851f1b2d045e0038d970006091432986791b3e542408e801d195e023c08b8d85080a1e8208bc003048a001c6cb820710ca1aec08e8caf2a120074a9087b330161fd4244872918b6045c69183390686067c6744207800e365c0018245040e068cc158caf035e06b46d48d850da6122435d8865301654843a68a7d100a0ce449687e90fda19441f78aef07d1081e0038d97048a219401c8003011632bc1038c5b08b65d6cb2b88c6840f001c6cb8245294e06040458caf090e00e4001840f040e5dfc6d44207aaf609140038d97294e602c35d95210e9a022c369870114fa5cec2e892b7100a17ac19c97770b52169c3f493d681170914003811d1b2d001e0038da92926000a003c003000e007420a824504ba316c35e953903024cdc48c88b32d4e27646cf4007848a081c1198caf04ba316ca648d2308aa1af400186d103e611ec329814715f6017420a8da905ca38cc02a877b0cf2361448a88071012068c0d581a51b3e46ac08a9601007254e40ab818104fe22d46a7808b04e2046c003425d88f6391c0014233840e194c001823318b6115ca818d8507fa08640d19638846708cca818d848467000c1fe82452992348c22a86170c4e36a2103c003048a543456f8c5a8383115c0e041f588ae1d5a00fc147003e0174103401f803e11e422b91a3299506d623d94cb137247c431486590d9a17e4406862500ca21ec4db894d13665414307883907fe104c0da875f09f2214200fc04f03ea007c5cd97c31811007e0a382332f86007a119d49f178e11dca6589b923e2185431441f5828e080402e81f5220e00e2103d10700722e240fac0190005017600e804f003e007402e94c9082a) (q (ReplayFast.packedGroup 6 0x5e62071c02706de0a3c12c80e30712210c81f901309464122071c0e302aa511c80a415582aa094c3b48af511a104d6227904320aa0e1c1c4813482fb000c4e28d71011e05740bd8e3d270a3b4c4148ed082f7000c4e28d7102ba023c1f88e812d3201041b0835082bb174c003413b851e2252093c01703f6113c15b813b002e1aec36d95710afe06f4093946d0e2e1c944cd413b8276005c62486db0336047415b9489038a05ec093838b08461fc438b86470cf205f43c98385055904ee36d871f0afe049e0e282b881df0c6c10484070725005e0bf80170396008200bc017030a0a140fd86bf008e17dc193815d050604ec33787ff081e120440782412a0a2694343873a802f03bc0c7817f02ba0ce41a18017086612b4ab887870336049c1b583fb05be10040a04127824e0da41fa82e6824f062425b8f9081df55c48ff818f030a057409380cb01de069c1b640ef820203bc1218187033608320d3c0030766120c0fa4127aae247fc0c2815d034e000c1d98127090643520d3c18f02ba07ec2ae846f0d7e475c3e695fb23d609142678390831f06140bf815d03f6063c06a838d08fa0bbc35f80470bee069c581418f830a05740fd818f071a11f417786bf08b606a20c7c33508ba05740fd818f00721afc0d4c189008e080c2fb81a7917a253c3f7418f830a05741034185830a55c40c78143034e00840bf41a782fe15a400186db091a08b4b5481a70496120440783b0834f0fdc1ac823708b6227418888b8831f05fc36d971d004106160ae803882ff013c00e415d809e00a430c81b2827755c4216412f8f920e52093c3b306da0fcc1f04121a24e44642b88f2c821b403c76f81d51fb103ee07984ff1dad03ce06680e70a2a13f476240e78a32145c34540cd860a456428d850522b5026e34b90c080fb10544c040778f0608f2018c03126fd004e02785eb00ee004c00180fb0d724d12009c07700260d1c1a28429009e17ac04d807d04720cec066815d14ba039c95f85c6819b0334009804f29920d1c1a2810d0336102c03b871308520cec4fa96452dd50336009804f29920d1c1a2810d0336102c03b8713085208e419d879b0a8e1d2c4fa96453135032635d884c80ef004c1a383450852013ca64809b00fa08e419d80c90f3614ec2a387952b6e19e4c25877100060fac08689e700ed03260098347068a013c2f594c9013601f411c833b028e033407981210a9a0322090c347068a004c02780f33096000c19d823900fa026ca6480cd21ce102c214819b021a27d4748863913ce099a086c19b031d03ce1a3833b068a08e403e809b009e532400980cd0b9210a400184d1081619e40cd84d913ce27d2066c4290bd605840ae8a5d01ce0e7406680430a7a1352073c531250601bc1f580b10c72279a066d2030006102c21485eb028e40fc8149041070a3bf409d90428193066c03282ab1f263e6c7338f95005e61543af9279125e0a848fc8f8d1b7a26fc093406584e225d470198de8027013c00980cd00ca032417d85eb046503261a3809b009e039c07980130192033400182390dea0d8c23385eb29920d1418580cb02c2056c086839b02424f84227847303d62a6c0c28c170b663372094cfeb034e3a1a090c4a92b360b6a086c467041d03262338399041d01960278013019a518c0278013019a08e407986f508ce52fc009846706760c2c16c80c929f6026c07380c907aa0d1411c858f0026013c2f583af05c604a403290972042423c81b8e890e6602ba032c0e7047201f4064936d068a163c009804f0bd605a40978121021a0192090c6370a46573a086c04f0bd605a4097809b01ce03241ea83450472163c54d807d26da004c233830b05b2033400186d5028e170c351810d02fe0e6c107410d86de0b8c0139617009a04340b989f90eb213cc93c812120d50326009846706160b642228345047203cc2c7804f019a000c07386f501360dbc2f5807d05c6216411e89f907364c1495384f30cf213a4004802713ce25ec9a88065019205cc0908feb034f07547ce41739fd207547cd41218f3e1ccc3dd89891322499443c935504aa405a064cfed03aa3e7a032ce551cda3a1c7408e851cfe15c403284bc8027172400182fd060e08e41a380f301360d8c233804f0bd653241a28843043a004c2278dd71bea37e46e0856f0309004e18180f31086119c04d8363043a038c18380e7009e17ac11c8345079a0f3c1e880010f9603248178efb1fba40448158013205a496481c40e381c6408c39f901481c71d0c3a0905e81930d1c079809b0f8e1f2c07383d100020f3c1e6804f29920c0c233836310860eacbb28181043a000c18382390dea03241b785eb075e194c1a2833b05c6051c090807f02ba05cc9ce853103da06a42798679038222bc45980050fa2469c48c849f035a069c07188d104aa2b840198efe81c7236c93280e3252a0a5483441a79fca3f842b78ef282431dac0d395e9024239b20d3d0191df239dc80a856f2b1a143423f8a9b28ea405a090c76b2bd2395473e8e810ade004c0c28e7f24b22a6a079d4bd009d039e064809b009e17ac2e480e72092410c1b184670502001c093856d2d5a225a064c09b06c6119c02785eb299208e41a2834707e203242e4800301ce52f41408185024e225cadc812101e6003a0c2ccd715be304a079d765068a) (ReplayFast.packedGroup 6 0x46ac45996010222597c67297251201053e061802999562fb42ee802881870174014814f23ca55ec1ae8d7f01e6203c00080bf017255ec8f286d703f61aec1628109287a030c91d414f829e097462a414f98aa00a435d805d0bc60af407d8b6f1a92466c68e40fb8f9a11bc07d93de82870d4c12f8354822b570c001405d805217ac0a3847b00521aec5f6841500ba368c0a18c552992479468e80e508aa126c48a91a70c4e32ac08a951d01761f4425f414395be2fb202ed7c300b903be6f88002817f178c05f4029809e0aec0149107028500a602782bb092a085c014831b08f6168c48a91a7235603bc1df961b2eb6574ca8e955f2d4a07940d181110fa2201c6bf965f04c202cc04684291cf5050e00b83c68283101440782412a0a26943439666827705048c6813b232105060a088251062462a0a0d18f104e461a09dc82b2311048ea84804e81eb1104b7c40bfa54a1b5435e81f90246157405f80f4824715742f1812301e904e65818d60824f0604a5382aa824b2cac9078c38820315245ae40ed83b2000a020c041183902e60fc86d50d76138c05c85d112064ea42de80ec81f723bc080824481e716344068d7c81d70d8c24481f081bb117c37340898ef65eb406e891502da0222066c6bd274a0854b4c8069045d02e636d843904550086010822d066a02e4ae183b68173008411680b9066a380400b83c2817303ac01c4021809e00742198867009e0cd4075802100720074219840f019a02e40a0823681d700a40bf40e7881e00e2010c17f0042107419a8269009e007421980cd803a00a401c818d003a00a401c87ff10ce0cd43378901115e22c445b88bb13562c0c1ef86eb046e015c11481cb052e0eda05cc1cb076e09a405c822d101e52dc19e8119049102e613481cb076e00a401c8489067a107412483430f6a0ba2045c0cd01e6039c07d8ec280ef1c5c5504061aabe295c4db404b8d721574c48404185c6022c5a780d518a5008e3b393c08017005c15b8023087604e400580ed2dc2171c2f5942901d6179c34e86db0b9a12442468493088601849a4829b0f3a06fc03b8003008202e40258a9b0cde29e205cc12703a2109c1478a790172078c250404181662a94020828f01720aac55683a281733e7c7ca8f5313423e3a03bc00309a201da030c017056e008c09c80ed0b8e17aca1485e70012124424684930006086c30c863b0df204ec0008143011e3dbc85090731d1e1d8c030969909ca3c4449880b9113204947b790a11d1e0c5405982b32079050e01389c51ede428483990510ec60184213842309ca0a3c1b78259125e409c90b9227049903ae74e80eb2b0104ee248815481db04e40118491091a10ec00b82b70db6089c15380ed0276053c95585c3042a1a8c328815d056e050c001415d8266007415b81bf02ba272a0a7c01702661b6c0fd85ab0de61aa431681550df21bcc08880030002053c4e28ff120a23e8c0ea93eb1d1d053e10a800302f610540a7417b898e15dc003414f811e173c43f413b81da005c01182a7044e0adc001856103b22ab496940ed802e008c1538227026604e40048491091a124c15b803f009a012c09d8a1f0c9a000c0df8a9b06a20b8c33780ec8277005c011843b0272011474e804d007e0a9c1138491091a0adc00186db0276170c35186510f3a478c0a7413b802e008c09c804d007e0a9c0998491091a0adc36d81fb0b561bcc354862d02aa1be4001813b138a0ed4af1896682775a3400141398046110c0bd8139027505ee00b86db0b9a159433e41398046124421d8017056e1b6c0998139044e0684300865102f612ec35e826b2b0105ee36d8023044e068430086510922005c3ce813f054e0adc91e8133015a123400186bb0ad6478c2d5814f80ca050e6b88186827704e44a081a0826b1ce40c68c348047008c00b927d23fe10fc21e81fb023a592c1a8408ba41e2d3a011c017004652249e5808b002e07ec2d5812d056e17ac09c817d0bce071400186db0c321aec3548641026a038e26895ef2369022e08e801680ef19dc5114023a91207140718017056e000c36d85c72556170c8c981330272050c04580c502fa0a9c0c2863b004601dc059823102f60624032923d284e27e409d89eb029d062617c813b0dd105ee256842680ef186400b80e3291207140de81c30db6464c2e385c301160a9c95581850c76008c0a180c5056e04cc09c817d034205ec0c482fd06860ac403b842283130d0c0d98007139206220bdc3f100060d0c1c58d712f7205ec9c2806480470adc2e3813302860314001879b05f24d9c16682cb0686008c4e28d7102ba023c740418998aa364432b8d48830f35fc62a8d9108ea43520c2c0170db607ec0db417d8d7a165cac0402380464102076d0671d06406c82b80ed206104b63798634824f40c40968f8e81c747fc00b81fb089e0adc09382a701c65ee4af78389041d038e36d857f002e4f2c153927d024e20f4624811d0d760adc00181fb0c32038c2d586a90c6a190409ac13502ab00044078d7e826b05544e28415080a19dc62081351ae505562e781110366001c0478677026a21fc628413581ae2ac41438f0481c7049c0fd844f06e6005c15386db2dd215fc93e883d1892047435d82b70c324944a73863b02fa04d4071815d0039038e0008353051e038c1c38371270a))) (q (ReplayFast.packedGroup 6 0x9948a6917903ee3b6a132c265228e07c475f426582f600a476a426182da423212fc41908be0d8cbda879b23c60ad4524425da10207dc7474229a0c642040d390728447418c84a81f52101087e10f86f70452088a0dac1b504ba41640d3906884bb07d40df905284b31b7456040418cde01020dad06520aa06b483b40f5844a2f9423d80210006178c35c80f5171209645dc87cd23ae23bc7bc87f50196012412e821b01f61ad4bf781b507fe2fdc5ee81c525fe19e437f425d8006008412c8bb90f9a3de406580f5171208945f28b9b29e222e4b424259804208945f2800304b2007412a844b1735095636a81fb23fe04cc12a942884b303d45c48225113e2f9207ac021044a2f9423d8003233e02fc5dc80f51735089607980ef81de0082053c3630efe09e41128acb014e51248d842558bc64dac025988326224a12128c08f1d1d093609e804b056e180c0f7424982da0922125cedf040e3afa124c0c31d6d091676d8edf03863b2a121ce7f035239f211fc23f1e923d040d48f3a847f08fc79c81ad1e7d08fe0e182071e6908f600091d9209a20bc8444239a28a45840d98ed2846f41dc104905484633b240d38ed0831f063c742422f846a1d9c011879f11ba23943fc8ff2844f1e7c0118767062a4e6a111d059044e420a110c4530b69057e02786bd0dae05940af95f483e71ae4262976f0a460e720c3cecf0ae239720a9c45d02a505c60b680932931051620d96308113020c1a0833f0026001c0448d17184a115c02a40898106001c1a0833f0112115402ac36323fe0f940b88c17003e30245c484110da21dec0a2805482e305c41f2836317522e6c20989bd0da212e45fb877b028b0514b6c4171829e4ff20a2c1a3100e1f440a286ab0e1d02260278083000e0d048ff8c51194611745f288892cd5020e1a091ff067e0c3400981470112020c66e8c5119461b44243846b06c655fc45c91ab234e0884111955f300a54740d18111100e366c3e881708107051c009830d067e47fc1a0808908d611ec22a8363068247fc19f91d1182e007c60496f908261b4448a91a72abe547440387d101061dec08881a302e305c44b0844d0d4e074c3d987b1030d022665d8d17190230940f984790d6e115c2d992bb08261b44044422d831e411a10ec21d20d2420c0d49058845308a40fa820720e908a682b819720a9089e0bd9076843f423483182072129087610e81c3040e414a10ed067035a415a10bd14f02f6461210ac18f18e102662798098841b13cc26440298a2200a2104c5130051081e28780288407174c01441f78a1a00a20fac50b0051021e043802883e3145c01441eb8cc200a20f2c5070051076e28280288387140c01441c18a0200a20dfc4ff005106de27e8028836713ec01441ad89f200a20d4c4f70051069e27a80288343146c014419f8a3200a20cbc5150051063e3c5802881d71064075418983b6008209ac2d5047d04ae09a8814824f04e453a405f8a8a049a011c05f0045005e0958016830f04e411e4185832e00820bfc1392fb5028e09c80a282fb1af49d2803f135905ee284802882eb0d34009835282db19b4014415d8c7a18dc32180b526be56e2070c0e110ad055604580650cf21342047c08f005103066f880c080631c14018412580a613c2080c1010249028605280a1004905460218140802b00a432391e30d3d00360068015016102d605a85530051053e20b841519b90506a06828b09a904e635d8020824f0b3c3cd41158052087c83140ff8e9e49ca03ec07d082e104c2018bd680fb01f45d04093812600a2045c551011600a202ec47b00b901962a680650051030e261802880bb1b3440686632a0901463db966a8023103c331880d0d9a0042020c481028100a60148021023a014407f8021301654443a686bb10ca010402e80c3024e066cab785870f2604542f894e90bbd0456061893280a303fc028804100ba030c62a81390d6e52c40918b5a81ff0084432804100ba030c62a81272e0607dc09c82c3160633fa028c041022a2f32020c123029e017401088650082030c62a800316420b0c9db8bb08083121c368802130162004a88886500ba030c62a818b2f020814b4480ff1afe0104161812f00a2346a020c0210186010419c8343033e33920a7cb9300ba00840618c5510ca062cbc08c7905863294b81812316750176010805d023a32aa02ec0211172469c8d5814f00ba574ca8e81110fa20ce4a288a7c829f045445c91ab024601745ad961b1a59017645d814f00ba000a0a7c88900410456010886506de030c0cd8021024e3e8a079c8650041030e07980290042030cc4186810da612242318921294e1b040fc85e30aba012c2b5954b02ea232420c979081e7030c014802101e61b4c4329537062d030e061802980523642061c12316de072c65580212002032c35e80c31a3a0d0c19c830119ca3524b0d8119119621cc45085cf02a24b8c03f84ad061d030e010812305c6030205dc2f720f10176ae1870b1afd00a602e801d00ba1254014803729262fb2014c0c308ae31542298455005232ac68e84e3017500a6061845718aa07e4229845504361b440148003022a24246bf8d1d01760cc46a440c380ba11ec061814f16de32ac36881152c7a35fc6a48bed082a19bc723849b0ef60154b6c8c55122a24640d188070fa2) (q (ReplayFast.packedGroup 6 0x253445981e903da06ac00c87550d0210a42f99043202600b41238099110a0e8440e91f92c5a10dc85a976880330cfc14780f5031a0384329840708f2168c48c88b303d206ac0d281ed122e253447e891b002a11540068133028e1a043ff83a1103a0e0c0178743086e08ec04c888523f221b4106855901a202f408d8d52802b003409980131a4d003e00a800f001a04cc07a801700a60cfc00c8c6d08224ff200cc00f08f20062029c00f002e003409988910033005472380f4802b04cc0068c5e801f04cc029800d80c2013c2f580f5001e0034027867901ea048c0098015003201f404181750116109c1378054810701f4027800d002a006433c81230d721b4c07a801700260cfc20d82cb0592021c352826f0932245447a83d90aba15ac07481c9240605a405481110106508415b87d121aa30949658c32810f328c68b8c5107b635e2041cdaf05e6067c6ef81d51bd501f6027800d002a006433c807d01ea005c09180130f36022c116809a802b003404f804f0cf203d4091819b033a00547c885e90592048200ac12308523e42006c0f5001a003e20b8014801b013c33c812301fa001c043800f059200349f28427010605d2013c26d012639f40fa8e84801f009c02786790026003cad78087108609b40328637009e19e40498e8503ea3aec4128ebc810f013c35d94e6801f03f40138007010e003c027867903f2194c07a80170246004c8f2957b2a721c2423896cd23c210e40659317030224ec21484230bd200e4ab7817713620a3c19f806502ba0fbc239826d0112114c45a8093833e0642044cca31a2e351422c80c307420b4c4a58951129a469c47889a52a3a0bd407b819f1cc6089c74d400f810e001c01380fd009e022416580650c7218dc35d867901ea048c049842302fe1aac4f88803001e0b6c0ad85b9039d024e20d819b033a0482044c123084e10a40448174810f001c0138161001d009e003804f0cf21344af78113284e48f41b788710e261cc4269802728ca42ac91180f50026049c05290190252024c04381d504a6234490b8983029e02547a180cf22f5053e3298269019e3bdc31c8f3c819f08d41768c25019e060c4344129a1563a02052c04f0cf203d4052819f037e053c31c8e550ae204a20a7ce590ae23b1a052c04f0cf203d40528186824f013c33c81219f2e3e6c0cf8e668227013c33c84d10ea648f4a1390ab244603d401c819d02263e6c0cf8e8a8227067491e8f9681fb013c33c80f501fa488c855923d2bde51940038121024e3aac73481e50225049e0cf8e570ae23aba07ec007009e19e40938e7b01fa410a093c161208640fc2b78efc822718e488940fd83ee40fa054c113009d029683b8173038218e4834400d809e0584006817c8137305c4878c708117345c66e8c51029e11740b8407d809e17ac36986b90aba0f6404586791be215ac074920327be223c42197ae802b03d4207803901ea105400a807c81174ab4027407d8266014e0918d9a802b005407a8405082a048c6bc4015809e1b4c03e83f106c6005421d805302c2059c05482bf059a029415993c3026e0e8cbfa810f07d618dc0da405380fa013c03085eb009e19e400a843b06c60fc413b8139088e0cfc02992bf0b7242e40324053809e19e400a843b06c60fc413b8139088e004c045815b00a6480c03295af0465022e027954d024e004c0b495e128a231da030c0fd009d00561b183f1009e0184383922b038e049c31d804f0da61aec00a81670df9005623586450c761904027801505825ed41d191e301e217cc2a540158da60b44045825b0be617c490c801480c30d8c19f83f10026013c13e82b3055209ec15a812708d60e941d1880302de055c030884307ba1eac2f5819925160d9c0aa80450a81018607a804f024e0fc41b1846b074a200440183a30d76055c42180610136079c84186f90cf25fd40c8d05903ee08da04dc04f0da636e42f581cf23260ea4029809a80c30d8c1f883a3030203d420a80170246004c4168ca31a2e314422e86b500c1055e8fd87c50f5256e41cf93c51c9a36fc71d86790411049e35e815680fb03d4091840b00fa05d420a83f106c6123c0918013196e005c633813319b203d402786bb08d6049c1bf88031e9622e4bc08c0f03f2036c0ca81572672264c4bc827e82bf105407a4091809e1b5406d93c302b60242099c0f5002e048c0999493194504ceb4480f4803f007c8af8ed10366450a08fc79b036903f6369828d026d03961d6804e81c34d5c02740df9d1e418c051c1b320e5028638f871330e2038203cd0192ffa00ec75a401f803e44ec0e08eba803f07dc1184017803e000c00b80070d6e01e4ab8812323fe03f40098e471a2e35146bc845d01be0b4c337818b0416137c0c888bd00721ecc43d817f0fea090203cd50310ed007e12a804e802f01e402781230142007c2f5801681430284027815f254a55ec8f280e50b7d01e609191ff02ea013c2f986d70b4a007c35e80a12a76312421c953908a2055c03c82c10145038e0f28e808143013ca1e936f02b6193a00bc04f043206f400b927d04aa10ec099812323fe05d436b81370c721bd400585c501c6047c2b280a100c9028e16580a32fb109be22b8455184909b611b8e8084d7062c0c68bfe84d345cc8ae97f92011061e0c38edc84cf461c0cf917884cb) (ReplayFast.packedGroup 6 0xb8c147801d00be004c091801f859a06d200ec05f0246008c009815d00ca1d148f1802f002a1dd411c85c30eb239bc04388430d46007c328801d01a6234446d881104e9007603c976b2031004e00984ed0d02017a009c05f02ba046c09180131096003400e404f81761cac83b401d803a07e41629581009e505a00ec02302163c0c003920f0039004e0018013004601cc171801500be048c3d98843120a024c057805b2032518c13640af824602ec83b8fe50e6a024c069929f00b606c481780af1d01024e31b86ab0632261a03ac075024901ce00683430166008c00a805f024657bc136405fabde01cc00a805f0ee602fa039c84301d2039401195ef012602d403983ed02be04da049c0032bde05b404980b72106082474140b781d2169c08095ef03ce07cc421806f26fa02da0f3cdf51bf6081c6fe40e9abde0872072d5ef01c2079c072405f802a1dccace805e814b279c92f405f824603a402f80a481d3048c421874523c608f2039c073000605b48bb882522e103860708014817f03a405f42198ee6005210bc2992b79035668b80d518a100c63a48030841f057c00a8061066501ce0398217032e07d48a5420d802a018449c420b801a0d5205fd05720ce069c83a4021817e0082101c3e700410296052802083e761ec010400f801e00820f3c21f0041078e126802083ab07cc0104103820600820a8c151004105060a08020839f135c010412d825a008205cc0b90041012e0258020819b0334010411d823a0082031c063004100c60188020826f04dc01040db81b600820b5c16b0041072e4ec802083931f9401041bd862e00820d5c95b004106a64378020834b1de40104199911e00820cac539004106462d28020831b0adc0104187873a00820c1c497004106066f8802082fb6024010417ba94e00820bbd80b004105d6a28802082e74a6c0104171aa2200820b7ca7d004105a6952802082cf49440104165a59e00820b0d2030041057e369802082bb1bbc010415b8dda00820acc6790041055e36a802082ab1b5c010414f8bda00820a4c5e70041051e2f1802082871c0c01041338e020082094c6fd0041049e37d802082471be401041218dee008208dc6f50041044e379802082031bc401040fd8d7a008207bc6b9004103a6074906503524152074c1b702f6414a070c01330e10346c418020819f008435c954302b20e72064c0210bc61ae43e48396818300842f186d525aa0cac15b40a99ef20082051d4cf0041027e81a809f1cd639d204fc1e303ba3e2a04dd2e30041024e42e8020802b1e6c00a8792801349c4004945a812303cc0a3809101820082048c0f3298902261af95d28047008c00e4073a2fa450c103917480530684014915080cf092c76d40618f3600548f140598b6e16c4005403ba00e18848b74035848a3b6c9118098805f1e6c00a90b8805b008400681cb0285008e1018006802b016400a803505961d2c3a487470f220a3c16682b500463afc8aa90f921a600b49f688d111b649949a19157005e44f42d885af274e01848a9402f8e261c5c997932b0111008e3a3874b0e92008c054809f00e63a5c765803b27da019c017407381460082017c8d111b649941bb932f01123b941d786191041008e3a3874b0e9216c42d78093005e00a485085b10e8e1d2c3898073004640f2039cf831efe484c0484023804601cc81340939cca026c752409180e6018481e407391ba485c9f690a480c31d9c01190cf1eb501663c88015006a0b2c3a587490e8a1d1c398828f22624314888912d00760b3415a8eb121e606cc88b85b10b5e3e04117912e802b00d400a9080806b008401a8747301500d601a82cb002a1d2c3a287470f22219c0bf867b019241e437c85e30bd6042c79781010006066c0b684b0806b0b2c00a874b0e921d143a3879100b200d480c802107ce05fc33d80c900c20244039837b007101ce88480d11e5501860bf810b007201cc1bd837900c23f3a039c10b02fe447403080728123450c0688f448117003408540358df2219c232803480b31d143a38093004203840bf867b041e032443282cd0bc602442f58101056a042c3a58351061a033c39888351052396c78d8f291e9a022c02c40cf82161d1c7864091887e10ec2f582cb0e961d243a38791059a0ad41a880cf012216c453740cf86f6033c73b40e191360082068c573000d024e3c882cb0e920b3404940cfb13a00a480a40bd80aa4152043c0871d3d028e04c80a310dd027e04f8ee2815343f40d98ea4814b0294741886f0366419a052c2430052076c8294093a08a39ec014903e8123024c048409fa2aa06cc8b6409b9d623b847718ebf1d2e008c01d988e813302640ed80292279026676581a91d7d024e0498ebb03523b2204ac1b322d1024e0ed8029227502468a5916703663b62045c3af0f3902260338148810f43d40d990fa810718c4a0d404f8b721a0201ac04f006a17d203ed4230d0101860098e3f041d015674081b320c900563c8801500a7001c1018019801a007200bce7d0382414a00ac74900421d142e783e6801f06d437c821c801b003409981231b36005c099800d1966013c00680e1001e00549e1816502be127c48a91a70d0254743e88090802b00e400a847901ea013c00786bd01c2194c00681230026051c0c684070b46245c48c88ed11fa)))) (q (q (ReplayFast.packedGroup 6 0x171203ac129000901ce0ab83651c4501c620d80a680db051c05e406782720282007c00f022901960a7807080c705645274061828e4f7a02fc05718bd00260fe800880b7101c1104051801a01bcb4c404b87da03ea023c46b028a20f2022c1492e61010e34080d0807f03440a38159017900560ac818d028e01943b78147002a019201dc00d02ea061c2ae814701ee16842ce934504c6182c6d785ff008d00b61b18155092246cc01681fb021e0c8406386a923ba4a1438b978680670124212400b82b2002a014c48700c5009e36781af0cc6062c35a80f90856047cb1c882900a1007e40688a88013180c02540058066009c0048aad0052009c00680050012007c01f88470229007e00f8ff0806702bc0134029a7460022013c0ef001a00240028ff1028608a4111806f25da4e1400fd05103ae3e8a002c00d001202cc1648009008602b4036860b003e009c7f88029000a18641ba93030076011401991052b7a44aa022c0091fe206fc03a9121042e440201dd11722da20cc8b540058052002402180ad00da608c305803b003e009c7f88005008a4c1403d805b0b5a06c402f8fc9037e00ca02fc1d7222e44c403390f280b7608c0584045803e050a014d23d0052002201dc009243200a6021860b017d009e14780b2803f0024021814709a50026004801f005200ec01390948077002400f81130ca61e1401d804f1b7e01f201dc209035100a6072802300e6000a011c1311fe1007e00480230f0a017c74787850412067c8a38e41003e0214340402380463b7c014922304ba3afa014c0231dbe0404014800880474204011803b03ee418a01dc00924460404911802981ee020c099402383ee03a4011801f800648f400f402380121a04726808500bd0026011805b04ca0024014803b22fe07c476f403b8342065c76a402980b6099400482671db50026004815f024e03dc911400982e60022011c023005201148c3803b1db607940439168808b008c0228061048a06840ed916a80c3021c0144045804600a401dc0930275008e01d84db004601148e0809e808b00ec00680cd041a011405480612315033601d800d1fe2187c1068045844a00da01dc00d1fe2011410c8ecb03ba0834112803700c200ea022c21922d1006e022801b020902a6311861d2019002e06680a903f203f400e80cd02460f04032802f0015007631c801c8153065405480fd03f2508c005802f009d04a60af8159039d047e29f871481f71a0410e40cf82460452058c1870005026604c8f3d1e8207d479a40999e8606b479b40958086033a03dc177006d019e04a932e807b00340594025851e055c012803d269a051c07b80670a4604a2033c025007a01ec0a3855d02ae03dc094828f00ce1a04a138e252841019e037811e807b00940a3815701ee0a3c92a806700de00f405885310251019e033807b051e03ec54d4067851e051c07b8099004a055c3b98745242a04a2012c28f031a009404c83cb024900960c3818100f60a3c06881370b1e009400680c11b6e3dec7484025851e03442c7800d028e03dc9ef828f030e034409b807b004a42bc7484025830200940a380f727be0124033818703c60a3c7bd4067851e061c0688137030201ec0a380f70996019c3408e910d8a3dea09bc14701ee09cc07f93de804b051c07b818703a61ecc9ef81fd03fe0264024802500d201ec1478daf017a3764265901e824b061c0a380f724aa09cc032407b851e01ea08fc527008602c203dc11f21ce01ec0a381570fe64d441918ff8823f061c789818c82375a2402b410d8c72073202cc05910d5042ebb2938481f702646d8816081bf03dc0a380fa807700ec8b44027802a1dcc06f4017802e08640134107901a1e32076c15b0b061aa2070c4ad0285015e0068056815303f40fc828d01520384051846d04262be4ae240cd819a00fc55298232851038e0068036816f02dc07640bd8202061c0c680b720ee038c9004017802e02f2080c02f031902de05b81c1033e41a2076d06501c641da074cebf033e4542072d5a10151033e067969902c10386024804d13c902fec1181868177048c74740b79d0a06fc73f405f8176017c05b81c11dbd02ee8bf916303ca3b5205bc1bf00bd005e00b81a703ee39fa054c11302b648f42c8858101521aa2057c147000502a60268179135a5f3a04cc0f7028e23ba03cc1470406157407b942100f102568dd8e2c8127051c2104087828e4e9c91e80ec810b18ac02540798152012c024937f0e2e1c4c495860480e7048c0c0403389b602cc14782cd05660afc1648fad1f9a3ecc7dc81b700e61db47e993050086497c7eb98231f121d041bd90cf11ba485c9f6824f00660b8c77881872ea901d60e181ad037e3f0c7e59305263e3f3c4198fb480e701cc0df81f51f8101ce7e381a71f89019ea13874b00c9017e8b5819f1d95016e02d805f1d9606dc76a405f83e2076c8b1405ba2f23b6c0e0916880ab04e4083402980ce00a48c382092299013e839804f035a079475f404f9dbe06cc8a840238132453404a8eda803f01fc042819f0219004e006801300be048c3d98023003e4bd49d3804e803f017c091802300aa1d9400f80b280ab0154af79054803b50a42768074802757bc009805f0246007407081b4803b004c02f8123003a56bc0da401d8026017c091811f0606) (q (ReplayFast.packedGroup 6 0x1e0128003002a004c008846b082a006424f8915234e001c645800f2d86003200cc015002607e4008846b0272006408a884880330054009801108d60064003800f2e5a015c04281908033000c64a800f29260032009c01918a2004400e8415002a0064337801301c6009c40684b30139004eab88acf101e269c3fa8087030a004c0bf401d80060082008c003003200446048039003a0054228847b0ffe19bc02d807f011e072402e80e2803b000c6518011802a04e40088471034a028c8f2957b08725cecb8f80a7285204142dd80b901c6207c1c584230e5e077c8204011806e006461a812b0cde004200ac019002a00b400e802f02da00dc61a812b002300443ff80e30082274a01bc19b082a524c0719571084606747c8402f820601f407186532926004600c8c3502561b34406840f0ffe00442159504805b000c00a80218032302200ec021003a55c4021401d8042014400a8027011e05b40fd81391d06007401f4021802a060408180e3004e10d41eb802106c60d2c21a807d0206053c2358139005a13346c386111086167a013c0190f461632010c10303f611ac09c8491086a0d2c01b93010aba047c0c487cd01890056010802702720052013d49301c5008601080258006328a004c0091d1d0066001804515be328c35a818b004e22c445d8019296259ac00380390856475c3fa89b3004a01040718cdd008e35e2013c0450272009c45e8019040a001c06587cd00c1009e0018adf031619bc0778cdd008a328c35a894f23e2017c03280e3008e49ac01381ed03d201fc0d1802e808f095c0fd846f09220d8c0e28707008e58cc19b40658c3602ac6bc402f8006011412b887b15be328c0c5866f0d6a056403287f5008e35e4407802f107d01960ac887b129e184c2fb975327a9017e001894f11fe062c337804505c6039c01c81ed03d2116c1c7832f07f21ffc1d0808106b60e0c0dc90d70219011656f80031946345c22e80451fb6068c9d08082808b062c337820101aa081445e88b301de337445c895711ea469c35a83f124d6039c1b1804501c618a4b6181a32a663512022c0031946124468b943725fe071413c81111a8a12142188126804f05b4013403780e24e82014c0f7026d003607e81cb00ad002674081231d05000e07a800304360024022805f0052023c01b833d186602cc1a1800d184a001c058808880bf5a2402f4045808a5a24071404598a2105423c808702da023c02d80390da2570c08c8acf18661cb401bc037182d00be3c28044801f014c0354009812203f400481cb0235002604780fd012601941dd809f015a04c4002806f030e11c40a0800f0f0a00bc04a869d02460022032ce830782028201bc03d0f36063a019c7a70f9d009e04781ec801305b401b820f2105000e01382010012000c019868101a2000a019c0d10aba03dc0dd814700ca005c03684ef284204046d78df900660302032c0f70252018407f8160801b15740a380f701e605cc002800d00ea18d431c81c701f100363408172800708040458003015e001a001c0531e22000c7814009829206440138009001a045c07140098292043c004400d8292043a004c2010012034429e85470a6205840c3812500ca02fa004c083001201ec06840098402060405288431096032409c800902ea0e9c08896fd01a500262ae814903de002405a8159018605840b5800d0b82082c066831f065201cc72182d1084648b46d78dcb015237e2061c149099a166409e80d6816b052419280b509d61704266859909c10296100813301a1009e06f80268137023c0298e80804f11bc013809b0272080400380af014a000e001808f02da048c7828e8301f6058a04dc05302720804001808f01363a04009813502a208ca013c13902fa0564001802706725a24001818b000e354c063933b0185009e01380e281bf037c0c04101830e03440a3801701ae1664080807881bf1b4406f802901a62034c0296fd137204448f8818709b617f209bc14f0135006e00d8e82820336bc04780f4812b086401785c680a302540808050812b061c09f8095026101460288160803361dc00c401b938e0062006c00d0035042e006810a81ab035400c409181220062044c089003104d60068a1c826700340ea4131801a608a094c00d0ec1023e0478018824f054c00c411f82ae078208cd5db00310456006813482270a7400c410f82ae06f2086c2c700310426006829e81a70034069410582ae0baa080c00d0c1503ee006965a81f30034aef40ef92020062074c00d2f2d0396006945e81b30034b3a40d79dce0062066c1570fe5031eb8180188187586c00c40c1ab92006205fc00d259102f60ab81648177055c92740ad801a02b2059c119003102c606c8018815f035c00c408181020062046c08d003102a60a68018814f003408440858b9e0524035c211010901a60ab806900d608aa04fc00d0776497a01bc00d006e07ac04f40a582ae003400c800302663c440a48a1d04a1028605d8016802b072c0fc855d028e0054068409f80320034047821b035e3a0c0528fe68127194c0be816c810b030c0b6808480bb105402e408782920642042c1a920a9020e006835080fb055c0c1400b801a002a00ad4212a96003434083c12af6608c00a407b8a5e030203ac157028e157407b80f30ad601d40b9898b021a) (ReplayFast.packedGroup 4 0xd0c19e813902e205dc23280f31bc605bc3a688050176157c0a5400d81e600aa002c00101e600140cd8091000100160008091000a003400084192eca4894bac800a801b001400980290002117c64c8005001a5d949608015067203ac0054015800a000422f8c99003a05da006c00d0002117c64c8005002a006400ec06700164e543c04019800a00a4009401586860002009c68104c100463cd82151d090016000845f001a0e6c64c8011281609840038005141e18e412f804e8023001c00880f1039100460038011009a0722008d7cf00c5003e048826a800f0004003813901e602f2003c001007a0d0c16482b3001e1224003922b2e2a0034ab78171025e05ba006c1770001001e007803d057e000404880071032042c06e8177289e11940798054800f0004003803d067a036416680770019003e0008007001e01bc05692f301e60012007c0010122001c01e833d059a03640058343025201fc00780010122001c01e834302520cf406c807f007642aa007c03b000600041a1809100a6044c04c80cf047d003602583ed030e5e72005c58d0006041a003c11d000300442358013000e0694000800b103e025c0714001802600542288007002211ac0d2800d01b6064c3e0806902d2138c40f81490002023c124801e801b004c00381ab0105))) (q (ReplayFast.packedGroup 3 0xd0c0084013801e00340e68159011e18bc0038001027205c40bb810f0e9a36bc09680ed0065003e001800d000200140bd800703b2003c06881090cde004c0898f048027003c3378007000a00340ec800102f60344084833901ca006a007c007001e01f40b6808f1d05003e0008007000a0744070800f000221ac00381490b6204840478034801f0004246886b001a059c02c85ab04b10036000811d0006004c000800502f6003400a841d1812000c007866f000a001c7cc8e67011e02340ac8c63065e31b200ac00f000a3e42007c003001e0002006c00d0001004e000800d0006103c20b8001000a05ec5ff8c630316) (q (ReplayFast.packedGroup 2 0x373404d8079016d0026006800a800b05242e7800f0ca6001c04780088007000c008800f001a001400380010672004c25681230016035c734815901d206640294013802200140038022800700040878003001e048c000800502f6001c0c081490226023c72a40118006003c00681cd02b2023c00380010026) (ReplayFast.packedGroup 0 0xf500020474001800f000e00140048159011e005c6d780490062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38918 : (runProg 6 (evenMask 217) (s38918,get4 s38918 0) p38918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h56 h60 h63 h64 h76 h80 h88 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z2979 126),Z7323,(R u1 Z3 1)⟩,⟨Z671,(R (R (R Z4106 u56 56) u76 76) u120 120),Z671,Z671⟩,⟨Z1421,Z5061,Z1421,Z1421⟩,⟨(R u109 Z2122 109),(R (R Z6333 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z146,Z3339,(R (R (R Z7467 u16 16) u64 64) u80 80),Z146⟩,⟨Z980,Z4328,Z980,Z980⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5218 u56 56) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z6785 u16 16) u80 80),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩⟩,⟨⟨Z292,Z3572,(R Z7611 u64 64),Z292⟩,⟨(R u88 Z1133 88),(R (R Z4608 u56 56) u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1825,Z5434,Z1825,Z1825⟩,⟨(R Z2485 u80 80),(R (R Z6937 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z459,Z3793,Z7809,Z459⟩,⟨Z1330,(R Z4911 u76 76),Z1330,Z1330⟩,⟨Z1951,Z5674,Z1951,Z1951⟩,⟨(R u113 Z2617 113),(R Z7127 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3049 u124 124),(R (R Z7407 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z747 u16 16),Z4156,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1461 u124 124),Z5096,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2199,Z6410,Z2199,Z2199⟩⟩,⟨⟨Z173,Z3395,(R (R (R Z7485 u16 16) u64 64) u80 80),Z173⟩,⟨Z1005,Z4384,Z1005,Z1005⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5263,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2321 109),Z6811,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3620,(R Z7711 u64 64),(R Z323 u39 39)⟩,⟨(R u88 Z1179 88),(R Z4741 u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1845,Z5476,Z1845,Z1845⟩,⟨(R u113 Z2513 113),Z6955,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3854,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1353,(R Z4940 u76 76),Z1353,Z1353⟩,⟨Z1974,Z5774,Z1974,Z1974⟩,⟨(R u49 Z2693 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u60 Z3078 60) u64 64),(R (R Z7435 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4210,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1487 93),Z5127,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2231,(R Z6626 u64 64),Z2231,Z2231⟩⟩,⟨⟨(R u65 Z226 65),Z3456,Z7519,(R u65 Z226 65)⟩,⟨(R u88 Z1028 88),Z4470,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1712,Z5340,Z1712,Z1712⟩,⟨(R u109 Z2364 109),Z6848,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3674,Z7742,(R u103 Z345 103)⟩,⟨(R u88 Z1235 88),Z4787,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1861,Z5536,Z1861,Z1861⟩,⟨(R u49 Z2531 49),Z7003,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z555,(R Z3973 u76 76),Z555,Z555⟩,⟨Z1383,(R Z4970 u76 76),Z1383,Z1383⟩,⟨(R u103 Z2022 103),(R (R Z6042 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2759 u62 62),Z7248,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7451 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z930,Z4254,Z930,Z930⟩,⟨(R u93 Z1528 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2251,(R (R Z6733 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z269,Z3503,Z7547,Z269⟩,⟨Z1091,Z4536,Z1091,Z1091⟩,⟨(R Z1788 u39 39),Z5376,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2456 u64 64),(R Z6880 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u88 Z391 88),Z3735,Z7774,(R u88 Z391 88)⟩,⟨Z1278,Z4838,Z1278,Z1278⟩,⟨(R u109 Z1906 109),Z5608,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2579 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z579,(R Z4064 u76 76),Z579,Z579⟩,⟨Z1404,(R Z5006 u76 76),Z1404,Z1404⟩,⟨(R u103 Z2057 103),Z6226,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u49 Z2895 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 (R u60 Z3000 60) 63),Z7372,(R u65 Z19 65)⟩,⟨(R Z695 u16 16),Z4123,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1426 60),(R (R Z5069 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u42 Z2150 42),(R (R Z6342 u16 16) u80 80),(R u42 Z2150 42),(R u42 Z2150 42)⟩⟩,⟨⟨Z152,Z3357,(R (R Z7471 u16 16) u80 80),Z152⟩,⟨Z985,Z4336,Z985,Z985⟩,⟨(R u93 Z1580 93),Z5230,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2298 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z296,Z3591,Z7689,Z296⟩,⟨Z1140,(R (R Z4679 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1829,Z5443,Z1829,Z1829⟩,⟨(R u49 Z2491 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z471,Z3810,(R Z7831 u64 64),Z471⟩,⟨Z1337,(R (R (R Z4917 u56 56) u76 76) u120 120),Z1337,Z1337⟩,⟨Z1957,(R (R Z5694 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u60 Z2643 60),Z7182,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u60 Z3056 60),(R (R Z7412 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z771 u80 80),(R (R Z4174 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5103,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2212,(R Z6446 u64 64),Z2212,Z2212⟩⟩,⟨⟨Z186,Z3422,Z7490,Z186⟩,⟨(R u88 Z1016 88),Z4404,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1645,Z5272,Z1645,Z1645⟩,⟨(R (R u109 Z2328 109) u125 125),Z6830,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z329,Z3639,Z7720,Z329⟩,⟨(R u88 Z1183 88),Z4754,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1849,(R (R Z5499 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2517 113),Z6964,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z516,Z3861,Z516,Z516⟩,⟨Z1357,(R (R (R Z4948 u56 56) u76 76) u120 120),Z1357,Z1357⟩,⟨(R u103 Z2006 103),(R (R Z5803 u56 56) u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2714 113),Z7205,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 Z3198 126),(R (R Z7439 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z900,Z4216,Z900,Z900⟩,⟨(R u93 Z1493 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2237,Z6658,Z2237,Z2237⟩⟩,⟨⟨Z244,Z3463,Z7524,Z244⟩,⟨(R u88 Z1032 88),Z4495,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1735,(R (R Z5348 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6853,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z354,Z3691,Z7748,Z354⟩,⟨(R u88 Z1244 88),(R (R Z4795 u56 56) u120 120),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1865,(R (R Z5547 u56 56) u120 120),Z1865,Z1865⟩,⟨(R u113 Z2551 113),Z7016,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3991,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1389,(R Z4979 u76 76),Z1389,Z1389⟩,⟨(R u103 Z2027 103),Z6078,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u126 Z2777 126),(R Z7264 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,(R (R Z7455 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z934,Z4270,Z934,Z934⟩,⟨(R u93 Z1532 93),Z5198,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u42 Z2255 42),Z6756,(R u42 Z2255 42),(R u42 Z2255 42)⟩⟩,⟨⟨Z277,Z3512,Z7554,Z277⟩,⟨Z1112,Z4554,Z1112,Z1112⟩,⟨(R u103 Z1797 103),(R (R Z5386 u56 56) u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6902 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z401 u80 80),Z3756,(R Z7781 u64 64),(R Z401 u80 80)⟩,⟨(R u93 Z1292 93),(R (R Z4855 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1924,(R (R Z5621 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u49 Z2589 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4078 u76 76),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1409,(R Z5015 u76 76),Z1409,Z1409⟩,⟨(R u103 Z2063 103),Z6262,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u113 Z2921 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z3009 60),(R (R Z7398 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z718 u80 80),Z4138,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1430,Z5078,Z1430,Z1430⟩,⟨(R u42 Z2158 42),Z6358,(R u42 Z2158 42),(R u42 Z2158 42)⟩⟩,⟨⟨Z160,Z3375,(R (R Z7476 u16 16) u80 80),Z160⟩,⟨Z991,Z4352,Z991,Z991⟩,⟨(R u93 Z1591 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2306 45),Z6793,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z300,Z3596,(R Z7696 u64 64),Z300⟩,⟨Z1161,(R (R Z4696 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1833,(R (R Z5450 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2505 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u42 Z478 42),Z3817,(R Z7852 u64 64),(R u42 Z478 42)⟩,⟨Z1344,(R Z4926 u76 76),Z1344,Z1344⟩,⟨Z1963,(R (R Z5713 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2670,(R (R Z7191 u16 16) u80 80),Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u60 Z3066 60),(R (R Z7416 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z776,Z4194,Z776,Z776⟩,⟨(R u29 Z1473 29),Z5110,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2220,Z6518,Z2220,Z2220⟩⟩,⟨⟨(R Z191 u76 76),Z3433,Z7495,(R Z191 u76 76)⟩,⟨(R u88 Z1020 88),Z4426,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5298,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2333 45),(R Z6838 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z334,Z3645,(R Z7731 u64 64),Z334⟩,⟨Z1192,Z4758,Z1192,Z1192⟩,⟨Z1853,Z5515,Z1853,Z1853⟩,⟨Z2522,Z6990,Z2522,Z2522⟩⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,⟨Z1362,(R Z4956 u76 76),Z1362,Z1362⟩,⟨(R u103 Z2010 103),Z5974,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2731 u125 125),Z7219,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨Z87,(R u126 (R Z3205 u125 125) 126),(R (R (R Z7443 u16 16) u64 64) u80 80),Z87⟩,⟨Z906,Z4231,Z906,Z906⟩,⟨Z1500,(R (R Z5144 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2241,Z6694,Z2241,Z2241⟩⟩,⟨⟨Z257,Z3488,Z7529,Z257⟩,⟨Z1039,(R (R Z4499 u56 56) u120 120),Z1039,Z1039⟩,⟨(R Z1759 u106 106),Z5357,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6860,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3712,(R Z7758 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R u88 Z1251 88) u120 120),(R (R Z4809 u56 56) u120 120),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z1869,Z5572,Z1869,Z1869⟩,⟨(R u113 Z2555 113),Z7028,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z563 u76 76),Z4015,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1393,(R Z4985 u76 76),Z1393,Z1393⟩,⟨Z2041,Z6146,Z2041,Z2041⟩,⟨Z2787,(R Z7271 u64 64),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3321,(R (R Z7459 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z958,Z4278,Z958,Z958⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5204 u56 56) u120 120),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u60 Z2259 60),Z6770,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z284,Z3531,Z7582,Z284⟩,⟨(R Z1117 u24 24),(R (R Z4573 u56 56) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1815,Z5418,Z1815,Z1815⟩,⟨Z2469,Z6911,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z421 1),Z3761,Z7797,(R u1 Z421 1)⟩,⟨Z1309,(R (R Z4872 u56 56) u120 120),Z1309,Z1309⟩,⟨Z1940,Z5653,Z1940,Z1940⟩,⟨(R u113 Z2603 113),Z7082,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4086 u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1413,(R Z5024 u76 76),Z1413,Z1413⟩,⟨Z2071,(R (R Z6306 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u113 Z2939 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3045,(R (R Z7403 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z722,Z4151,Z722,Z722⟩,⟨Z1440,Z5088,Z1440,Z1440⟩,⟨Z2189,Z6378,Z2189,Z2189⟩⟩,⟨⟨Z164,Z3385,(R (R Z7481 u16 16) u80 80),Z164⟩,⟨Z998,(R (R Z4356 u56 56) u120 120),Z998,Z998⟩,⟨(R (R Z1628 u24 24) u64 64),Z5253,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2315 109),Z6807,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z308,Z3616,Z7706,Z308⟩,⟨(R Z1172 u24 24),(R Z4736 u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1837,Z5464,Z1837,Z1837⟩,⟨(R u113 Z2509 113),Z6950,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3824,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1348,(R Z4932 u76 76),Z1348,Z1348⟩,⟨Z1969,Z5738,Z1969,Z1969⟩,⟨(R Z2678 u124 124),(R (R Z7195 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u60 Z3073 60) u64 64),(R (R Z7420 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4202,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5118,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2224,Z6558,Z2224,Z2224⟩⟩,⟨⟨(R u1 Z195 1),Z3451,Z7515,(R u1 Z195 1)⟩,⟨Z1024,Z4434,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5322,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2357 109),Z6842,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3652,Z7735,(R u103 Z341 103)⟩,⟨(R u88 Z1229 88),Z4773,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1857,Z5526,Z1857,Z1857⟩,⟨(R u49 Z2526 49),Z6994,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z538,Z3883,Z538,Z538⟩,⟨Z1370,(R (R (R Z4962 u56 56) u76 76) u120 120),Z1370,Z1370⟩,⟨(R u103 Z2015 103),Z6006,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2755 u56 56) u62 62),Z7242,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 (R Z3209 u125 125) 126),(R (R Z7447 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z923,(R (R Z4237 u56 56) u120 120),Z923,Z923⟩,⟨(R u29 Z1505 29),Z5160,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 (R u42 Z2245 42) 60),Z6722,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩⟩,⟨⟨Z263,Z3496,Z7536,Z263⟩,⟨(R u93 Z1077 93),Z4518,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1763 u106 106),Z5367,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6866,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z380,Z3718,Z7769,Z380⟩,⟨(R u29 Z1255 29),(R (R Z4822 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z1880 45),Z5593,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2575,Z7062,Z2575,Z2575⟩⟩,⟨⟨Z569,(R Z4050 u76 76),Z569,Z569⟩,⟨Z1400,(R Z4996 u76 76),Z1400,Z1400⟩,⟨(R (R Z2051 u39 39) u56 56),Z6190,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u103 Z2829 103),(R Z7282 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3328,(R (R Z7463 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z967,(R (R Z4300 u56 56) u120 120),Z967,Z967⟩,⟨(R u29 Z1556 29),Z5212,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2273,(R (R Z6780 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨Z288,Z3542,(R Z7596 u64 64),Z288⟩,⟨(R u88 Z1122 88),Z4600,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1821,Z5425,Z1821,Z1821⟩,⟨Z2478,(R (R Z6932 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z441 65),Z3765,(R Z7802 u64 64),(R u65 Z441 65)⟩,⟨Z1321,(R Z4906 u76 76),Z1321,Z1321⟩,⟨Z1947,(R (R Z5659 u56 56) u120 120),Z1947,Z1947⟩,⟨(R u113 Z2613 113),Z7088,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4100 u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1417 60),(R (R (R Z5047 u56 56) u76 76) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6318 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u60 Z2950 60),Z7313,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z2990 126),Z7345,(R u1 Z4 1)⟩,⟨(R Z692 u16 16),(R (R (R Z4107 u56 56) u76 76) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1422 60),Z5062,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2128 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨Z147,Z3351,(R (R Z7468 u16 16) u80 80),Z147⟩,⟨Z982,Z4331,Z982,Z982⟩,⟨(R u29 Z1567 29),Z5224,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6786 u16 16) u80 80),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩⟩,⟨⟨Z293,Z3574,Z7612,Z293⟩,⟨(R u88 Z1134 88),Z4676,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1826,Z5437,Z1826,Z1826⟩,⟨(R Z2486 u80 80),(R (R Z6938 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z460,Z3794,(R Z7811 u64 64),Z460⟩,⟨Z1333,(R Z4912 u76 76),Z1333,Z1333⟩,⟨Z1953,Z5675,Z1953,Z1953⟩,⟨Z2626,(R Z7157 u64 64),Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3050 u124 124) u127 127),(R (R Z7408 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z748 u16 16),Z4167,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5097,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2209,Z6422,Z2209,Z2209⟩⟩,⟨⟨Z177,Z3397,(R (R Z7486 u16 16) u80 80),Z177⟩,⟨Z1009,Z4386,Z1009,Z1009⟩,⟨(R u88 Z1637 88),(R (R Z5264 u56 56) u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2322 109),Z6812,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3632,Z7716,(R Z325 u39 39)⟩,⟨(R u88 Z1180 88),(R Z4742 u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1846,(R (R Z5477 u56 56) u120 120),Z1846,Z1846⟩,⟨(R u113 Z2514 113),Z6956,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z512,Z3858,Z512,Z512⟩,⟨Z1354,(R Z4941 u76 76),Z1354,Z1354⟩,⟨Z1975,(R (R Z5775 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u49 Z2694 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 Z3195 126),(R (R Z7436 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4212,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1489 93),Z5129,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2232,Z6630,Z2232,Z2232⟩⟩,⟨⟨(R u65 Z227 65),Z3458,Z7520,(R u65 Z227 65)⟩,⟨Z1029,Z4472,Z1029,Z1029⟩,⟨(R u42 Z1723 42),Z5341,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6849,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u103 Z346 103),Z3675,Z7745,(R u103 Z346 103)⟩,⟨(R u88 Z1238 88),Z4788,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1862,Z5537,Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z7010,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z556,(R Z3975 u76 76),Z556,Z556⟩,⟨Z1384,(R Z4973 u76 76),Z1384,Z1384⟩,⟨(R u103 Z2024 103),Z6046,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z2760 u56 56) u62 62),Z7249,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 (R Z3237 u61 61) 63),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨Z931,Z4258,Z931,Z931⟩,⟨(R u93 Z1529 93),Z5195,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u60 Z2252 60),Z6738,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z270,Z3505,Z7550,Z270⟩,⟨Z1095,(R (R Z4538 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1789,Z5377,Z1789,Z1789⟩,⟨(R Z2457 u16 16),(R Z6882 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z392,Z3737,(R Z7775 u64 64),Z392⟩,⟨(R u93 Z1281 93),Z4840,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5612,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2586 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z580,(R Z4070 u76 76),Z580,Z580⟩,⟨Z1406,(R Z5007 u76 76),Z1406,Z1406⟩,⟨(R u103 Z2058 103),(R Z6230 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u49 Z2907 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 (R u60 Z3004 60) 63),(R Z7376 u64 64),(R u65 Z20 65)⟩,⟨Z696,Z4124,Z696,Z696⟩,⟨Z1427,Z5073,Z1427,Z1427⟩,⟨(R u42 Z2151 42),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩⟩,⟨⟨Z156,Z3359,(R (R Z7472 u16 16) u80 80),Z156⟩,⟨Z986,Z4346,Z986,Z986⟩,⟨(R u93 Z1581 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2299 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z297,Z3593,Z7691,Z297⟩,⟨Z1146,(R (R Z4680 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1830,Z5445,Z1830,Z1830⟩,⟨(R u49 Z2494 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u42 Z472 42),Z3811,(R Z7832 u64 64),(R u42 Z472 42)⟩,⟨Z1341,(R Z4921 u76 76),Z1341,Z1341⟩,⟨Z1960,(R (R Z5698 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u60 Z2648 60),(R Z7187 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u60 Z3060 60),(R (R Z7413 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z772 u80 80),(R (R Z4175 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1468 29),Z5104,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2217,Z6494,Z2217,Z2217⟩⟩,⟨⟨(R Z188 u76 76),Z3424,Z7491,(R Z188 u76 76)⟩,⟨Z1017,(R (R Z4406 u56 56) u120 120),Z1017,Z1017⟩,⟨(R u88 Z1647 88),(R (R Z5273 u56 56) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2329,Z6831,Z2329,Z2329⟩⟩,⟨⟨(R u103 Z330 103),Z3641,(R Z7722 u64 64),(R u103 Z330 103)⟩,⟨(R u88 Z1184 88),Z4755,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1850,Z5510,Z1850,Z1850⟩,⟨(R u113 Z2518 113),Z6984,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z517,Z3864,Z517,Z517⟩,⟨Z1358,(R Z4952 u76 76),Z1358,Z1358⟩,⟨(R u103 Z2007 103),(R (R Z5807 u56 56) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2719 113),Z7208,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z3199 126),(R (R Z7440 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z901,Z4218,Z901,Z901⟩,⟨(R u93 Z1494 93),Z5139,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2238,Z6666,Z2238,Z2238⟩⟩,⟨⟨Z247,Z3464,Z7525,Z247⟩,⟨(R u88 Z1033 88),Z4496,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1750,Z5352,Z1750,Z1750⟩,⟨(R u45 Z2386 45),(R Z6855 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z357,Z3707,Z7751,Z357⟩,⟨(R u88 Z1248 88),Z4799,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1866,Z5553,Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z7017,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3992,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1390,(R Z4980 u76 76),Z1390,Z1390⟩,⟨(R u103 Z2028 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u126 Z2778 126),Z7265,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3318,(R (R Z7456 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z936,Z4274,Z936,Z936⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5199,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u60 (R u42 Z2256 42) 60),(R Z6763 u64 64),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩⟩,⟨⟨Z281,Z3527,Z7555,Z281⟩,⟨Z1113,Z4555,Z1113,Z1113⟩,⟨(R u103 Z1798 103),Z5403,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6903,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z406,Z3758,(R Z7786 u64 64),Z406⟩,⟨(R u93 Z1293 93),Z4859,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1930,Z5638,Z1930,Z1930⟩,⟨(R u49 Z2590 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4080 u76 76),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1410,(R Z5016 u76 76),Z1410,Z1410⟩,⟨(R u103 Z2065 103),Z6270,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u113 Z2927 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3016 63),(R (R Z7400 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z719 u80 80),Z4143,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u60 Z1431 60),Z5079,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u42 Z2159 42),Z6362,(R u42 Z2159 42),(R u42 Z2159 42)⟩⟩,⟨⟨Z161,Z3378,(R (R Z7477 u16 16) u80 80),Z161⟩,⟨Z992,(R (R Z4353 u56 56) u120 120),Z992,Z992⟩,⟨(R u93 Z1593 93),Z5247,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6795,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z302,Z3613,Z7697,Z302⟩,⟨Z1165,(R Z4733 u76 76),Z1165,Z1165⟩,⟨Z1834,Z5455,Z1834,Z1834⟩,⟨(R u113 Z2506 113),Z6946,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z491,Z3820,Z491,Z491⟩,⟨Z1345,(R Z4927 u76 76),Z1345,Z1345⟩,⟨Z1966,Z5719,Z1966,Z1966⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7192 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u60 Z3067 60),(R (R Z7417 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z830,Z4196,Z830,Z830⟩,⟨(R u29 Z1474 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2221,Z6538,Z2221,Z2221⟩⟩,⟨⟨(R Z192 u76 76),Z3434,(R Z7500 u64 64),(R Z192 u76 76)⟩,⟨(R u88 Z1021 88),Z4428,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5299 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6839,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩⟩,⟨⟨(R u103 Z335 103),Z3647,(R Z7732 u64 64),(R u103 Z335 103)⟩,⟨Z1193,Z4759,Z1193,Z1193⟩,⟨Z1854,Z5516,Z1854,Z1854⟩,⟨(R u49 Z2523 49),(R Z6991 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z531,Z3880,Z531,Z531⟩,⟨Z1365,(R Z4957 u76 76),Z1365,Z1365⟩,⟨(R u103 Z2011 103),Z5978,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2734,Z7221,Z2734,Z2734⟩⟩⟩,⟨⟨⟨Z88,(R u126 (R Z3206 u125 125) 126),(R (R Z7444 u16 16) u80 80),Z88⟩,⟨Z907,Z4232,Z907,Z907⟩,⟨(R u29 Z1501 29),Z5148,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2242,Z6714,Z2242,Z2242⟩⟩,⟨⟨Z258,Z3489,(R Z7530 u64 64),Z258⟩,⟨(R u29 Z1044 29),(R (R Z4500 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1760 u106 106),Z5358,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u109 Z2409 109),Z6861,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3713,(R Z7765 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R u88 Z1252 88) u120 120),Z4814,(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨Z1870,(R (R Z5573 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u113 Z2556 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z564,(R (R Z4034 u56 56) u120 120),Z564,Z564⟩,⟨Z1394,(R Z4986 u76 76),Z1394,Z1394⟩,⟨Z2043,(R (R Z6174 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u63 Z2802 63),Z7272,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3323,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z959,Z4294,Z959,Z959⟩,⟨Z1553,Z5208,Z1553,Z1553⟩,⟨Z2260,Z6771,Z2260,Z2260⟩⟩,⟨⟨Z285,Z3533,(R Z7587 u64 64),Z285⟩,⟨(R Z1118 u24 24),(R (R Z4575 u56 56) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1818,Z5419,Z1818,Z1818⟩,⟨Z2472,(R (R Z6917 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z429,Z3762,Z7798,Z429⟩,⟨Z1315,(R (R Z4890 u56 56) u120 120),Z1315,Z1315⟩,⟨Z1943,Z5654,Z1943,Z1943⟩,⟨(R u113 Z2604 113),Z7084,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4087 u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1414,(R (R (R Z5025 u56 56) u76 76) u120 120),Z1414,Z1414⟩,⟨Z2074,(R (R Z6309 u16 16) u80 80),Z2074,Z2074⟩,⟨(R Z2942 u125 125),Z7307,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3046 u124 124) u127 127),(R (R Z7404 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z724,Z4152,Z724,Z724⟩,⟨Z1441,Z5090,Z1441,Z1441⟩,⟨Z2191,Z6386,Z2191,Z2191⟩⟩,⟨⟨Z165,Z3390,(R (R (R Z7482 u16 16) u64 64) u80 80),Z165⟩,⟨Z999,Z4370,Z999,Z999⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5254 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2317 109),Z6808,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z314,Z3617,Z7707,Z314⟩,⟨(R u88 Z1175 88),(R Z4737 u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1838,Z5467,Z1838,Z1838⟩,⟨(R u113 Z2510 113),Z6952,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3825,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1349,(R (R (R Z4933 u56 56) u76 76) u120 120),Z1349,Z1349⟩,⟨Z1971,(R (R Z5739 u56 56) u120 120),Z1971,Z1971⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7196 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u60 Z3075 60) u64 64),(R (R Z7421 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4203,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1484 93),Z5121,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2225,(R Z6566 u64 64),Z2225,Z2225⟩⟩,⟨⟨(R u1 Z200 1),Z3452,Z7516,(R u1 Z200 1)⟩,⟨Z1025,Z4450,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5323 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6845,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u103 Z342 103),Z3653,Z7738,(R u103 Z342 103)⟩,⟨(R u88 Z1230 88),Z4774,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1858,Z5527,Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z6995,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z550,Z3885,Z550,Z550⟩,⟨Z1376,(R Z4967 u76 76),Z1376,Z1376⟩,⟨(R u103 Z2016 103),Z6018,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2756 u56 56) u62 62),Z7245,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7448 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z924,(R (R Z4238 u56 56) u120 120),Z924,Z924⟩,⟨(R u29 Z1506 29),(R (R Z5161 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u42 Z2246 42),Z6724,(R u42 Z2246 42),(R u42 Z2246 42)⟩⟩,⟨⟨Z264,Z3498,Z7537,Z264⟩,⟨(R u93 Z1082 93),Z4531,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,Z5368,Z1765,Z1765⟩,⟨(R u109 Z2421 109),(R Z6868 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u88 Z382 88),Z3719,Z7770,(R u88 Z382 88)⟩,⟨(R u29 Z1260 29),Z4828,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1894 u39 39),(R (R Z5594 u56 56) u120 120),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2576 49),(R Z7067 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z573,(R Z4051 u76 76),Z573,Z573⟩,⟨Z1401,(R Z4997 u76 76),Z1401,Z1401⟩,⟨(R Z2052 u39 39),Z6202,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2832 103),(R (R Z7293 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3333,(R (R Z7464 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z970,Z4314,Z970,Z970⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5213,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6782 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z289,Z3559,Z7597,Z289⟩,⟨(R u88 Z1124 88),(R (R Z4605 u56 56) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1822,Z5426,Z1822,Z1822⟩,⟨Z2482,(R (R Z6933 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z446 65),Z3767,Z7803,(R u65 Z446 65)⟩,⟨Z1322,(R Z4907 u76 76),Z1322,Z1322⟩,⟨Z1948,Z5663,Z1948,Z1948⟩,⟨(R u113 Z2614 113),Z7089,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4103 u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1418,Z5058,Z1418,Z1418⟩,⟨(R u45 (R u42 Z2089 42) 45),(R (R Z6322 u16 16) u80 80),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨(R u42 Z2956 42),Z7314,(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z2996 u106 106) u124 124),(R Z7352 u64 64),(R u1 Z12 1)⟩,⟨(R Z693 u16 16),(R (R (R Z4108 u56 56) u76 76) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 Z1423 60),Z5064,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2133 u106 106),(R (R Z6338 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩⟩,⟨⟨Z148,Z3352,(R (R Z7469 u16 16) u80 80),Z148⟩,⟨Z983,Z4332,Z983,Z983⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5226,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z6787 u16 16) u80 80),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩⟩,⟨⟨Z294,Z3575,(R Z7622 u64 64),Z294⟩,⟨(R u88 Z1135 88),(R (R Z4677 u56 56) u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1827,Z5438,Z1827,Z1827⟩,⟨(R Z2487 u80 80),(R (R Z6939 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z465,Z3799,Z7820,Z465⟩,⟨Z1335,(R Z4915 u76 76),Z1335,Z1335⟩,⟨Z1954,(R (R Z5676 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2628,(R (R Z7173 u16 16) u80 80),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u60 Z3054 60),(R (R Z7409 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z750,Z4170,Z750,Z750⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5098 u56 56) u120 120),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2210,Z6426,Z2210,Z2210⟩⟩,⟨⟨Z179,Z3399,(R (R (R Z7487 u16 16) u64 64) u80 80),Z179⟩,⟨(R Z1010 u24 24),Z4400,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u88 Z1641 88),Z5268,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2324 109),(R Z6817 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z326 u39 39),Z3633,(R Z7717 u64 64),(R Z326 u39 39)⟩,⟨(R u88 Z1181 88),(R Z4745 u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1847,Z5494,Z1847,Z1847⟩,⟨(R u113 Z2515 113),Z6957,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z513,Z3859,Z513,Z513⟩,⟨Z1355,(R Z4942 u76 76),Z1355,Z1355⟩,⟨Z1976,(R (R Z5779 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z7202,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u126 Z3196 126),(R (R Z7437 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z883,Z4213,Z883,Z883⟩,⟨(R u93 Z1490 93),Z5132,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2235,Z6638,Z2235,Z2235⟩⟩,⟨⟨(R u65 Z232 65),Z3460,(R Z7521 u64 64),(R u65 Z232 65)⟩,⟨Z1030,Z4491,Z1030,Z1030⟩,⟨Z1724,Z5342,Z1724,Z1724⟩,⟨Z2382,Z6850,Z2382,Z2382⟩⟩,⟨⟨Z347,Z3689,Z7746,Z347⟩,⟨(R u88 Z1239 88),Z4789,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1863,(R (R Z5538 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z7013,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z557,(R Z3976 u76 76),Z557,Z557⟩,⟨Z1385,(R Z4974 u76 76),Z1385,Z1385⟩,⟨(R u103 Z2025 103),Z6062,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u126 Z2768 126),Z7251,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u126 Z3306 126),(R (R Z7453 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z932,Z4262,Z932,Z932⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5196,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u42 Z2253 42),(R Z6747 u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩⟩,⟨⟨Z275,Z3506,(R Z7551 u64 64),Z275⟩,⟨Z1101,(R (R Z4539 u56 56) u120 120),Z1101,Z1101⟩,⟨(R Z1791 u39 39),(R (R Z5378 u56 56) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6883 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u88 Z395 88),Z3738,Z7776,(R u88 Z395 88)⟩,⟨(R u93 Z1286 93),(R (R Z4845 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5613 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2587 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z581,(R Z4074 u76 76),Z581,Z581⟩,⟨Z1407,(R (R (R Z5008 u56 56) u76 76) u120 120),Z1407,Z1407⟩,⟨(R u103 Z2060 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u49 Z2908 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 (R u60 Z3005 60) 63),(R Z7382 u64 64),(R u65 Z21 65)⟩,⟨Z714,Z4126,Z714,Z714⟩,⟨(R u60 Z1428 60),Z5075,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u42 Z2156 42),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u42 Z2156 42),(R u42 Z2156 42)⟩⟩,⟨⟨Z158,Z3366,(R (R (R Z7473 u16 16) u64 64) u80 80),Z158⟩,⟨Z988,Z4347,Z988,Z988⟩,⟨(R u93 Z1582 93),Z5236,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2302 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z298,Z3594,Z7694,Z298⟩,⟨Z1148,(R (R Z4694 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1831,Z5448,Z1831,Z1831⟩,⟨(R u49 Z2495 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u42 Z475 42),Z3813,(R Z7841 u64 64),(R u42 Z475 42)⟩,⟨Z1342,(R Z4923 u76 76),Z1342,Z1342⟩,⟨Z1961,Z5711,Z1961,Z1961⟩,⟨(R Z2651 u56 56),(R (R Z7188 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u60 Z3061 60),(R (R Z7414 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z773 u80 80),(R (R Z4176 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1469 29),Z5106,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2218,Z6506,Z2218,Z2218⟩⟩,⟨⟨(R Z189 u76 76),Z3427,Z7492,(R Z189 u76 76)⟩,⟨Z1018,(R (R Z4408 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u88 Z1650 88),Z5279,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6833,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩⟩,⟨⟨Z331,Z3642,(R Z7726 u64 64),Z331⟩,⟨Z1186,Z4756,Z1186,Z1186⟩,⟨Z1851,Z5511,Z1851,Z1851⟩,⟨(R u113 Z2519 113),Z6986,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z518,Z3866,Z518,Z518⟩,⟨Z1359,(R Z4953 u76 76),Z1359,Z1359⟩,⟨(R u103 Z2008 103),(R (R Z5853 u56 56) u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2720 113),Z7209,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z3200 126),(R (R Z7441 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z904,Z4219,Z904,Z904⟩,⟨(R u93 Z1496 93),Z5142,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2239,(R Z6670 u64 64),Z2239,Z2239⟩⟩,⟨⟨Z249,Z3465,Z7526,Z249⟩,⟨(R u88 Z1034 88),(R (R Z4497 u56 56) u120 120),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1751,Z5353,Z1751,Z1751⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6856,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z360,Z3708,(R Z7753 u64 64),Z360⟩,⟨(R (R u88 Z1249 88) u120 120),Z4800,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1867,Z5554,Z1867,Z1867⟩,⟨(R u113 Z2553 113),Z7020,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4008,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1391,(R Z4981 u76 76),Z1391,Z1391⟩,⟨(R u103 Z2029 103),Z6114,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u126 Z2780 126),Z7266,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3319,(R (R Z7457 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z941,Z4275,Z941,Z941⟩,⟨(R u93 Z1534 93),Z5202,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u42 Z2257 42),(R (R Z6764 u16 16) u80 80),(R u42 Z2257 42),(R u42 Z2257 42)⟩⟩,⟨⟨Z282,Z3528,(R Z7556 u64 64),Z282⟩,⟨Z1114,Z4567,Z1114,Z1114⟩,⟨(R u103 Z1808 103),(R (R Z5404 u56 56) u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2466,Z6904,Z2466,Z2466⟩⟩,⟨⟨(R u1 Z408 1),Z3759,(R Z7795 u64 64),(R u1 Z408 1)⟩,⟨Z1304,Z4863,Z1304,Z1304⟩,⟨Z1936,(R (R Z5639 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u49 Z2591 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4083 u76 76),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1411,(R (R (R Z5017 u56 56) u76 76) u120 120),Z1411,Z1411⟩,⟨Z2067,(R (R Z6294 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u113 Z2928 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3018 63),(R (R Z7401 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z4146,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1432 60),Z5083,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u42 Z2160 42),Z6366,(R u42 Z2160 42),(R u42 Z2160 42)⟩⟩,⟨⟨Z162,Z3382,(R (R (R Z7478 u16 16) u64 64) u80 80),Z162⟩,⟨Z993,(R (R Z4354 u56 56) u120 120),Z993,Z993⟩,⟨Z1606,Z5249,Z1606,Z1606⟩,⟨(R u109 Z2313 109),Z6800,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z303,Z3614,Z7699,Z303⟩,⟨Z1167,(R Z4734 u76 76),Z1167,Z1167⟩,⟨Z1835,Z5459,Z1835,Z1835⟩,⟨(R u113 Z2507 113),Z6948,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z502,Z3821,Z502,Z502⟩,⟨Z1346,(R Z4928 u76 76),Z1346,Z1346⟩,⟨Z1967,Z5720,Z1967,Z1967⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7193 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u60 Z3068 60),(R (R Z7418 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4198,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1475 29),Z5116,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2222,Z6542,Z2222,Z2222⟩⟩,⟨⟨(R Z193 u76 76),Z3437,Z7512,(R Z193 u76 76)⟩,⟨(R u88 Z1022 88),Z4431,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5303 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z6840,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩⟩,⟨⟨(R u103 Z336 103),Z3649,Z7733,(R u103 Z336 103)⟩,⟨Z1200,(R (R Z4764 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1855,(R (R Z5517 u56 56) u120 120),Z1855,Z1855⟩,⟨(R u49 Z2524 49),Z6992,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z533,Z3881,Z533,Z533⟩,⟨Z1368,(R Z4960 u76 76),Z1368,Z1368⟩,⟨(R u103 Z2012 103),Z5986,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2744,Z7240,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 (R Z3207 u125 125) 126),(R (R Z7445 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z908,Z4235,Z908,Z908⟩,⟨(R u29 Z1502 29),(R (R Z5153 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u42 Z2243 42),(R (R Z6716 u16 16) u80 80),(R u42 Z2243 42),(R u42 Z2243 42)⟩⟩,⟨⟨Z261,Z3491,Z7532,Z261⟩,⟨(R u93 Z1070 93),Z4514,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,(R (R Z5359 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6862 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3715,(R Z7767 u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R u88 Z1253 88) u120 120),Z4817,(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨Z1871,(R (R Z5577 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2557 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z567,(R (R Z4035 u56 56) u120 120),Z567,Z567⟩,⟨Z1395,(R (R (R Z4987 u56 56) u76 76) u120 120),Z1395,Z1395⟩,⟨Z2045,Z6178,Z2045,Z2045⟩,⟨(R u63 Z2805 63),(R Z7277 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,(R (R Z7461 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z960,Z4296,Z960,Z960⟩,⟨(R u29 Z1554 29),Z5209,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u60 Z2261 60),(R Z6778 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z286,Z3536,Z7589,Z286⟩,⟨(R Z1119 u24 24),(R (R Z4576 u56 56) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1819,Z5420,Z1819,Z1819⟩,⟨Z2473,Z6918,Z2473,Z2473⟩⟩,⟨⟨(R u65 Z434 65),Z3763,Z7800,(R u65 Z434 65)⟩,⟨Z1316,(R (R Z4894 u56 56) u120 120),Z1316,Z1316⟩,⟨Z1945,Z5657,Z1945,Z1945⟩,⟨(R u113 Z2605 113),Z7085,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4088 u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1415,(R Z5042 u76 76),Z1415,Z1415⟩,⟨(R Z2082 u120 120),(R (R Z6310 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2946,Z7309,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3047 u124 124) u127 127),(R (R Z7405 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z745 u16 16),Z4154,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1444,Z5092,Z1444,Z1444⟩,⟨Z2197,(R Z6398 u64 64),Z2197,Z2197⟩⟩,⟨⟨Z166,Z3392,(R (R Z7483 u16 16) u80 80),Z166⟩,⟨Z1003,Z4378,Z1003,Z1003⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5259,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2318 109),Z6809,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z317,Z3618,Z7709,Z317⟩,⟨(R u88 Z1177 88),(R Z4738 u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1840,(R (R Z5469 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u113 Z2511 113),Z6953,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3830,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1351,(R Z4938 u76 76),Z1351,Z1351⟩,⟨Z1972,(R (R Z5743 u56 56) u120 120),Z1972,Z1972⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7197 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 Z3076 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4207,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1485 93),Z5122,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2229,Z6578,Z2229,Z2229⟩⟩,⟨⟨Z218,Z3454,Z7517,Z218⟩,⟨(R u88 Z1026 88),(R (R Z4454 u56 56) u120 120),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5335,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2359 109),Z6846,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z343,Z3668,(R Z7740 u64 64),Z343⟩,⟨(R u88 Z1232 88),Z4775,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1859,(R (R Z5528 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z7001,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z551,Z3886,Z551,Z551⟩,⟨Z1380,(R Z4968 u76 76),Z1380,Z1380⟩,⟨(R u103 Z2019 103),Z6022,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2757 u56 56),Z7246,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7449 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z926,(R (R Z4239 u56 56) u120 120),Z926,Z926⟩,⟨(R u29 Z1508 29),Z5178,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2248 60),Z6725,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z265,Z3500,(R Z7538 u64 64),Z265⟩,⟨(R u93 Z1083 93),Z4534,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1786 u39 39),(R (R Z5369 u56 56) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6869,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u88 Z385 88),Z3722,Z7771,(R u88 Z385 88)⟩,⟨(R u29 Z1261 29),Z4829,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5603,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2577 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z574,(R Z4052 u76 76),Z574,Z574⟩,⟨Z1402,(R (R (R Z4998 u56 56) u76 76) u120 120),Z1402,Z1402⟩,⟨(R (R Z2053 u39 39) u56 56),Z6206,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7294 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3335,(R (R Z7465 u16 16) u80 80),Z139⟩,⟨Z971,Z4318,Z971,Z971⟩,⟨(R u29 Z1564 29),Z5216,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6783 u16 16) u80 80),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩⟩,⟨⟨Z290,Z3564,(R Z7604 u64 64),Z290⟩,⟨(R u88 Z1125 88),(R (R Z4606 u56 56) u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1823,(R (R Z5427 u56 56) u120 120),Z1823,Z1823⟩,⟨(R Z2483 u80 80),(R (R Z6935 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,Z7805,(R u65 Z447 65)⟩,⟨Z1327,(R Z4909 u76 76),Z1327,Z1327⟩,⟨Z1949,Z5666,Z1949,Z1949⟩,⟨(R u113 Z2615 113),Z7092,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4104 u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1419,Z5059,Z1419,Z1419⟩,⟨(R u45 (R u42 Z2090 42) 45),(R (R Z6326 u16 16) u80 80),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R u60 Z2961 60),Z7316,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z2999,(R Z7369 u64 64),(R u1 Z18 1)⟩,⟨(R Z694 u16 16),Z4122,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1425,Z5068,Z1425,Z1425⟩,⟨(R u42 Z2145 42),(R (R Z6341 u16 16) u80 80),(R u42 Z2145 42),(R u42 Z2145 42)⟩⟩,⟨⟨Z150,Z3353,(R (R Z7470 u16 16) u80 80),Z150⟩,⟨Z984,Z4334,Z984,Z984⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5229,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2297 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z295,Z3589,Z7688,Z295⟩,⟨(R u88 Z1137 88),(R (R Z4678 u56 56) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1828,(R (R Z5439 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2490 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u42 Z466 42),Z3800,(R Z7822 u64 64),(R u42 Z466 42)⟩,⟨Z1336,(R Z4916 u76 76),Z1336,Z1336⟩,⟨Z1956,Z5693,Z1956,Z1956⟩,⟨(R u60 Z2637 60),Z7180,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩⟩,⟨⟨⟨Z35,(R u60 Z3055 60),(R (R (R Z7410 u16 16) u64 64) u80 80),Z35⟩,⟨Z767,Z4171,Z767,Z767⟩,⟨(R (R Z1464 u76 76) u124 124),Z5102,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2211,Z6434,Z2211,Z2211⟩⟩,⟨⟨Z183,Z3408,(R (R (R Z7488 u16 16) u64 64) u80 80),Z183⟩,⟨(R Z1014 u24 24),Z4402,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u88 Z1643 88),Z5271,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2326 109),Z6829,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z328,Z3635,Z7718,Z328⟩,⟨(R u88 Z1182 88),(R (R (R Z4747 u56 56) u76 76) u120 120),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1848,(R (R Z5495 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2516 113),(R Z6958 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z515,Z3860,Z515,Z515⟩,⟨Z1356,(R Z4947 u76 76),Z1356,Z1356⟩,⟨(R u103 Z2004 103),Z5802,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2713 113),Z7204,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u126 Z3197 126),(R (R Z7438 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z894,Z4215,Z894,Z894⟩,⟨(R u93 Z1491 93),Z5133,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2236,Z6642,Z2236,Z2236⟩⟩,⟨⟨(R u65 Z233 65),Z3462,Z7522,(R u65 Z233 65)⟩,⟨Z1031,Z4492,Z1031,Z1031⟩,⟨Z1725,Z5347,Z1725,Z1725⟩,⟨(R u45 Z2383 45),Z6851,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z353,Z3690,(R Z7747 u64 64),Z353⟩,⟨(R u88 Z1241 88),Z4794,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1864,Z5546,Z1864,Z1864⟩,⟨(R u113 Z2550 113),(R Z7015 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z558,Z3984,Z558,Z558⟩,⟨Z1388,(R (R (R Z4975 u56 56) u76 76) u120 120),Z1388,Z1388⟩,⟨(R u103 Z2026 103),Z6070,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u126 Z2769 126),Z7259,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7454 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z933,Z4266,Z933,Z933⟩,⟨(R u93 Z1531 93),Z5197,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 (R u42 Z2254 42) 60),(R (R Z6749 u16 16) u80 80),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩⟩,⟨⟨Z276,Z3510,Z7553,Z276⟩,⟨Z1102,(R (R Z4540 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u103 Z1796 103),Z5385,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6886 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u88 Z398 88),Z3741,Z7779,(R u88 Z398 88)⟩,⟨(R u93 Z1287 93),Z4850,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z1917 109),Z5620,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2588 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z585,(R Z4076 u76 76),Z585,Z585⟩,⟨Z1408,(R Z5012 u76 76),Z1408,Z1408⟩,⟨(R u103 Z2061 103),Z6238,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2916 u61 61),(R (R Z7300 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 (R u60 Z3006 60) 63),(R Z7387 u64 64),(R u65 Z22 65)⟩,⟨Z715,Z4130,Z715,Z715⟩,⟨(R u60 Z1429 60),Z5077,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u42 Z2157 42),Z6350,(R u42 Z2157 42),(R u42 Z2157 42)⟩⟩,⟨⟨Z159,Z3373,(R (R Z7475 u16 16) u80 80),Z159⟩,⟨Z989,Z4350,Z989,Z989⟩,⟨(R u93 Z1590 93),Z5242,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2305 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z299,Z3595,Z7695,Z299⟩,⟨Z1160,(R (R Z4695 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1832,Z5449,Z1832,Z1832⟩,⟨(R u49 Z2497 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z476,Z3816,(R Z7842 u64 64),Z476⟩,⟨Z1343,(R Z4924 u76 76),Z1343,Z1343⟩,⟨Z1962,Z5712,Z1962,Z1962⟩,⟨Z2664,(R (R Z7189 u16 16) u80 80),Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u60 Z3062 60),(R (R Z7415 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z774 u80 80),Z4190,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1470 29),Z5109,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2219,Z6510,Z2219,Z2219⟩⟩,⟨⟨Z190,Z3432,Z7494,Z190⟩,⟨Z1019,Z4422,Z1019,Z1019⟩,⟨(R Z1655 u80 80),(R (R Z5281 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2331 45),Z6834,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u103 Z333 103),Z3644,(R Z7729 u64 64),(R u103 Z333 103)⟩,⟨Z1187,Z4757,Z1187,Z1187⟩,⟨Z1852,Z5512,Z1852,Z1852⟩,⟨(R u113 Z2521 113),Z6987,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z519,Z3868,Z519,Z519⟩,⟨Z1360,(R Z4955 u76 76),Z1360,Z1360⟩,⟨(R u103 Z2009 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2726 113),Z7217,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 Z3202 126),(R (R Z7442 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z905,Z4220,Z905,Z905⟩,⟨(R (R u93 Z1499 93) u125 125),Z5143,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2240,Z6690,Z2240,Z2240⟩⟩,⟨⟨Z256,Z3467,Z7527,Z256⟩,⟨Z1035,(R (R Z4498 u56 56) u120 120),Z1035,Z1035⟩,⟨Z1757,Z5354,Z1757,Z1757⟩,⟨(R u45 Z2395 45),Z6857,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z366,Z3710,Z7756,Z366⟩,⟨(R (R u88 Z1250 88) u120 120),Z4803,(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z1868,(R (R Z5555 u56 56) u120 120),Z1868,Z1868⟩,⟨(R u113 Z2554 113),(R Z7021 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4012,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1392,(R Z4982 u76 76),Z1392,Z1392⟩,⟨Z2030,Z6126,Z2030,Z2030⟩,⟨(R Z2783 u120 120),Z7269,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3320,(R (R Z7458 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z957,Z4276,Z957,Z957⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5203,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u60 (R u42 Z2258 42) 60),Z6766,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩⟩,⟨⟨Z283,Z3530,Z7580,Z283⟩,⟨(R Z1116 u24 24),Z4568,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1809 103),(R (R Z5408 u56 56) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2467,Z6906,Z2467,Z2467⟩⟩,⟨⟨(R u1 Z414 1),Z3760,(R Z7796 u64 64),(R u1 Z414 1)⟩,⟨Z1307,(R (R Z4864 u56 56) u120 120),Z1307,Z1307⟩,⟨Z1937,(R (R Z5643 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2602 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z618,(R Z4084 u76 76),Z618,Z618⟩,⟨Z1412,(R Z5023 u76 76),Z1412,Z1412⟩,⟨Z2069,(R (R Z6298 u16 16) u80 80),Z2069,Z2069⟩,⟨(R u113 Z2934 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3041,(R (R Z7402 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z721 u80 80),Z4150,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u60 Z1433 60),(R (R Z5084 u56 56) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u42 Z2162 42),Z6374,(R u42 Z2162 42),(R u42 Z2162 42)⟩⟩,⟨⟨Z163,Z3384,(R (R Z7479 u16 16) u80 80),Z163⟩,⟨Z997,(R (R Z4355 u56 56) u120 120),Z997,Z997⟩,⟨(R (R Z1627 u16 16) u24 24),Z5252,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2314 109),(R Z6805 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z305,Z3615,(R Z7704 u64 64),Z305⟩,⟨(R Z1169 u24 24),(R Z4735 u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1836,(R (R Z5460 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u113 Z2508 113),Z6949,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3823,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1347,(R Z4931 u76 76),Z1347,Z1347⟩,⟨Z1968,(R (R Z5721 u56 56) u120 120),Z1968,Z1968⟩,⟨(R Z2677 u120 120),(R (R Z7194 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u60 Z3072 60),(R (R Z7419 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4200,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1477 29),Z5117,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2223,Z6546,Z2223,Z2223⟩⟩,⟨⟨Z194,Z3439,Z7513,Z194⟩,⟨Z1023,Z4432,Z1023,Z1023⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5316,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2338 45),Z6841,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z340,Z3651,Z7734,Z340⟩,⟨(R u88 Z1228 88),Z4771,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1856,Z5521,Z1856,Z1856⟩,⟨(R u49 Z2525 49),Z6993,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z536,Z3882,Z536,Z536⟩,⟨Z1369,(R Z4961 u76 76),Z1369,Z1369⟩,⟨(R u103 Z2013 103),Z6002,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2753,Z7241,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 (R Z3208 u125 125) 126),(R (R Z7446 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z920,Z4236,Z920,Z920⟩,⟨(R u29 Z1503 29),Z5159,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u42 Z2244 42),Z6720,(R u42 Z2244 42),(R u42 Z2244 42)⟩⟩,⟨⟨Z262,Z3495,Z7533,Z262⟩,⟨(R u93 Z1076 93),Z4516,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1762 u106 106),Z5364,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u109 Z2412 109),Z6863,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3716,(R Z7768 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨Z1254,Z4821,Z1254,Z1254⟩,⟨(R u45 Z1879 45),Z5587,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2558 113),Z7057,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z568,(R (R Z4036 u56 56) u120 120),Z568,Z568⟩,⟨Z1396,(R Z4991 u76 76),Z1396,Z1396⟩,⟨Z2048,Z6182,Z2048,Z2048⟩,⟨(R (R Z2810 u39 39) u56 56),Z7280,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3327,(R (R Z7462 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z962,(R (R Z4298 u56 56) u120 120),Z962,Z962⟩,⟨(R u29 Z1555 29),Z5211,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u60 Z2262 60),(R (R Z6779 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z287,Z3540,Z7590,Z287⟩,⟨(R Z1121 u24 24),Z4599,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1820,Z5422,Z1820,Z1820⟩,⟨Z2475,Z6924,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z440 65),Z3764,Z7801,(R u65 Z440 65)⟩,⟨Z1318,(R Z4904 u76 76),Z1318,Z1318⟩,⟨Z1946,Z5658,Z1946,Z1946⟩,⟨(R u113 Z2612 113),Z7086,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4099 u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1416,(R (R (R Z5043 u56 56) u76 76) u120 120),Z1416,Z1416⟩,⟨Z2083,(R (R Z6314 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u60 (R u42 Z2949 42) 60),Z7311,(R u60 (R u42 Z2949 42) 60),(R u60 (R u42 Z2949 42) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3048 u124 124) u127 127),(R (R Z7406 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z746 u16 16),Z4155,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1450,Z5093,Z1450,Z1450⟩,⟨Z2198,Z6406,Z2198,Z2198⟩⟩,⟨⟨Z167,Z3393,(R (R Z7484 u16 16) u80 80),Z167⟩,⟨Z1004,Z4380,Z1004,Z1004⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5262,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2319 109),Z6810,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3619,Z7710,(R Z322 u39 39)⟩,⟨(R u88 Z1178 88),(R Z4739 u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1842,Z5475,Z1842,Z1842⟩,⟨(R u113 Z2512 113),Z6954,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3841,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1352,(R Z4939 u76 76),Z1352,Z1352⟩,⟨Z1973,(R (R Z5757 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u49 Z2682 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u60 Z3077 60) u64 64),(R (R Z7434 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4208,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1486 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2230,Z6606,Z2230,Z2230⟩⟩,⟨⟨(R u65 Z221 65),Z3455,Z7518,(R u65 Z221 65)⟩,⟨(R u88 Z1027 88),(R (R Z4456 u56 56) u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5336 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6847 u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u103 Z344 103),Z3672,Z7741,(R u103 Z344 103)⟩,⟨(R u88 Z1233 88),(R (R Z4780 u56 56) u120 120),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1860,Z5533,Z1860,Z1860⟩,⟨(R u49 Z2530 49),Z7002,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z554,Z3923,Z554,Z554⟩,⟨Z1382,(R Z4969 u76 76),Z1382,Z1382⟩,⟨(R u103 Z2021 103),(R Z6026 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z7247 u64 64),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7450 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z927,(R (R Z4240 u56 56) u120 120),Z927,Z927⟩,⟨(R u93 Z1527 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2249,Z6732,Z2249,Z2249⟩⟩,⟨⟨Z267,Z3501,Z7546,Z267⟩,⟨(R u93 Z1088 93),Z4535,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1787 u39 39),Z5373,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2435,(R Z6873 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u88 Z389 88),Z3733,Z7773,(R u88 Z389 88)⟩,⟨(R u29 Z1267 29),(R (R Z4834 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z1905 109),(R (R Z5604 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2578 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z575,(R Z4062 u76 76),Z575,Z575⟩,⟨Z1403,(R Z5003 u76 76),Z1403,Z1403⟩,⟨(R (R Z2055 u39 39) u56 56),Z6210,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2893,(R (R Z7296 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z141,Z3337,(R (R Z7466 u16 16) u80 80),Z141⟩,⟨Z979,Z4326,Z979,Z979⟩,⟨(R u29 Z1565 29),Z5217,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z6784 u16 16) u80 80),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩⟩,⟨⟨Z291,Z3566,Z7606,Z291⟩,⟨(R u88 Z1132 88),(R (R Z4607 u56 56) u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1824,Z5433,Z1824,Z1824⟩,⟨(R Z2484 u80 80),(R (R Z6936 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z455,Z3774,(R Z7807 u64 64),Z455⟩,⟨Z1328,(R Z4910 u76 76),Z1328,Z1328⟩,⟨Z1950,(R (R Z5668 u56 56) u120 120),Z1950,Z1950⟩,⟨(R u113 Z2616 113),(R Z7094 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4105 u56 56) u76 76) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1420 60),Z5060,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2121 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 (R u42 Z2962 42) 60),Z7318,(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38918 ok38918)
