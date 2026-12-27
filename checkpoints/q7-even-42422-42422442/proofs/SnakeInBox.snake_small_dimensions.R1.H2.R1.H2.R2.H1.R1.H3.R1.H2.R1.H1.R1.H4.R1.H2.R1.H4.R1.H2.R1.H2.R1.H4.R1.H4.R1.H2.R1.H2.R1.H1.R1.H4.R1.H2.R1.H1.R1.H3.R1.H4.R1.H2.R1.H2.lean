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
private def s19977 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963875879145439256) (lf 155653) (lf 155653)) (node (lf 12416639157) (lf 1130533262801600592) (lf 12416639157) (lf 12416639157)) (node (lf 1876131) (lf 8781532985775163473976) (lf 1876131) (lf 1876131)) (lf 3162439)) (node (node (lf 1237015) (lf 9371954890327439704108) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 8560181040999756775438) (lf 17114325167) (lf 17114325167)) (node (lf 68726792233005) (lf 140750776631366) (lf 68726792233005) (lf 68726792233005)) (lf 3441021)) (node (node (lf 12282355879) (lf 1144037459110920264) (lf 12282355879) (lf 12282355879)) (node (lf 7449665551) (lf 1071939182068957206) (lf 7449665551) (lf 7449665551)) (lf 16577880279) (lf 1144000075715338268)) (node (node (lf 12953460911) (lf 882796796832153638) (lf 12953460911) (lf 12953460911)) (node (lf 48934106505241) (lf 8560172046994641551398) (lf 48934106505241) (lf 48934106505241)) (lf 3293443) (lf 123151745384515))) (node (node (node (lf 4765048839) (lf 1144030862041055256) (lf 4765048839) (lf 4765048839)) (node (lf 1548459) (lf 140754334580840) (lf 1548459) (lf 1548459)) (node (lf 7315693605) (lf 1071957873766629432) (lf 7315693605) (lf 7315693605)) (lf 3391829)) (node (node (lf 3825410069) (lf 8265096203806836424750) (lf 3825410069) (lf 3825410069)) (node (lf 1614019) (lf 8707601874500905631764) (lf 1614019) (lf 1614019)) (node (lf 140203773485231) (lf 8781695128555888640080) (lf 140203773485231) (lf 140203773485231)) (lf 95668450738200)) (node (node (lf 3020251147) (lf 1130512367516958732) (lf 3020251147) (lf 3020251147)) (node (lf 7718232147) (lf 7231952429390097743908) (lf 7718232147) (lf 7718232147)) (lf 16577798329) (lf 1135001675037114412)) (node (node (lf 64324987412517) (lf 1130512369932877872) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056415) (lf 7231952435987167510576) (lf 2056415) (lf 2056415)) (lf 3211553) (lf 1144052854756982908))) (node (node (node (lf 1171471) (lf 864776895194464284) (lf 1171471) (lf 1171471)) (node (lf 4094074925) (lf 7305703363693911605260) (lf 4094074925) (lf 4094074925)) (node (lf 7047274567) (lf 1153030369411907652) (lf 7047274567) (lf 7047274567)) (lf 3375457)) (node (node (lf 157234323701774) (lf 9371954894725486215220) (lf 157234323701774) (lf 157234323701774)) (node (lf 5839052807) (lf 8560226080294565445652) (lf 5839052807) (lf 5839052807)) (node (lf 7315529777) (lf 1153052362060709992) (lf 7315529777) (lf 7315529777)) (lf 117660831105048)) (node (node (lf 130303739125901) (lf 1130534357884059662) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632852) (lf 1153030367264423972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020088513050675347516) (lf 1135006073083625524)) (node (node (lf 9002839869819446395028) (lf 1130531062167699512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241755165) (lf 1153029268558086192) (lf 6241755165) (lf 6241755165)) (lf 3457325) (lf 94562832187416))) (node (node (node (lf 12013707411) (lf 9371954881531346681884) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 8781695091172493295628) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 8781713136357328388164) (lf 1908841) (lf 1908841)) (lf 3408241)) (node (node (lf 1400995) (lf 1008911876090331200) (lf 1400995) (lf 1400995)) (node (lf 630859) (lf 8560081966206000955414) (lf 630859) (lf 630859)) (lf 16443662517) (lf 810737553593761820)) (node (node (lf 131403384971431) (lf 1130494776941264932) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254295) (lf 6789194543922755797030) (lf 65426915254295) (lf 65426915254295)) (lf 9445881521099734106302) (lf 963877535526600768)) (node (node (lf 9076653869361651925158) (lf 140754334285892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345474257) (lf 1098975073886994480) (lf 141302345474257) (lf 141302345474257)) (lf 3211577) (lf 1144009971319816216)))) (node (node (node (node (lf 1335435) (lf 5100863512) (lf 1335435) (lf 1335435)) (node (lf 12953526453) (lf 138004279394392) (lf 12953526453) (lf 12953526453)) (node (lf 1892515) (lf 891813887195267128) (lf 1892515) (lf 1892515)) (lf 3375437)) (node (node (lf 5838921751) (lf 8264961095818015064110) (lf 5838921751) (lf 5838921751)) (node (lf 141300197695665) (lf 8781587005880947834894) (lf 141300197695665) (lf 141300197695665)) (node (lf 1135037413930598572) (lf 8781713137456840015942) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359103)) (node (node (lf 1450151) (lf 8265105231896812109908) (lf 1450151) (lf 1450151)) (node (lf 1712209) (lf 9076861016248450646038) (lf 1712209) (lf 1712209)) (lf 16577781975) (lf 819749701120606252)) (node (node (lf 1581233) (lf 1130531060959739942) (lf 1581233) (lf 1581233)) (node (lf 12691792317210438565912) (lf 8560181054193896308774) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3482023) (lf 963886874261880899))) (node (node (node (lf 7453250302387237781643) (lf 1135030259721961496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564843) (lf 1130537662727225452) (lf 1564843) (lf 1564843)) (node (lf 15906709733) (lf 8781713129760258621496) (lf 15906709733) (lf 15906709733)) (lf 3424599)) (node (node (lf 1286299) (lf 8264961099116549947444) (lf 1286299) (lf 1286299)) (node (lf 1613893) (lf 1153018271562596372) (lf 1613893) (lf 1613893)) (node (lf 131407344877742) (lf 1071984262045827160) (lf 131407344877742) (lf 131407344877742)) (lf 100060054863896)) (node (node (lf 15772016811) (lf 1062934733606715404) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 8707691955289546227748) (lf 14295916691) (lf 14295916691)) (lf 17248886969) (lf 864786796906020910)) (node (node (lf 64324987297813) (lf 1044931880975925296) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728667) (lf 8707691961886615994416) (lf 1728667) (lf 1728667)) (lf 3260709) (lf 810733698323546136))) (node (node (node (lf 11678113930) (lf 8265006121918684200988) (lf 11678113930) (lf 11678113930)) (node (lf 8389107741) (lf 7305739392490930634764) (lf 8389107741) (lf 8389107741)) (node (lf 7986798631) (lf 9002947964452679057476) (lf 7986798631) (lf 7986798631)) (lf 3490145)) (node (node (lf 532505) (lf 1008906378532159542) (lf 532505) (lf 532505)) (node (lf 126458200121538) (lf 8707908119275567382548) (lf 126458200121538) (lf 126458200121538)) (lf 1657384043480219696) (lf 123158389325848)) (node (node (lf 8707655931444491223180) (lf 1130512368053829652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117112149942421) (lf 8781587017975575740452) (lf 117112149942421) (lf 117112149942421)) (lf 141304224719085) (lf 100066497495094)) (node (node (lf 65424767508519) (lf 891820488761327684) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101304989) (lf 8707755012281399296048) (lf 15101304989) (lf 15101304989)) (lf 3457327) (lf 1008900880973791256))) (node (node (node (lf 1220629) (lf 864785691287486508) (lf 1220629) (lf 1220629)) (node (lf 8523358271) (lf 738668410120208398) (lf 8523358271) (lf 8523358271)) (node (lf 1925227) (lf 1153055658179723332) (lf 1925227) (lf 1925227)) (lf 3277173)) (node (node (lf 10773348927599370608674) (lf 9298113881832055013440) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535388872717) (lf 828744800714293270) (lf 44535388872717) (lf 44535388872717)) (lf 16980549813) (lf 89620667236380)) (node (node (lf 8781505959783715651726) (lf 882795697320525860) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419557713788950) (lf 8560081975002093977638) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 17249067261) (lf 1008913531800387648)) (node (node (lf 1515577) (lf 1044943975603830854) (lf 1515577) (lf 1515577)) (node (lf 140752589668560) (lf 8781695110963702595632) (lf 140752589668560) (lf 140752589668560)) (lf 3506491) (lf 954862082686615576)))) (node (node (node (node (lf 2483134469) (lf 139646433034264) (lf 2483134469) (lf 2483134469)) (node (lf 499763) (lf 138005219033176) (lf 499763) (lf 499763)) (node (lf 1990819) (lf 9002902921859335503928) (lf 1990819) (lf 1990819)) (lf 3490125)) (node (node (lf 14362534034) (lf 9298023799943902789678) (lf 14362534034) (lf 14362534034)) (node (lf 1153027620231151792) (lf 8781695092272004923406) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 138554371768492) (lf 1153055658313941062) (lf 138554371768492) (lf 138554371768492)) (lf 3473791)) (node (node (lf 1515685) (lf 9372081019704308629600) (lf 1515685) (lf 1515685)) (node (lf 663625) (lf 747687704002871332) (lf 663625) (lf 663625)) (lf 140204310323383) (lf 94568939323436)) (node (node (lf 12148170899) (lf 1130537658029604902) (lf 12148170899) (lf 12148170899)) (node (lf 1558312547454173258) (lf 1044926379995103270) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 3244301) (lf 1144030862041055299))) (node (node (node (lf 42334217805837) (lf 774704902915325980) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056371) (lf 140754334679156) (lf 2056371) (lf 2056371)) (node (lf 15906676933) (lf 1153052358839484472) (lf 15906676933) (lf 15906676933)) (lf 3342681)) (node (node (lf 1946329101) (lf 7896071253637961613364) (lf 1946329101) (lf 1946329101)) (node (lf 97926681115943859833552900) (lf 8707691946493453205524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976937) (lf 1108015258624950360) (lf 7449976937) (lf 7449976937)) (lf 10939334680)) (node (node (lf 59926403964965) (lf 747682759824424974) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327403610195) (lf 882795692824231972) (lf 64327403610195) (lf 64327403610195)) (lf 1040507) (lf 107214061273134)) (node (node (lf 99517816152213) (lf 1130534360165761072) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321749) (lf 7305793455477668479024) (lf 6510321749) (lf 6510321749)) (lf 3211559) (lf 954848888546885656))) (node (node (node (lf 1712271) (lf 1008892084880998428) (lf 1712271) (lf 1712271)) (node (lf 16980123837) (lf 882782498684698636) (lf 16980123837) (lf 16980123837)) (node (lf 15638257863) (lf 1062957271447437380) (lf 15638257863) (lf 15638257863)) (lf 3342691)) (node (node (lf 6509797401) (lf 9298167919530025418806) (lf 6509797401) (lf 6509797401)) (node (lf 48933703852103) (lf 7674584207470803320854) (lf 48933703852103) (lf 48933703852103)) (lf 16443662515) (lf 139648916504600)) (node (node (lf 1433647) (lf 1130493676490096662) (lf 1433647) (lf 1433647)) (node (lf 990909030104334484) (lf 1044925280483475492) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445872513899808129212) (lf 105557948653632)) (node (node (lf 93694038668630720082395158) (lf 107762542116932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101321431) (lf 1153030368069730352) (lf 15101321431) (lf 15101321431)) (lf 3211569) (lf 819750793317302296))) (node (node (node (lf 46732801187861) (lf 9298023798844391161900) (lf 46732801187861) (lf 46732801187861)) (node (lf 516143) (lf 7231952417295469838350) (lf 516143) (lf 516143)) (node (lf 15906726059) (lf 9002947965552190685254) (lf 15906726059) (lf 15906726059)) (lf 3309943)) (node (node (lf 15369347237) (lf 9298167925027583557696) (lf 15369347237) (lf 15369347237)) (node (lf 100344237589254090412032012) (lf 7674728322658879438870) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104664461493) (lf 954852741669879836)) (node (node (lf 4362477615) (lf 137999715860516) (lf 4362477615) (lf 4362477615)) (node (lf 999917328870719638) (lf 7231952430489609371686) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249067201) (lf 1144019869408149568)) (node (node (lf 35737953542169) (lf 1071965573368102982) (lf 35737953542169) (lf 35737953542169)) (node (lf 827459) (lf 1153051258790969392) (lf 827459) (lf 827459)) (lf 3408193) (lf 864791188308672536)))) (node (node (node (node (lf 2617368583) (lf 138546787221528) (lf 2617368583) (lf 2617368583)) (node (lf 1007659) (lf 1071984265065775208) (lf 1007659) (lf 1007659)) (node (lf 7852597349) (lf 8707800052675719594040) (lf 7852597349) (lf 7852597349)) (lf 3440975)) (node (node (lf 48929945346069) (lf 954858784151928878) (lf 48929945346069) (lf 48929945346069)) (node (lf 565315) (lf 6493929535256949604372) (lf 565315) (lf 565315)) (node (lf 1040495) (lf 1098992666073038928) (lf 1040495) (lf 1040495)) (lf 85766403489816)) (node (node (lf 1908921) (lf 1130494775330652172) (lf 1908921) (lf 1908921)) (node (lf 6510223433) (lf 7305703376888051138596) (lf 6510223433) (lf 6510223433)) (lf 16577896681) (lf 963864889196724268)) (node (node (lf 16308920467) (lf 1130504673351368752) (lf 16308920467) (lf 16308920467)) (node (lf 2056413) (lf 140748629147686) (lf 2056413) (lf 2056413)) (lf 3522845) (lf 1135030262339436640))) (node (node (node (lf 11610988683) (lf 7084360458003596869660) (lf 11610988683) (lf 11610988683)) (node (lf 1548349) (lf 7674584201973245181964) (lf 1548349) (lf 1548349)) (node (lf 15369543845) (lf 8560181070686570725444) (lf 15369543845) (lf 15369543845)) (lf 3473755)) (node (node (lf 990895282651873428) (lf 1008905279020531764) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125358554259650) (lf 8560172037099036901396) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449944113) (lf 140753863868504) (lf 7449944113) (lf 7449944113)) (lf 116559171977240)) (node (node (lf 59926403915789) (lf 1044920335231418382) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972254741) (lf 891802892078989348) (lf 48933972254741) (lf 48933972254741)) (lf 2056435) (lf 1144009973803499566)) (node (node (lf 103915996881045) (lf 882806692436803640) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241820749) (lf 8707746005082144538672) (lf 6241820749) (lf 6241820749)) (lf 3326247) (lf 1144000075715018776))) (node (node (node (lf 1712305) (lf 7896161312436369653788) (lf 1712305) (lf 1712305)) (node (lf 12684992669) (lf 8707754992490189996044) (lf 12684992669) (lf 12684992669)) (node (lf 16040911015) (lf 140750642413636) (lf 16040911015) (lf 16040911015)) (lf 3342697)) (node (node (lf 303139) (lf 963875879145504832) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 1153012774138593302) (lf 57729796874309) (lf 57729796874309)) (lf 13724936101522781798452) (lf 878296495806578716)) (node (node (lf 25841409253391) (lf 1130531059885998102) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 1107975676206186532) (lf 1761367) (lf 1761367)) (lf 1720444884832075838) (lf 954868685058244672)) (node (node (lf 135801968418983) (lf 1062957274601717828) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321753) (lf 8781587024572645507120) (lf 6510321753) (lf 6510321753)) (lf 3424565) (lf 954858784151683096))) (node (node (node (lf 98966516703378) (lf 1135001672419475500) (lf 98966516703378) (lf 98966516703378)) (node (lf 12953575599) (lf 882783598196326414) (lf 12953575599) (lf 12953575599)) (node (lf 8389501035) (lf 1062958370959065158) (lf 8389501035) (lf 8389501035)) (lf 3219847)) (node (node (lf 1368103) (lf 138546787221576) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 1153030366324899862) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13798732086116386258998) (lf 1008892084880957468)) (node (node (lf 106114751783085) (lf 1130537657895387172) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348821) (lf 1153022670817132582) (lf 53332287348821) (lf 53332287348821)) (lf 141304224555201) (lf 139646433034307)) (node (node (lf 1405158271937331224) (lf 114359611883600) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1892581) (lf 7674728341350577111096) (lf 1892581) (lf 1892581)) (lf 3195205) (lf 1144014369366392856))))) (node (node (node (node (node (lf 90119) (lf 1008911876090232856) (lf 90119) (lf 90119)) (node (lf 12953526455) (lf 1130534362313244752) (lf 12953526455) (lf 12953526455)) (node (lf 1925351) (lf 9002893914660080746552) (lf 1925351) (lf 1925351)) (lf 3293511)) (node (node (lf 3691192343) (lf 8264952088618760306734) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 1153030365788028942) (lf 1581121) (lf 1581121)) (node (lf 139104127639725) (lf 8707908146763358076998) (lf 139104127639725) (lf 139104127639725)) (lf 3473789)) (node (node (lf 127005875364007) (lf 1008922871206674508) (lf 127005875364007) (lf 127005875364007)) (node (lf 1504262754050588742) (lf 140747555405846) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 16577880247) (lf 783720904101576748)) (node (node (lf 12953460909) (lf 1130512369261789222) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332377) (lf 1153029267886997542) (lf 53332287332377) (lf 53332287332377)) (lf 3350935) (lf 138549404860492))) (node (node (node (lf 1006739467) (lf 1008923970718318616) (lf 1006739467) (lf 1006739467)) (node (lf 1548443) (lf 1071986464089030764) (lf 1548443) (lf 1548443)) (node (lf 7852564549) (lf 140749837107256) (lf 7852564549) (lf 7852564549)) (lf 3424597)) (node (node (lf 5972893717) (lf 9298167915131978907694) (lf 5972893717) (lf 5972893717)) (node (lf 1630403) (lf 6789194534027151147028) (lf 1630403) (lf 1630403)) (node (lf 140203773452463) (lf 8781713142954398154832) (lf 140203773452463) (lf 140203773452463)) (lf 107214061027352)) (node (node (lf 11745468587) (lf 936833944040112140) (lf 11745468587) (lf 11745468587)) (node (lf 5839151123) (lf 7305739405685070168100) (lf 5839151123) (lf 5839151123)) (lf 17248985321) (lf 1135014320024813612)) (node (node (lf 31339638464533) (lf 1130517867491098672) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826971) (lf 7305739412282139934768) (lf 1826971) (lf 1826971)) (lf 3178789) (lf 1144052852273938499))) (node (node (node (lf 122887) (lf 864776895462899740) (lf 122887) (lf 122887)) (node (lf 8389107765) (lf 792710506137124876) (lf 8389107765) (lf 8389107765)) (node (lf 7047274535) (lf 936856480538820676) (lf 7047274535) (lf 7047274535)) (lf 3408225)) (node (node (lf 237593) (lf 7896071254737473241142) (lf 237593) (lf 237593)) (node (lf 98531217821732469624815622) (lf 1044916484390453268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047094321) (lf 9076870070726705397868) (lf 7047094321) (lf 7047094321)) (lf 123151745048600)) (node (node (lf 130304812884133) (lf 1130538755930636302) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974708232082422267924) (lf 936838888352776228) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 14020088513050675216444) (lf 1144013272338382900)) (node (node (lf 9002857885867424645268) (lf 1130537659237564472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389369885) (lf 7674737344151785357360) (lf 8389369885) (lf 8389369885)) (lf 3506477) (lf 94563100622872))) (node (node (node (lf 14161191059) (lf 8264925065921484406828) (lf 14161191059) (lf 14161191059)) (node (lf 4362592311) (lf 1153049057351761932) (lf 4362592311) (lf 4362592311)) (node (lf 1621353597059760200) (lf 9076861041537218084932) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3457393)) (node (node (lf 1466531) (lf 1135012667535753280) (lf 1466531) (lf 1466531)) (node (lf 128656485138570) (lf 8707655918795945803798) (lf 128656485138570) (lf 128656485138570)) (lf 139104664576181) (lf 864780749122306076)) (node (node (lf 7010555477762724118670) (lf 792723704772952100) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426780905495) (lf 7231916401692590342182) (lf 65426780905495) (lf 65426780905495)) (lf 9445881521099733975230) (lf 1008911876090232867)) (node (node (lf 9076653869361651925142) (lf 936857584546742342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709958095056) (lf 1107982273275953200) (lf 123709958095056) (lf 123709958095056)) (lf 3277113) (lf 864790088797028376)))) (node (node (node (node (lf 1335443) (lf 116553870278680) (lf 1335443) (lf 1335443)) (node (lf 12953526453) (lf 138004547862616) (lf 12953526453) (lf 12953526453)) (node (lf 1990891) (lf 8560181064089500958776) (lf 1990891) (lf 1990891)) (lf 3391821)) (node (node (lf 84023517546404981246148614) (lf 864786790799114286) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 869299194305118384) (lf 1044913185855569934) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307833233580) (lf 9076861042636729712710) (lf 130307833233580) (lf 130307833233580)) (lf 3383707)) (node (node (lf 1515687) (lf 9298122900026426048596) (lf 1515687) (lf 1515687)) (node (lf 5436448841) (lf 1153051257046138902) (lf 5436448841) (lf 5436448841)) (lf 16577781943) (lf 864785697394393132)) (node (node (lf 1466419) (lf 1062940781927301158) (lf 1466419) (lf 1466419)) (node (lf 12691760790363645214744) (lf 1153030367398641702) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3547567) (lf 1008922875703066708))) (node (node (node (lf 1155085) (lf 1144037459110920216) (lf 1155085) (lf 1155085)) (node (lf 1564827) (lf 140753327054956) (lf 1564827) (lf 1564827)) (node (lf 16443580645) (lf 9003074058645175894072) (lf 16443580645) (lf 16443580645)) (lf 3473751)) (node (node (lf 1269907) (lf 9371765743541136310324) (lf 1269907) (lf 1269907)) (node (lf 46734412161093) (lf 7231952420594004721684) (lf 46734412161093) (lf 46734412161093)) (node (lf 139654017663150) (lf 140753058463832) (lf 139654017663150) (lf 139654017663150)) (lf 105564055535640)) (node (node (lf 8633859947400709554314) (lf 1071941932861472780) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309215443) (lf 1153022670682914852) (lf 16309215443) (lf 16309215443)) (lf 135256306679992) (lf 95668450951214)) (node (node (lf 93089501971846011145191444) (lf 1130531061630828592) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1663131) (lf 9002839867066505691184) (lf 1663131) (lf 1663131)) (lf 3309861) (lf 864776894657298456))) (node (node (node (lf 1171597) (lf 9298023790048298139676) (lf 1171597) (lf 1171597)) (node (lf 12953559221) (lf 8707691942095406694412) (lf 12953559221) (lf 12953559221)) (node (lf 6912794663) (lf 9076734940747651481668) (lf 6912794663) (lf 6912794663)) (lf 3514795)) (node (node (lf 794649) (lf 1008906378532192310) (lf 794649) (lf 794649)) (node (lf 44535120453701) (lf 8781695095570539806740) (lf 44535120453701) (lf 44535120453701)) (lf 7986913395) (lf 138549404860440)) (node (node (lf 8707709976289488486540) (lf 1130531059751780372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330671253) (lf 9002947946860493013028) (lf 121510330671253) (lf 121510330671253)) (lf 9445872513900345131228) (lf 1008906383028650038)) (node (node (lf 65424767508503) (lf 1130512371275055172) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980353237) (lf 8781541988576371720240) (lf 16980353237) (lf 16980353237)) (lf 3506479) (lf 1135001672419213336))) (node (node (node (lf 29139004497941) (lf 864785691555921964) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309039) (lf 8781388847497343172622) (lf 4228309039) (lf 4228309039)) (node (lf 109412288176133265261412394) (lf 936857580050448454) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3342709)) (node (node (lf 10773348923200854310916) (lf 8265105220901695832128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928820162573) (lf 8707691947592964833302) (lf 59928820162573) (lf 59928820162573)) (lf 16443547861) (lf 85766739353628)) (node (node (lf 8781505959783715618958) (lf 891802896575283236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419557713690646) (lf 8707655927592038826022) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 141304359002337) (lf 1135012670153392192)) (node (node (lf 35737953558581) (lf 1130531063107223622) (lf 35737953558581) (lf 35737953558581)) (node (lf 140752589652176) (lf 1153049059767681072) (lf 140752589652176) (lf 140752589652176)) (lf 3522875) (lf 963869282075574296)))) (node (node (node (node (lf 4630618117) (lf 116553870311448) (lf 4630618117) (lf 4630618117)) (node (lf 516147) (lf 17181925464) (lf 516147) (lf 516147)) (node (lf 8929278100447367282850) (lf 9076689898154307928120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539277)) (node (node (lf 117659959222418) (lf 9371810776238875213870) (lf 117659959222418) (lf 117659959222418)) (node (lf 1153027620231119024) (lf 1153049057485979662) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1957999) (lf 1044949469739286608) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 1908901) (lf 129752774959212) (lf 1908901) (lf 1908901)) (node (lf 794705) (lf 1153012775078117412) (lf 794705) (lf 794705)) (lf 140204310192311) (lf 107213927022636)) (node (node (lf 16308936883) (lf 1130538757541249062) (lf 16308936883) (lf 16308936883)) (node (lf 1827037) (lf 1062940778773020710) (lf 1827037) (lf 1827037)) (lf 3162391) (lf 1008923970718318659))) (node (node (node (lf 9887652997285959254020) (lf 8264916049926136627228) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1400987) (lf 140754334695542) (lf 1400987) (lf 1400987)) (node (lf 15906676901) (lf 1153055657374416952) (lf 15906676901) (lf 15906676901)) (lf 3359067)) (node (node (lf 10478164998020038557708) (lf 8265006135112823734324) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 14228693186) (lf 7305793440084505690132) (lf 14228693186) (lf 14228693186)) (node (lf 7449976913) (lf 140753326932056) (lf 7449976913) (lf 7449976913)) (lf 10939367448)) (node (node (lf 26941055082509) (lf 1130504671069667342) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135158341) (lf 8560172045895129923620) (lf 64327135158341) (lf 64327135158341)) (lf 1007723) (lf 1008901984982138926)) (node (node (lf 134702322573461) (lf 1130537658700693552) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321741) (lf 7674728336952530599984) (lf 6510321741) (lf 6510321741)) (lf 3227943) (lf 963856087935844376))) (node (node (node (lf 1450125) (lf 1144000075715379228) (lf 1450125) (lf 1450125)) (node (lf 12685058221) (lf 8560172032700990390284) (lf 12685058221) (lf 12685058221)) (node (lf 15638257831) (lf 1071964470836396100) (lf 15638257831) (lf 15638257831)) (lf 3178857)) (node (node (lf 6510092317) (lf 9371954895824997842998) (lf 6510092317) (lf 6510092317)) (node (lf 57729796874311) (lf 9076536757075279380502) (lf 57729796874311) (lf 57729796874311)) (lf 9224480056519836713138) (lf 139646432993304)) (node (node (lf 26941189316623) (lf 792716006044074006) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269653364884) (lf 1062939679261392932) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9335178535360133824700) (lf 105564055633984)) (node (node (lf 93696104730989123407855638) (lf 138001863344196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114603743) (lf 936845485422542896) (lf 17114603743) (lf 17114603743)) (lf 3244337) (lf 864786790262095896))) (node (node (node (lf 99516339626131) (lf 963864884029227052) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341871) (lf 7305739393590442262542) (lf 8523341871) (lf 8523341871)) (node (lf 16040943819) (lf 9076734941847163109446) (lf 16040943819) (lf 16040943819)) (lf 3342711)) (node (node (lf 15369412773) (lf 9371954901322555981888) (lf 15369412773) (lf 15369412773)) (node (lf 100344827885064449117683724) (lf 8560172038198548529174) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2023543) (lf 963859940924637212)) (node (node (lf 4362477613) (lf 1130531060825522212) (lf 4362477613) (lf 4362477613)) (node (lf 1108007568553951382) (lf 7305739406784581795878) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304358772929) (lf 1144019866924638272)) (node (node (lf 11511056563710617616408) (lf 1130534361642156102) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 827427) (lf 9003083061446384140336) (lf 827427) (lf 827427)) (lf 3522881) (lf 100060658843672)))) (node (node (node (node (lf 4764852231) (lf 139646433067032) (lf 4764852231) (lf 4764852231)) (node (lf 11585104751533025017898) (lf 1130534363923857512) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7047258181) (lf 1153035866164822072) (lf 7047258181) (lf 7047258181)) (lf 3457359)) (node (node (lf 3825410071) (lf 1008901980485681198) (lf 3825410071) (lf 3825410071)) (node (lf 581699) (lf 675621313871790100) (lf 581699) (lf 581699)) (node (lf 8523735087) (lf 1107999865461997648) (lf 8523735087) (lf 8523735087)) (lf 107212852920344)) (node (node (lf 1044936280432230564) (lf 792718755963994124) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1835217) (lf 7674638258362913259556) (lf 1835217) (lf 1835217)) (lf 16577896633) (lf 1008900885470511148)) (node (node (lf 8929043885775664726162) (lf 882802294390292528) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810587) (lf 8781695105466144456742) (lf 1810587) (lf 1810587)) (lf 3359007) (lf 1135030259721961539))) (node (node (node (lf 95118293049483) (lf 7896017197248293535772) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362575925) (lf 738667310608580620) (lf 4362575925) (lf 4362575925)) (node (lf 9003074085041038983332) (lf 8707755023276515573828) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490139)) (node (node (lf 990895282651873420) (lf 1008905279020564532) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630279) (lf 7674737328758622568468) (lf 1630279) (lf 1630279)) (node (lf 7449747505) (lf 8781713156148537688168) (lf 7449747505) (lf 7449747505)) (lf 116553870237720)) (node (node (lf 90673421238059478307651620) (lf 1130531059349127182) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 64327403610133) (lf 8560181053094384680996) (lf 64327403610133) (lf 64327403610133)) (lf 2056427) (lf 864790095440904244)) (node (node (lf 6936804533563976614036) (lf 1130511270958104632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389369941) (lf 8781532981377116962864) (lf 8389369941) (lf 8389369941)) (lf 3375405) (lf 783720896249823256))) (node (node (node (lf 1204243) (lf 8265096193911231774748) (lf 1204243) (lf 1204243)) (node (lf 16980091053) (lf 936825694213242892) (lf 16980091053) (lf 16980091053)) (node (lf 16577781959) (lf 8707908145663846449220) (lf 16577781959) (lf 16577781959)) (lf 3457387)) (node (node (lf 319523) (lf 1008911876090298432) (lf 319523) (lf 319523)) (node (lf 57730333745221) (lf 6789194535126662774806) (lf 57730333745221) (lf 57730333745221)) (lf 13724904574675183108148) (lf 783715955829489692)) (node (node (lf 61026049777679) (lf 1130537656955863062) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254355) (lf 140748494929956) (lf 65426915254355) (lf 65426915254355)) (lf 14093884496544902529086) (lf 954868679756505152)) (node (node (lf 105015642742935) (lf 1071964473856475204) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288977) (lf 1044931877553242160) (lf 6510288977) (lf 6510288977)) (lf 3359031) (lf 963865983540641816))) (node (node (node (lf 116558702747794) (lf 8265096202707324796972) (lf 116558702747794) (lf 116558702747794)) (node (lf 17114341567) (lf 8560172033800502018062) (lf 17114341567) (lf 17114341567)) (node (lf 8389501005) (lf 1071965570348023878) (lf 8389501005) (lf 8389501005)) (lf 3375485)) (node (node (lf 10847144912193109418018) (lf 1008922871206674504) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7449747527) (lf 8560226081394077073430) (lf 7449747527) (lf 7449747527)) (lf 13798700558169410289718) (lf 1134996726765027356)) (node (node (lf 11879702701) (lf 140754334023716) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603593) (lf 7305793449980110340134) (lf 48934106603593) (lf 48934106603593)) (lf 17248821441) (lf 116553870311491)) (node (node (lf 1405158271937314840) (lf 1044949473161969744) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1925349) (lf 882806687940509752) (lf 1925349) (lf 1925349)) (lf 3227973) (lf 105557948629016))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135012667535654936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953526455) (lf 140754334384208) (lf 12953526455) (lf 12953526455)) (node (lf 1990887) (lf 1153029269094957112) (lf 1990887) (lf 1990887)) (lf 3408201)) (node (node (lf 5838675991) (lf 7084369475098456277038) (lf 5838675991) (lf 5838675991)) (node (lf 4362543153) (lf 936826793724870670) (lf 4362543153) (lf 4362543153)) (node (lf 139104127590573) (lf 8781695123058330501190) (lf 139104127590573) (lf 139104127590573)) (lf 3506557)) (node (node (lf 1368229) (lf 1135030259721961548) (lf 1368229) (lf 1368229)) (node (lf 1504246260973486094) (lf 8707908120375079010326) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 17114783959) (lf 878297596391964716)) (node (node (lf 1450157) (lf 137999850078246) (lf 1450157) (lf 1450157)) (node (lf 48933972287513) (lf 7674737338654227218470) (lf 48933972287513) (lf 48933972287513)) (lf 3416479) (lf 138546787221571))) (node (node (node (lf 11476770955) (lf 1135024762163740696) (lf 11476770955) (lf 11476770955)) (node (lf 2056381) (lf 1130534364192292972) (lf 2056381) (lf 2056381)) (node (lf 7852564517) (lf 8707908139066776682552) (lf 7852564517) (lf 7852564517)) (lf 3473749)) (node (node (lf 48932092846101) (lf 9371954891426951331886) (lf 48932092846101) (lf 48932092846101)) (node (lf 1663171) (lf 792714904183635988) (lf 1663171) (lf 1663171)) (node (lf 139654017663206) (lf 9076861048134287851600) (lf 139654017663206) (lf 139654017663206)) (lf 98966985670680)) (node (node (lf 11611234443) (lf 1044920335097200652) (lf 11611234443) (lf 11611234443)) (node (lf 14430150867) (lf 7674674287159932289060) (lf 14430150867) (lf 14430150867)) (lf 17248985273) (lf 1144008874291871788)) (node (node (lf 64325255864357) (lf 96767425839152) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728715) (lf 828759094365454384) (lf 1728715) (lf 1728715)) (lf 3195173) (lf 774704900767711256))) (node (node (node (lf 385039) (lf 7822284264148849655836) (lf 385039) (lf 385039)) (node (lf 4094009373) (lf 8560081960708442816524) (lf 4094009373) (lf 4094009373)) (node (lf 7449927719) (lf 8560226106682844512324) (lf 7449927719) (lf 7449927719)) (lf 3440993)) (node (node (lf 532509) (lf 8265006136212335362102) (lf 532509) (lf 532509)) (node (lf 14362927298) (lf 1062930883168370708) (lf 14362927298) (lf 14362927298)) (node (lf 1657385143260479568) (lf 1153052362329145452) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 123156241842200)) (node (node (lf 6936768500368374268044) (lf 1130493676355878932) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726246480931749908) (lf 8560226089090658467876) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 14020088513050138345532) (lf 864791194952532022)) (node (node (lf 1499191) (lf 1130538758749208632) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 891809489148756016) (lf 15101305045) (lf 15101305045)) (lf 3359023) (lf 954857684640038936))) (node (node (node (lf 12013723795) (lf 7084360466799689891884) (lf 12013723795) (lf 12013723795)) (node (lf 4362592303) (lf 9076861010750892507148) (lf 4362592303) (lf 4362592303)) (node (lf 1908967) (lf 1153051260133146692) (lf 1908967) (lf 1908967)) (lf 3482023)) (node (node (lf 1351717) (lf 7896161332227578953792) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 9076590800270807924758) (lf 42336231399437) (lf 42336231399437)) (lf 16980549861) (lf 864776894858919964)) (node (node (lf 8781505959783715651750) (lf 1130500274499485732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419557713788998) (lf 7305703377987562766374) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 9445881521099197104318) (lf 1008911880586788928)) (node (node (lf 9076626847213796245654) (lf 108862053744710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752589668572) (lf 140749300236336) (lf 140752589668572) (lf 140752589668572)) (lf 3359035) (lf 98960878764056)))) (node (node (node (node (lf 1597587) (lf 123151745351704) (lf 1597587) (lf 1597587)) (node (lf 1515701) (lf 138004682096728) (lf 1515701) (lf 1515701)) (node (lf 1925315) (lf 8707755016679445807160) (lf 1925315) (lf 1925315)) (lf 3440973)) (node (node (lf 118209782145171) (lf 7896071250339426730030) (lf 118209782145171) (lf 118209782145171)) (node (lf 9445602264933595545776) (lf 1062927584633487374) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 138554371817644) (lf 1153051260267364422) (lf 138554371817644) (lf 138554371817644)) (lf 3408255)) (node (node (lf 1908903) (lf 9298167936022699835476) (lf 1908903) (lf 1908903)) (node (lf 6510223437) (lf 1153055655092715542) (lf 6510223437) (lf 6510223437)) (lf 16577650871) (lf 864785690951942188)) (node (node (lf 3691421747) (lf 1130533259983028262) (lf 3691421747) (lf 3691421747)) (node (lf 761939) (lf 936839987864404006) (lf 761939) (lf 761939)) (lf 3383707) (lf 1008922871206674499))) (node (node (node (lf 42334217674763) (lf 1144052852273938456) (lf 42334217674763) (lf 42334217674763)) (node (lf 2056383) (lf 140754334629998) (lf 2056383) (lf 2056383)) (node (lf 15638241477) (lf 9076861034940148318264) (lf 15638241477) (lf 15638241477)) (lf 3490135)) (node (node (lf 1269899) (lf 864790089333997620) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 7305739396888977145876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139654017630382) (lf 1071986461069115480) (lf 139654017630382) (lf 139654017630382)) (lf 105557613084696)) (node (node (lf 1417261) (lf 140747891376140) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 7305793448880598712356) (lf 14430134419) (lf 14430134419)) (lf 140753999036600) (lf 107214061240366)) (node (node (lf 93091568025198314593337364) (lf 1062946279485440048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956932425629850) (lf 9076626843361478115376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326245) (lf 85766739034136))) (node (node (node (lf 11879440525) (lf 9371810766343270563868) (lf 11879440525) (lf 11879440525)) (node (lf 12953559213) (lf 1153022669072302092) (lf 12953559213) (lf 12953559213)) (node (lf 16040927463) (lf 1153035866970128452) (lf 16040927463) (lf 16040927463)) (lf 3162467)) (node (node (lf 794689) (lf 8265096208204882935862) (lf 794689) (lf 794689)) (node (lf 48933166964805) (lf 9003074038853966594068) (lf 48933166964805) (lf 48933166964805)) (lf 7852679219) (lf 138546787147800)) (node (node (lf 8707709974640019669132) (lf 1130537656821645332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704470204565) (lf 9076734923155465437220) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513900345131196) (lf 1135007172595253302)) (node (node (lf 65424633258023) (lf 936856485035114564) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832803997) (lf 9002902917461288992816) (lf 14832803997) (lf 14832803997)) (lf 3522863) (lf 1144008871808172056))) (node (node (node (lf 46731190542357) (lf 7896071249239915102252) (lf 46731190542357) (lf 46731190542357)) (node (lf 516151) (lf 7231916388498450808846) (lf 516151) (lf 516151)) (node (lf 16040960235) (lf 8560226107782356140102) (lf 16040960235) (lf 16040960235)) (lf 3252619)) (node (node (lf 10773348927598900822020) (lf 9298122889031309770816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551661581) (lf 8781478923887937257494) (lf 59928551661581) (lf 59928551661581)) (lf 16443547829) (lf 85767007789084)) (node (node (lf 1450033) (lf 1130512369127571492) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 9076590809066900946982) (lf 135804116066455) (lf 135804116066455)) (lf 141304359002305) (lf 1135012667535679552)) (node (node (lf 31339772813337) (lf 1062958374113345606) (lf 31339772813337) (lf 31339772813337)) (node (lf 843877) (lf 8781713125362212110384) (lf 843877) (lf 843877)) (lf 3350935) (lf 1008905279020367896)))) (node (node (node (node (lf 2483200005) (lf 117653516156952) (lf 2483200005) (lf 2483200005)) (node (lf 516139) (lf 1062977065811017832) (lf 516139) (lf 516139)) (node (lf 1876069) (lf 1153030368606601272) (lf 1876069) (lf 1876069)) (lf 3359055)) (node (node (lf 14362787991) (lf 1008901980485648430) (lf 14362787991) (lf 14362787991)) (node (lf 1153027620096901296) (lf 9076861011850404134926) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 909419) (lf 1062963868517204048) (lf 909419) (lf 909419)) (lf 3539327)) (node (node (lf 1515697) (lf 698136016963354636) (lf 1515697) (lf 1515697)) (node (lf 5436448841) (lf 6789194542823244169252) (lf 5436448841) (lf 5436448841)) (lf 9372058511608756486326) (lf 94568939356204)) (node (node (lf 12282388627) (lf 140754334040102) (lf 12282388627) (lf 12282388627)) (node (lf 1810643) (lf 1098969576328855590) (lf 1810643) (lf 1810643)) (lf 3277079) (lf 1135024762163740739))) (node (node (node (lf 9887797121270128132100) (lf 7084333436405832597532) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056363) (lf 6789077436038792790028) (lf 2056363) (lf 2056363)) (node (lf 16443547845) (lf 7674737355146901635140) (lf 16443547845) (lf 16443547845)) (lf 3391835)) (node (node (lf 846763051944411276) (lf 9371810779537410097204) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15302435010) (lf 7674728321559367811092) (lf 15302435010) (lf 15302435010)) (node (lf 7449976881) (lf 1108016358136594520) (lf 7449976881) (lf 7449976881)) (lf 5100822552)) (node (node (lf 59926672416805) (lf 882790748645785614) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327135158293) (lf 1153029267752779812) (lf 64327135158293) (lf 64327135158293)) (lf 2072827) (lf 1008901980485607470)) (node (node (lf 103916265447589) (lf 1130538758212337712) (lf 103916265447589) (lf 103916265447589)) (node (lf 8389402717) (lf 882802289893998640) (lf 8389402717) (lf 8389402717)) (lf 3260711) (lf 1008892084880637976))) (node (node (node (lf 1712269) (lf 1008892084881031196) (lf 1712269) (lf 1712269)) (node (lf 12685058205) (lf 891789697939456012) (lf 12685058205) (lf 12685058205)) (node (lf 16577847527) (lf 1098986069003272260) (lf 16577847527) (lf 16577847527)) (lf 3211625)) (node (node (lf 6510092313) (lf 105558217130048) (lf 6510092313) (lf 6510092313)) (node (lf 57730333745223) (lf 1153011674626949142) (lf 57730333745223) (lf 57730333745223)) (lf 2007157) (lf 774708756574732316)) (node (node (lf 61026184060967) (lf 1130504671606538262) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098995421161226388) (lf 1071946878650351652) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2089087) (lf 105558217089088)) (node (node (lf 93696104730988573316399126) (lf 1044942876092203076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17114587351) (lf 8560226095687728234544) (lf 17114587351) (lf 17114587351)) (lf 3375413) (lf 95662343831576))) (node (node (node (lf 117108525670547) (lf 1008900880974020652) (lf 117108525670547) (lf 117108525670547)) (node (lf 1040447) (lf 8707691943194918322190) (lf 1040447) (lf 1040447)) (node (lf 16040943787) (lf 1153035867104346182) (lf 16040943787) (lf 16040943787)) (lf 3449251)) (node (node (lf 125906229502117) (lf 9372081002112122585152) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114947084) (lf 1153029266813255702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826975031351) (lf 963856087936163868)) (node (node (lf 1369129474381430828) (lf 1062939682415673380) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108003719927611542) (lf 828753596807315494) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17249050849) (lf 13086851144)) (node (node (lf 1405158271937331252) (lf 1130538759688732742) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 942183) (lf 1153052358302613552) (lf 942183) (lf 942183)) (lf 3547567) (lf 1008906378532012056)))) (node (node (node (node (lf 2617434119) (lf 1008922871206674456) (lf 2617434119) (lf 2617434119)) (node (lf 1564861) (lf 1130537662458789992) (lf 1564861) (lf 1564861)) (node (lf 7047258149) (lf 1044936275599753272) (lf 7047258149) (lf 7047258149)) (lf 3539279)) (node (node (lf 5972893719) (lf 1144009971320061998) (lf 5972893719) (lf 5972893719)) (node (lf 614467) (lf 1153003977911222292) (lf 614467) (lf 614467)) (node (lf 909359) (lf 140751447720016) (lf 909359) (lf 909359)) (lf 94568939094040)) (node (node (lf 1400875) (lf 882790748511567884) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 792723700276658212) (lf 1728595) (lf 1728595)) (lf 17249001705) (lf 1008900880973979692)) (node (node (lf 1482805) (lf 1130511270421233712) (lf 1482805) (lf 1482805)) (node (lf 1827027) (lf 9076861025044543668262) (lf 1827027) (lf 1827027)) (lf 3473695) (lf 1144037461594194016))) (node (node (node (lf 11611119757) (lf 8264952078723155656732) (lf 11611119757) (lf 11611119757)) (node (lf 4362575917) (lf 6789194529629104635916) (lf 4362575917) (lf 4362575917)) (node (lf 1892455) (lf 8781541999571487998020) (lf 1892455) (lf 1892455)) (lf 3539291)) (node (node (lf 8117414155484147122316) (lf 7896161325630509187124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5839069255) (lf 891794095985967124) (lf 5839069255) (lf 5839069255)) (node (lf 7315726417) (lf 9076861061328427384936) (lf 7315726417) (lf 7315726417)) (lf 117658683621400)) (node (node (lf 90673421238059478307651596) (lf 1062934733740933134) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632900) (lf 8707755005684329529380) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2072701) (lf 1008905283517022260)) (node (node (lf 9002857885867424759972) (lf 1130512370469748792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241820701) (lf 9002893910262034235440) (lf 6241820701) (lf 6241820701)) (lf 3391789) (lf 810742494416699416))) (node (node (node (lf 1543675923) (lf 8265105201110486532124) (lf 1543675923) (lf 1543675923)) (node (lf 16980091037) (lf 1044912086343942156) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 8781695121958818873412) (lf 16577781927) (lf 16577781927)) (lf 3285391)) (node (node (lf 1351843) (lf 1135012667535720512) (lf 1351843) (lf 1351843)) (node (lf 57730333810761) (lf 7305703369191469744150) (lf 57730333810761) (lf 57730333810761)) (lf 16980549875) (lf 783712101566103580)) (node (node (lf 91277957943850287122169870) (lf 140754333909014) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426915254343) (lf 9003074047650059616292) (lf 65426915254343) (lf 65426915254343)) (lf 141304358953199) (lf 963875884313002048)) (node (node (lf 135801968320663) (lf 1130534361507938372) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401323098192) (lf 1062946276331159600) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3424567) (lf 1008901980485435416))) (node (node (node (lf 116560313360530) (lf 8265105209906579554348) (lf 116560313360530) (lf 116560313360530)) (node (lf 12819292335) (lf 1153029266276384782) (lf 12819292335) (lf 12819292335)) (node (lf 8389500973) (lf 1098987168514900038) (lf 8389500973) (lf 8389500973)) (lf 3391869)) (node (node (lf 10847144907794593103878) (lf 1144031961552699464) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436399631) (lf 8707800033984021921814) (lf 5436399631) (lf 5436399631)) (lf 13798732086115580952630) (lf 1134992876326379548)) (node (node (lf 12953460911) (lf 1130500274633703462) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603545) (lf 7674728331454972461094) (lf 48934106603545) (lf 48934106603545)) (lf 1157564759124213952) (lf 117653516156995)) (node (node (lf 106115288719541) (lf 1130531063778312272) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990885) (lf 8560172056890246201400) (lf 1990885) (lf 1990885)) (lf 3293509) (lf 105558217064472))))) (node (node (node (node (node (lf 1204363) (lf 1144019866924613656) (lf 1204363) (lf 1204363)) (node (lf 1515703) (lf 127553751547992) (lf 1515703) (lf 1515703)) (node (lf 1892547) (lf 7674737348549831868472) (lf 1892547) (lf 1892547)) (lf 3457353)) (node (node (lf 47832447000599) (lf 7896026214343152943150) (lf 47832447000599) (lf 47832447000599)) (node (lf 11806208975238779568176) (lf 8707800029585975410702) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 138554371817700) (lf 1153049061244076102) (lf 138554371817700) (lf 138554371817700)) (lf 3539325)) (node (node (lf 15637733541) (lf 1144037459110920268) (lf 15637733541) (lf 15637733541)) (node (lf 1504262754050588686) (lf 8781695096670051434518) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 17114783927) (lf 810742501865848876)) (node (node (lf 12953460909) (lf 1044926383417786406) (lf 12953460909) (lf 12953460909)) (node (lf 53332287234073) (lf 891803991590617126) (lf 53332287234073) (lf 53332287234073)) (lf 3449251) (lf 139646433067075))) (node (node (node (lf 13624254603) (lf 1144031961552699416) (lf 13624254603) (lf 13624254603)) (node (lf 1564851) (lf 1099008061853302892) (lf 1564851) (lf 1564851)) (node (lf 6778560549) (lf 8781695115361749106744) (lf 6778560549) (lf 6778560549)) (lf 3408215)) (node (node (lf 5973155865) (lf 7084369478396991160372) (lf 5973155865) (lf 5973155865)) (node (lf 1728707) (lf 8560081965106489327636) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983726) (lf 1062977062656868440) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 100066497314840)) (node (node (lf 15772000427) (lf 1130531059214909452) (lf 15772000427) (lf 15772000427)) (node (lf 16309199059) (lf 828752497295687716) (lf 16309199059) (lf 16309199059)) (lf 16443580601) (lf 1144008871808360492)) (node (node (lf 64325255864341) (lf 138000521166896) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056403) (lf 8560118009296671146032) (lf 2056403) (lf 2056403)) (lf 3227941) (lf 783712100156669976))) (node (node (node (lf 11745222795) (lf 7896071240443822080028) (lf 11745222795) (lf 11745222795)) (node (lf 8389107757) (lf 7231952416195958210572) (lf 8389107757) (lf 8389107757)) (node (lf 7986798663) (lf 8707800059272789360708) (lf 7986798663) (lf 7986798663)) (lf 3473761)) (node (node (lf 794653) (lf 9298023804341949300790) (lf 794653) (lf 794653)) (node (lf 15436669122) (lf 1071938082557329428) (lf 15436669122) (lf 15436669122)) (node (lf 1657385143260282928) (lf 1153055660864077932) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 123151745310744)) (node (node (lf 8707709976289488486564) (lf 1130504671472320532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726248130400518164) (lf 8707800041680603316260) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 114852565098911132447113276) (lf 100066497462326)) (node (node (lf 31339772698647) (lf 140754334187576) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 8560181059691454447664) (lf 16980386013) (lf 16980386013)) (lf 3408175) (lf 963864884028997656))) (node (node (node (lf 14161207443) (lf 8264961094718503436332) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 7674584203072756809742) (lf 532543) (lf 532543)) (node (lf 1908965) (lf 1153052359644790852) (lf 1908965) (lf 1908965)) (lf 3195253)) (node (node (lf 29140078338053) (lf 8265096213702441074752) (lf 29140078338053) (lf 29140078338053)) (node (lf 59928820162629) (lf 1153018271696814102) (lf 59928820162629) (lf 59928820162629)) (lf 16980549845) (lf 878307490923020316)) (node (node (lf 8781442908838841073806) (lf 1130504672546062372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12617969311018801217558) (lf 792724799788285990) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 9408965512754617893054) (lf 1008911876090257472)) (node (node (lf 9076653869361651826838) (lf 138001997561926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564942032) (lf 8707908134668730171440) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391803) (lf 98961147199512)))) (node (node (node (node (lf 106663500726410) (lf 138546787188760) (lf 106663500726410) (lf 106663500726410)) (node (lf 1581241) (lf 138005084799064) (lf 1581241) (lf 1581241)) (node (lf 1925283) (lf 8781541992974418231352) (lf 1925283) (lf 1925283)) (lf 3457357)) (node (node (lf 12215050386) (lf 8265006131814288850990) (lf 12215050386) (lf 12215050386)) (node (lf 1153027620231151800) (lf 140747018534926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1135037413930598572) (lf 1153052359779008582) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3441023)) (node (node (lf 1450149) (lf 9371954912317672259668) (lf 1450149) (lf 1450149)) (node (lf 663629) (lf 7674593222366639472676) (lf 663629) (lf 663629)) (lf 140204310421687) (lf 878307491996762156)) (node (node (lf 12282405043) (lf 1071947981182058534) (lf 12282405043) (lf 12282405043)) (node (lf 761931) (lf 8560226090190170095654) (lf 761931) (lf 761931)) (lf 3195149) (lf 1135023662652096579))) (node (node (node (lf 42334217674757) (lf 7084324429206577840156) (lf 42334217674757) (lf 42334217674757)) (node (lf 1466539) (lf 1130538762775740532) (lf 1466539) (lf 1466539)) (node (lf 16443613413) (lf 1153051259327840312) (lf 16443613413) (lf 16443613413)) (lf 3178841)) (node (node (lf 1286173) (lf 7822284277342989189172) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 8560117993903508357140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144045712696983726) (lf 1099008059235991640) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 107215269134360)) (node (node (lf 26941055131661) (lf 738675560569667598) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 7674728330355460833316) (lf 1744981) (lf 1744981)) (lf 1024123) (lf 95668450983982)) (node (node (lf 101716973740197) (lf 1130533260654116912) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810525) (lf 1153022671488221232) (lf 1810525) (lf 1810525)) (lf 3162407) (lf 85767007469592))) (node (node (node (lf 1450127) (lf 85767007830044) (lf 1450127) (lf 1450127)) (node (lf 12953559197) (lf 7305793435686459179020) (lf 12953559197) (lf 12953559197)) (node (lf 16577798375) (lf 1044942872669519940) (lf 16577798375) (lf 16577798375)) (lf 3309923)) (node (node (lf 4362313753) (lf 8265105215404137693238) (lf 4362313753) (lf 4362313753)) (node (lf 57729259987013) (lf 9076861015148939018260) (lf 57729259987013) (lf 57729259987013)) (lf 16577896691) (lf 138551552344088)) (node (node (lf 8707709976289488437388) (lf 140754333892628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269653364932) (lf 1153035864822644772) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445872513900345000124) (lf 1144014371850010678)) (node (node (lf 65424633159703) (lf 1130517868833275972) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353181) (lf 9076689893756261417008) (lf 16980353181) (lf 16980353181)) (lf 3178801) (lf 810743593928343576))) (node (node (node (lf 46732801155093) (lf 8265006130714777223212) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341879) (lf 8560081961807954444302) (lf 8523341879) (lf 8523341879)) (node (lf 15906726091) (lf 8707800060372300988486) (lf 15906726091) (lf 15906726091)) (lf 3277175)) (node (node (lf 12148121765) (lf 9371909865326282195008) (lf 12148121765) (lf 12148121765)) (node (lf 100344827939109294114947140) (lf 1153022669743390742) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443416757) (lf 107212853313564)) (node (node (lf 3288719405) (lf 936838892849070116) (lf 3288719405) (lf 3288719405)) (node (lf 1108007568553951430) (lf 1153018272770555942) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249067233) (lf 1135014321366990912)) (node (node (lf 35737953558553) (lf 1130533262130511942) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 9076861030542101807152) (lf 942181) (lf 942181)) (lf 3375425) (lf 1144013269854748696)))) (node (node (node (node (lf 4630814725) (lf 123151745384472) (lf 4630814725) (lf 4630814725)) (node (lf 417835) (lf 1130533264412213352) (lf 417835) (lf 417835)) (node (lf 7315726437) (lf 936849883469054008) (lf 7315726437) (lf 7315726437)) (lf 3408207)) (node (node (lf 31337759301653) (lf 1144009971320029230) (lf 31337759301653) (lf 31337759301653)) (node (lf 1597507) (lf 1153052356020912142) (lf 1597507) (lf 1597507)) (node (lf 909415) (lf 1071971067906162768) (lf 909415) (lf 909415)) (lf 89620666875928)) (node (node (lf 1908913) (lf 738675560435449868) (lf 1908913) (lf 1908913)) (node (lf 6510223437) (lf 7231916400593078714404) (lf 6510223437) (lf 6510223437)) (lf 17249001717) (lf 107213927055404)) (node (node (lf 16308953267) (lf 828759096714264624) (lf 16308953267) (lf 16308953267)) (node (lf 1810635) (lf 1107976775717814310) (lf 1810635) (lf 1810635)) (lf 3490077) (lf 1144031961552699459))) (node (node (node (lf 10537246859) (lf 8264925057125391384604) (lf 10537246859) (lf 10537246859)) (node (lf 9224227824150015983770) (lf 6789140486433576091660) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547813) (lf 891820484265033796) (lf 16443547813) (lf 16443547813)) (lf 3440987)) (node (node (lf 990878240020267148) (lf 954862082686779444) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125358554259650) (lf 882786896731209748) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449944145) (lf 140753461166168) (lf 7449944145) (lf 7449944145)) (lf 13086851096)) (node (node (lf 59926672416781) (lf 137998239465486) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327403610181) (lf 7674737337554715590692) (lf 64327403610181) (lf 64327403610181)) (lf 2089211) (lf 1135002774548742190)) (node (node (lf 101716973625493) (lf 140754334122032) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321693) (lf 8560172052492199690288) (lf 6510321693) (lf 6510321693)) (lf 3309863) (lf 1134992876326060056))) (node (node (node (lf 14027202701) (lf 1134992876326453276) (lf 14027202701) (lf 14027202701)) (node (lf 16980091061) (lf 8560181039900245147660) (lf 16980091061) (lf 16980091061)) (node (lf 16040911047) (lf 1107993268392230980) (lf 16040911047) (lf 16040911047)) (lf 3309929)) (node (node (lf 1297089473536032792) (lf 954868679756546112) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 48933703852101) (lf 6494001593950499291158) (lf 48933703852101) (lf 48933703852101)) (lf 68727329169461) (lf 774704902311346204)) (node (node (lf 61026184060943) (lf 1130512368188047382) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098999269653250196) (lf 1098968476817227812) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1720444884832141374) (lf 107215269232704)) (node (node (lf 101717107859607) (lf 1130531062973005892) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 8707800048277673082928) (lf 1843297) (lf 1843297)) (lf 3391797) (lf 95662612267032))) (node (node (node (lf 117110136348821) (lf 1008900880974053420) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953575607) (lf 7305793436785970806798) (lf 12953575607) (lf 12953575607)) (node (lf 1941613) (lf 1044943972181147718) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 1026919682631049378) (lf 123151745384520) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 100344827939107644646129676) (lf 891795195497594902) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13798732086116386390070) (lf 1008895937198424092)) (node (node (lf 11879702701) (lf 1130533259848810532) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568553853078) (lf 8707691956389057855526) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17249050817) (lf 117658683621448)) (node (node (lf 1405154423445291032) (lf 140754334302278) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 106994141370981130044981282) (lf 7305793459875714990136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821) (lf 1135007169977434136)))) (node (node (node (node (lf 4764917767) (lf 1135023662652096536) (lf 4764917767) (lf 4764917767)) (node (lf 1548467) (lf 1130538761970434152) (lf 1548467) (lf 1548467)) (node (lf 7315693637) (lf 1062950674377670712) (lf 7315693637) (lf 7315693637)) (lf 3375445)) (node (node (lf 48932092846103) (lf 7896161322331974303790) (lf 48932092846103) (lf 48932092846103)) (node (lf 680003) (lf 7674584206371291693076) (lf 680003) (lf 680003)) (node (lf 8523735087) (lf 8707908152260916215888) (lf 8523735087) (lf 8523735087)) (lf 107213926793240)) (node (node (lf 3154485291) (lf 891797947766325260) (lf 3154485291) (lf 3154485291)) (node (lf 5839167571) (lf 8707655926492527198244) (lf 5839167571) (lf 5839167571)) (lf 17249001657) (lf 1008913530458210348)) (node (node (lf 31339638579237) (lf 891809493645049904) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827019) (lf 1153055656166457382) (lf 1827019) (lf 1827019)) (lf 3490079) (lf 1144037459110920259))) (node (node (node (lf 94568470126730) (lf 8264961085922410414108) (lf 94568470126730) (lf 94568470126730)) (node (lf 8389140541) (lf 7231916387398939181068) (lf 8389140541) (lf 8389140541)) (node (lf 7986815079) (lf 9002902928456405270596) (lf 7986815079) (lf 7986815079)) (lf 3318163)) (node (node (lf 188431) (lf 9298167918430513791028) (lf 188431) (lf 188431)) (node (lf 6912925767) (lf 8560181044298291658772) (lf 6912925767) (lf 6912925767)) (node (lf 7315726385) (lf 1153051262549065832) (lf 7315726385) (lf 7315726385)) (lf 117653516083224)) (node (node (lf 130303739125925) (lf 1071941932995690510) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762089264516544363790356) (lf 9076689887159191650340) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 14020088513050675347548) (lf 1008905279020490804)) (node (node (lf 9002857885867424759956) (lf 138001058037816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389369933) (lf 9076680886557006659632) (lf 8389369933) (lf 8389369933)) (lf 3440941) (lf 864785690750451736))) (node (node (node (lf 10134659219) (lf 9298167905236374257692) (lf 10134659219) (lf 10134659219)) (node (lf 9298023808193998979228) (lf 1062926485121859596) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15503777959) (lf 1153049061109858372) (lf 15503777959) (lf 15503777959)) (lf 3375473)) (node (node (lf 1368227) (lf 1144019866924679232) (lf 1368227) (lf 1368227)) (node (lf 12101460473106039095364) (lf 792716003695263766) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16443662549) (lf 878297595318222876)) (node (node (lf 131403519221927) (lf 747687708499165220) (lf 131403519221927) (lf 131403519221927)) (node (lf 48934106488855) (lf 9076861023945032040484) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099734106334) (lf 963875879145463872)) (node (node (lf 7010591510958326464662) (lf 140750642962500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345490641) (lf 1071953475720118320) (lf 141302345490641) (lf 141302345490641)) (lf 3178809) (lf 1135002771930857496))) (node (node (node (lf 116560313417877) (lf 9298167914032467279916) (lf 116560313417877) (lf 116560313417877)) (node (lf 17114325175) (lf 891790797451083790) (lf 17114325175) (lf 17114325175)) (node (lf 7315497005) (lf 1107994367903858758) (lf 7315497005) (lf 7315497005)) (lf 3416479)) (node (node (lf 10847144912192639614982) (lf 1135030259721961544) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449747471) (lf 1062931982679998486) (lf 7449747471) (lf 7449747471)) (lf 17114783987) (lf 1144003926019784732)) (node (node (lf 1450159) (lf 1130504672680280102) (lf 1450159) (lf 1450159)) (node (lf 53332287348761) (lf 882796792335859750) (lf 53332287348761) (lf 53332287348761)) (lf 3187075) (lf 123156241842252)) (node (node (lf 12416639157) (lf 1062963871671484496) (lf 12416639157) (lf 12416639157)) (node (lf 1876163) (lf 8707746009480191049784) (lf 1876163) (lf 1876163)) (lf 3342661) (lf 954868679756480536))))))
set_option maxRecDepth 524288 in
private def p19977 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf54693405d966e2d0c5928a9f168a110415c8b0f08ba2b441af805c88bb2d0c5a282d5164a0ae45878d91169a117433b86531b1a145a22ec0db168a110414d85af0c0203fc6d182c285732a7c15c8b4d08ba04246c38b1a85732d1416a835d1afe180c300863f0cee195c317838b06722cbc19782b89a8b351423146218cfe18826d6c419169a146c5a5434b853636b21a4c34b069136ae5a28dab08c50abe14c82ae9b63036c07f42b581b6110c15a42b985422d146b484150571348e22180db01fe16e42f686590ce6348a6d7cb4b0a4a2d3a6d6c35f058536ae20c85169aef036c6bb4da9968a115c25c8b488c530e4431486750c6d369e2218d829b1b10646b44d87968a12fc25c8b47169e2d246a8c46d1aa135f600e805c968b35f46898b449afb2d146c38b3716862d14592810d161e00842258d7d169a0d740e48d4f0b7217b43398d8c9afb35f45a245e58d16179410d4d8381b6360a6d2c0870585368e1ac81c50129367e1af8d9e9b4310a46c54d9f8536112c3388357838e36121aac355072a0d5a6c8c0211b21363627d84cb1b1936760518a9e9b37028c5a14d99813a2d0a6cbc0a7168519c633882c29b2b0f3405b4d9387f612a21cfc3a5073e0dba2c9cb2516360a143fd828b1996093c3d68d6d01622a7a1f9c22102c50fc633b859287df0fcc1f682b5838e03fa0f3c2a10569022e1f883ef07da0d8c0f381cb0c06022c27d4d919afe19c46a7c0db1a9d0db60e481c706da2d326c7c4070812003a6bdc29b039e079c6c286719af6180a045c63f0ce10006000808a9b1b2d2c2918b4e9a9f11246a74d8b88da122a6c4c46d09510db61b68ad09b0f14a45a744fd825208da27cc4fd07ea13e26c2c0db089603fa6c1c15301f936060a880489aff0a6c223835d058535f628e8b4e9af718fc2db4417882e118a6bccd3b0ca535de0aa80fc86ef0a642118337055d0ade15182b686eb0dd41ce83769aeb0c941b9464d854219326b9c1cf0b29079e2238363058507960f2822703cd34ce06c8d328b2b036c0e1c443003a03fa02ec0db00ba025c0e380ff011616d432e85948383070c10f81c09ae30f146b7c3d107c535b602f807889230f141f1448d89220fec2464d6b8d06170633285c09ad311042314517969e145c5a54d67823e05726b2c43901ed0d261a483ac9ac70a8415c4d6184fa077a6aac05f012117260ae85310b9116f66aa85bc9abf017c03e4bd997ae2f642588bd49a87086c6a1867a9aab19fc346407580ea35526aec57b07d105a613c81689ab7083c14943eb844208a40c1829087d30fac1c983e89ab31a542f5c21b0bea17aa6abc68f0bbb19d42ee4d55879a02e205dc0a90175354e107828a864f0c9c26946678cf2199a6a8c55d0949353e0e480fe9a9b09e41454d4b82a212a26a4c29b00420b0a6a3c5a90cd31974334466d81be116420945d38cda174a6a2c4ad0ca525364e181a31299188e33a862299af14bc66b4d438d1617926a0c265050d34fe11f85409a7b0ed429f42ad85320ab269dc6770c0103ae06c80ea9083210406487ac8a8314bc2a04d3982c612a229fc52f0a7d34de29782430a8134d614c841b05b20ab2699c1a3083a00540764d3188360b6c2314d2f8b5e19dc2ef44cf80be01ea1c7c2470902151217cc3d3099d05a6091817902d10bce179838f05f134b629a83cb09ce154a2a8c3bf08f6335a267c5370ae609ec2b242958a6a153c2a884cf085e104a149c295043a0a4a695c47305c513fe29b84ff0ac60e742694ce982f233a2694c2a306da0b2622d82c89a4f0a042b34d25883a03aa691c4fb07de118a690c197046d347e277852a9a3b063c0f04d1b8b4a178268cc6770ca5159e29b85668bc719742f14d178542345606e800e928310c415c493f928224fc1d645fd8c7e17f22d2c6790b49344e2288d0e8b5b018411b45838b0616b2014c0ad0051344615182c49a1f0a8c163445f8546117a2cec5890b39336e003808e8c37336c30d4d0d88da1292685ccff0cf5117e22f82c69a13017c0474bcb89622f2a0bbc12302ee05a230ac6150d161902683c075001d341615182c88b2319b42c84d0384a20a42680c41b083e132267cc0a919f133fe345861499fb14d42a845f98cf217e22c4c5890c3533ee33f85bc8c5b192c31645878b0e18a2679c0a919e533e612780ba99ef17f431f85aa99eb09346724cf3879e33ca2b0c5370ac133ce12e80ba99e311b4244465f8cbe131a677c5d90cea1a02676c12302c91016202840b09491a261fc83fb0949197e344868b0cbd19f633e847d0d06131c331c5890cc519f6122867c99d7333c33d4ce9849a0a2a673c0e101c608da672c1230295338e2c6828699c303bc12981448baf19fc2eb4369863e0da266accd50991337e1518457058d333623e813c8cfb0f0c23e85448cc3063c0918253046d163666985f08b0b14bc123847d098e197c330858d0b0a185433e8ccc99bb02ec05b825500f9193621a82b68be7168c256c6770b5d12ae25584030959162e2c585f28b9b162c2e645598a6215622bfc57f0c9a0fda2e4c5c90ab1336e33286908b931a4433285c88b8b1a2c2e24cd9864a0d4a66bc4c70a8a33563308cd38cfe19f22cdc68b0b353346349859f8c96167a667c68b0d1133362a2838f060d332e1048cc984960a2a05cc0a90171) (ReplayFast.packedGroup 6 0xce654a82fd05fe19d46454081810232c4645837506be0b4443941f3994a11c43e040d781ae2c246588339194a02740f9433981ae2c2463180e5196205045f7805514ca0524099809d06961f020f9c0d7161205040f9804b0ce507ce63180e517de29940a4813305d21f0a06bcc63196205045f7894114ca015465282d707b625ac6168285014e17e42d085e101ae02bc19c81f3159d0ce600b84270672068c2ff858301d907ce6b68d09033a07140f945f9802e109c2fc85a506720abc0768acf065e06746af496b994a05045f784c3023232f206bc285014e035a4a0c14117de005c2138cb1026603ac2d385ab0b2217f41a58339055e0ab4567832f05d2133c65280af00a200cc0118a9486730ce4157468b997a12e433a467f884e03ac67b82ae8cfb130c6524679849a0a2c114814a8cef35642ad467599be330a238c2dd05a211c465e41419962013c54a805900a632945328117021204540878189197a2e746168b5f05ba006422180a7083a00440a087fb01fe19540f585a501d919ce05f8a9486970d2c65e8cb1059a11c66898c8a86970b6c6584141821e2d7c20e8462803f007c1a54025828211c401246718a96190a094c129082504ae2018486804b0094095466f889a3622332c39d06a1198613f8236856b007415a465d8bf21954698463d802618f232dc42d03cd196612780b88caf0d7c1b08b3e8ca30d34326464f92d625b41d6464b838e07245694649800a16da308c611003518fe00c8da68c7b0ba469a463b84fa078231cc037001d18de2bd82928c6b113468646338792095405d40b7879202da318c2fd05f629aa317c39d06a518463088b3905962cc2308c2d705a22cb2307c803018a1ed2305c5230525181e2288d048aa314bc2a8460381523372300c52f0cf917d60108d9e8bdb091c66643ef803a0fba1abc02106ad17a606c8d24871f14bc1c745478a5e151a074c0d901d103b606c80ec85630a6415842c385360b0a07ec0db01f903ee06d80fa8ab714c42ad45578a62155a2a1c52f0a85151629785448b3317d42cc454d8c9615322f3c64b0c91176e3258610800b18fc00245d98c7e180a235c66508d516e6332860e8b5f199430345958cea17622a5c67f0a95086e33f821a8b2719fc305454f8d16153a2c7c68b0bb5160632e866e8acb19e42c7446b8cb611aa1fbc65107ed158e32783f6872318f41c8455f8c6e0e422a9c6390721153e31983908a9b18ec1c8454b8c6a0e4210dc5e7043500162c080048a2f102c24444f981523652269c0211b09105606e8d64864f14e41934389854a34aa1b6c27919d10cee29c84d28257038409542e38a6e157a164c5370ac50b1e29b8564858b0a9417140b5815202d205bc0a9016d02f605480bc81ef037407b42b385420aca15bc5350a9d076e29a854c838714d42a5419b81c6066a0a7c5350aa50176117822903c1006e0e18b3700ba006c533814f00960adc0ed8d091472070c59b805d00422c3c0858b250212053c4b78a9f014202c42c987ad043a02d20edc1c3166e01740108b0f02160adc0848b250036299c0258a39029e076c6cb8592856f070c59b833b16890a0e192836e8387070c15182c708ae2d0c5a480a705062c920e1c45f05460b1c22b81c3164a2d24141cb45022a12e458d41c3968a2c3c23081e9038600641648a6683872c3c151814f058a0db45a282c716860fe41ac8d29169a110c6a78d230b7216bc16d85ed0cee2cbc31886730bbe0adc27d84f903f20cbc265855505060e245a58b4f07ae070a164c04f0235070e273857c81ff110c06d8d4501fd053e0e18ad1029e007c22f8b36829f145c0e14149829208840a741c395a22c3c16481c28717116c68742c9803a017408a8b1b1b52343a0e1cad1161e007402e82a3168a2c940e181c70b2a16e42d785ed0cee18c42ef8b43013e0b6c0fc8b2f059203341c4832f05650b2615182c883872d0c568805d05462d14592809f0a2e2c3c06d8443038e070c2dc85ed0c6219646988463165e105415b832f07160b261ac836105922d3228bc45f00b9022e236848680bb01745a18d9d168a022c20a841908362d2c597834d1ac5022e28b8ad100be2d1459b8b4305aa022c0eec44103ba34646b44517968a2cdc5a182d50116017404f85171af636b459245978862079a28bc0db08820a6c6b486530cee16bc3008da501fd117613e866086770b545a141d78b2e086c32585e881172c3c02e808b153e0cec6cc81d715a10cee02e8d971649022e6cd805d81162d1459b8b4305aa110414d833b00ba2b441af82c30c0618fc2db8b451ae6117220bc39506dd0cee0458b45166e2d0c16a844105362c9402e8ad106be19c415a405d966e2d0c5a282d501160174220805f03ba19dc3298d311b1a105c5978b4b168e0a841a6894083bb036c14d85af0c0203fc16181c506b2024a045cb0f0216022a0ebc1d71a11022e59b8b4300ba2c940ee8ad1168a110414d82d506be0b0c301863f0cae35a40458dab169907765a18b3700be0774301863f0cae0cec0848b1a86772d1416a84411a6235a46c6841709722cbc20a8b4b168e2d24150834d08da01f4270866c83bb2d1416a844105360b0c6bf8359169a0774049405d966e2d0c02e8a9f067611765a6851f169d0cee5a282d506ba35fc30086770c5e0e2c19d8dae8573)) (q (ReplayFast.packedGroup 6 0x235418f837d0a620ee46c64de38f5a236c406884107921f9443488ad09aa11f46f18d368fab09d43ea48db819603343fd480d91b603244064dab879e36aa6e8c3cf1ba1379e140816b8a0a0f54164416782d608a40b34de5876622e41c74de38cf6333c1f183d31b22237a6bbc52f11aa151c1708d769bc319ec6678d911b4e237a6efc31f0a9d36b608081e49b5335dc2a24cc38792097467985750056330a47cc3c902e636a46cc847708fe36b447c4ddd88fa05cc6cc4ddb82e6376623f8dd7861e36626eac3d30ade0a041634dd38aea0fa21f3c3c707a615ac1f34dd184ba02e268cc57304a20f1c68c82b69b9f094467e45c984ea17222adc27509ea156a6e6c3c90ae6371a0aec11f008a0572427c84f0d01372e24d8dc984ea15626e3c3d307c9067e0cf85e4851f09ec2b6828e9b8b09e40c0828a9b8711ec32fc3170cbd370623f8317101536fe138811f093a0b8402285cd82ba17341834d8580ae0fa2668c16d0521250613b828a92030efc2a248ff823e2502405c16f1015156e044855b0fab334406047ad8fca1eb442885770af615c43ea4895848e0ed443ac47d101f09d46c247d5849e21d43e0880f101a204412383b508fa09d410785450cf60624667828b0ab209e424d87d490eb093c065887511fe2404123847d04ea083c0c4828b04f2225424d85590d1a33ec6698daf0a8a00ac1d780ba8c3b09c4022849d05c20c3c30e4dbd84160a3a3d6cb2f0f5921460c48d5a8f5b21443d680c71019214606180cb10a1172e2cf85ca9b770f145a14db9849e01a405a4db7820205926dac26f1a6136ce110821d043e04040b2855d03c136c61288577169936be08f816f0279151e24083bf0a8d36b62ba8dab84ba33f26d4c47d1b31369e1e985d78ade0f9210ac3bf071d084e11e82170be20a1c10a8213027a06b42ca85be842f33ec2eb82169b4b10dc2954da38bce367e18983dc9b3b01a419f4d9b85c20bd210bc13d042e06b25cec575173936661348d709b0b15146b9cd850cf5213e31183408a87090c26b85428fcb213c3f28d730ff5365e33d8d95999e36426c6c3410c3e0b842a74cf78a5e151433d86830b7233dc1e288d511ae0c3c170854f06660bba67bc5450d0616e433d852f19ee363446a4d9184ea34c26c6c4d5061e0b842a782ef05520ccc1a788d69b0f03bc0dd4d85999e34c201cc039001d35ee01c8ce09ae735cc3f288409aef15343424d73909e3494066880c8b1b0a1c2c685449ae3126432f4d5788f615026a2c54516372c6c17741d389ea074c2abcd570aad33de2978d450cf633dc2a24d6985c20bba6b2c3d30ad60f926a5c47b05dd32f61218cbd0a85349612c8d249a8b0c742a782e111a934d61e983e29a6312642ac4d2587922c2268cc27b07a60a3c28d82c899ab335429f4d0581de06f2592c03d19e523ee1e38b4291ef0b84183480b8936197a3f2c187109e0934592880d018e1eb4584803d079a0f3c404880b101e11ec3f28c8b10211f961268275093215643468cd31a7a135c3f2820b051608a467048b98d0a214e2f383dc909f032406180cb1a0a3464429884f1a4a23da429c8531172061c59248b990a22c2401e83af079a0f3c05a88fb11fe01a423d88b904ea061c145836d04ee2254464849b01061564349859f1a57011406048b983d2081410588c91172063412184d7197a151268cc8411a320f2446d4853830e214c4808c8b84f615c41484853830e322c4298d25807a2a5232fc65f0ab1348e13b8205051534666828b091081341612682591083210406280c30ff533de23d88d499df35ac09d46778a6213d40c6867699d309dc102828e99bb09445a64ccd88b6341230dc61b060533261708cb0998733f423b82f48c3b18741834cbd99de06b2658c5590c360c1a652c28b0452051a645c27b0ae60a42631c077017130b6675854297df176c3494b9d89d20ada5afc62306792d3e27382b6969b060413c829096970f2432c4b4989ea155a5a3c57b166d2d161ce834e96870f441f24b3f84820ee4018807101652cde1e283e4965f0624592c57b1ab518762ce80c08b9b173430e462d8c5a1a4a58dc5db0d092c3e16283ac961300f405d4ad3828a2b460938486959f02c455b41fd84ee07f46644a9f8202058a54ac3c919f129ae1e480ba94cf109c1a543758b4206941ba4a65889603f251cc061033525be1e982c892d7110c23149418bca16ec09e48739a9603f2345c4391ac51346268819a8cfb189c1b24675883a0d2a013c027071119ce18f85f985ea16e42a945e9884a0d2a222c4451aed16860d2842501d90dd668d81f68697004409980ea867300740e38db083e7188c2af414187260dca040c14117de0d2c0408b5f02822fbc64581f3025a0ce465e8441020a04445ce8c2d06ea00840a08bef1b06054c2d984718ba60a140ba4375952a014433e43398102044c5af41f3991602045af8cb102822fbc0888113185a32f4053828505aa1f043fd852b02de10dc3ea80f701af09e4665408199620ce40288ca501ae012c0a080e502922fbc532813306ea322c16883db010221d458481f301462b3c6aa8d7105650dd60a08cdf17de329425d8cc2867305045f7833919160d2e689868a86730ce4652805514ca05045f781330022035c658834b0cb632f21a5c41d0bd20b542d286551ad1) (ReplayFast.packedGroup 6 0x144420422b846608ac1d582a313d2286402883011271055e1518233045617f40b2805102ae1cb4167880c8bfb1b642d5c23304560eae02881631b110c1e083823304460374207830687530b3450343a38aee0a42157c2af01be088c1198105028a041c05580ad0eea003a157c2af10221b7c373822304660514318871119be0eac1d1839b0752247c099864e855f08cc37387050dbe041c11581630e621adc0ab866f0db61cbc33a85ab0bfa165c31e82ae8e5f24e40a989868db7257c0a9892e8d6f1cc4115823302c6088c373814501521adc38186db00621cba35bc7050c6202ac05688df0d6e003a46fc0ab015a0a8400747318c62247c36c8d0e8c631c1447c8731046623e446f82230dce051438286df045608cc0b180ab015a1b64007840f0952055c38181330c6123e6382881111f20d0416982d1140d23e6083822304661b9c0a28da0902308cc115881091bf088c11986e7028a041c3bac3ff081a122a398c2fd12291b9e38280ad0156345c06e800f0d6e1b7c373891d0ddf0b2c1a046e7815a02ac06e800f1a2e1bbc0888223015208ac14589b9050a1b9c06187308ddf0ba416587748d6f0a8c054891f13920ba437780c30d6d1c1605580ad11be278c1518d150e09237e05580ad0e0a345c46f89cc8e0b248c36f82330156088c05480ad028a006c099870491bf044c4fd88db859e0d0246cc4dd056d235e0a2848c9023059440848d590de031c41748698be603f2420c3011269203625c89f0901311546a8466d88da19b2391c0dd01be046a36fc6df13522694083872306811cc6054869b018a1aba391c2db0b2e266a38cc40309151c4e21f84628dbf02b405586df001e103408384290466088c387c113060d1b7e08380dd044608cc0a2840f0852122a36cc0ab015a363a183c14509150b960118034855b16942e84107815602b415682e501ba1c8c0078307020e04dc4204107846602a411589291446041c0b2898b02aa1cc401886de820f041c25c8a14860f088c119814b05ca02b405580dd001e0ffc07b80a904561c3c36c42e5855a088c119814b015608ac05682e510121c64183816501be003c389880d108312d4495480d85da2102389c8090e250c1e40480ab015a20341838a2302aa262c06f8713001d0c1e40680ad009202ac056815701be003c150830690830a8425a89da901321044048928908304cc09b897482af21040ab8153131d21061d583a307360ea44988155127d2046056804885cb088c119814b135a0b9448d42ad844608cc0a582ad135a246c39182e592c604e405580ad0e320bb44cd82a105ca003a391c91b135a02ac05680dd1a2e003c4cd82a305da267c3ba82cf022626a2157c98102a624d2156c2ad044608cc0a58811015602b41578135026e245c06e800f0e461304491472380a210342038233045634e2157c2230466052c15682af0e311c3e66580c50e1d0abe055822301520e6c05682af001e101c20686d9094a11ec3918cfd0ada15ac38780d30e3d0abe11180a90736102420786d5094a11ec3908cfd0ada15ac157870a8e3302ac05687150e2e003a388c0ab015202b4382c705001e1b64061869e8e0b02a436a80c30d390c1e38b8045126a0bb448a42e58802079a157c0d30e350ab611182330296204405583a3045602b4494898b055a003c06e8409081e25d40998d0f13da1c4415e82af0e3216c42d28675069628542128a27094a141429182c8855f02b42258021055d0ab61118233029620444c58929092602b415082a313b227b4009844b00420ab44ba8133084e03ac17285a2855b0ab40898a1485cb12b4157cd8301fa360449e42ad93160a8c4f6802108960a844ec8013122608cc054822b059e106c42085fd0bb20abc156863d05860ee4172831f0a96185c183804102a6058c36f80310e0921062db863f098624f402889fe902302ac05680df001e20444948841020a25d2420c1330e271c4c0868a148e270a8c4f682a113b20b3c3894811908204d438b88d510220e6c09a871711aa088c23d88691259235609a82a104460e6c17684bf13aa11ec4ef88698e46148c0a748418542210409b871705da25a408384bf13a9210648b8107102312fc492480d815602b43828703001d202609a891688e714ec23983ac89e30ecc6cd44e389c613c420947e58b1218aa3e0c0cd0d911eb606686c488df0f342ba84e70a8d0d061a080c9101211bc3d687e50682032423f87c08f5b1eb446d880d068203243f287c102e60c3c6cc856f102111be1a080c90f5a210446d880d07921f943e083e9061223e46d38810871f14bc6d443418f5a23543d687e511b6203442083c906820e3c2a3886911ba12041df8247091a33dc663438f8f5a235c3f2886911b620342ba838e858b11bc162438f91be09d446e83bf1ae60e3a46bc7ad11b620342b787ad11b620341e988410ff70f241f2454784ba0ada1f3cd950c110d063d688410682236c40683c911aa13543f2886909d223741238de10a8d0d0626a87ad0ff61f94434884111b620341e488ad04820f9c46a8d6f11ae0d0446c8b431b4e15d46614d6f89aa139c6d38cc391ba237c6cb8546868323541708309048201bc18f837d07720d046bb862511ba16e466143e789aa1eb43fd884111b620341e48d6f11b2378c46e8dd109ce0f9c03488d711be))) (q (q (ReplayFast.packedGroup 6 0x17fc2568583021a2de45268c3105f6111460a801d1a522b52526c46d0c7a337c60a49358a3a148433f84c1183519fe591851d0a3214846118935180a044c595867f026601545264b238a4214746028c23089e2c8a6c6cc15059a30126c4cc07059a2fe26c1cc4d059a31d26c0c1a5026a03a26b9cc65059a3232586cc0518d22cd457a8d8117052b565868aef1ae62b526c0c09f038e06940fb433989b60fd419c4d7796a6307c6578d73802e16826a3cd4701d935c60d28c54926b24d46194b23859a343c60a4b2196420b345914b8b97160b345c14d6f849e2f7a6b2c3a5072e0d3a6b0c05905250e761e2834f073a0f925a0cb41059a2cd2268c23b02e611f42684d598aea151a6a8c579056d021e0c680869a9b15dc6e74d3789d234da513c173050d262e2bb8a26909f14c408f8d591b951ade2a184d7109d08ce13a80c083b7096c0ed422384da262a00ac0150d6d052e119866f08ee088c0a541dd804207721c7c23f071d085e1208216833302ac0cc4d398a1a0dba67bc0cd19ed34de12b814e9a2f089c10e81bc84df03741374923879e053a2abc24b1a9901de12a807684df03840a341d584de155c0ea490b92161ffc1bf88e492170e0c1bc8800903f248c40f837f1215248e1c18379104906fe12a8923037e06f406e8916891f1004207848e8bfb033406585fc836b10c46b141af836a06ba330c537031e198268ac3b50766238a682c255015206466738191046d33de06586aa9487290c09c8b1c99e32e945ba8155184133ae1e6872e9317022406044df89be262a2decdaf0b7a372a4d6c3cb135933a6217848a99c7030c3e44cc79b9633ac4084cc39056030c4304cbd99d6151247cc18d13fd0cee47c833a98c710a46784bdf879a02ea36dc2070202017436d4b4f821a0592495c24f191523e604188f8890b083449541db890a13940ed4b4987960d3a584c68d063e152a54fc68d1b9529960158cf2947b143404849b984a209dc4dc4a2784a22752511c23b0359285611f8544940f09b413a88d293ff047c120821a93f7081c38249f9800e01f24f8c07d1ba106866698541027733ec10d81a1027527b6344808a8a231444482847f10fd144623d851091b3096c46c40f181e205124f4c25b046d27962b88ce893c709340c18c8a832f065c0f044eb86a20d4c27581e6833314e40cc823693bf102420784a493b7135c1dd806f19792506103824d030625024ecc243102126e62bb89b893ab0f2c5a741d3893212744524087810e074a324c29b0c91274610381e0939b03e40b1492f84fe24ba4e4c2771373080c14649ad89ce070a0b0c1010db6059c11781608c9300843248730933f267c36d49a581f201040b1499f845e1c1233bc26b093619da0e9c26f03a5266e0be8292931f065411b432789be0c9a4c5c4eb082521061348d308abb128442041618aba0582270cba9162a04e451e4103831e13b4270810289fb14ec27e416182c20782443c539110d261e27485690a8d260619683ac925313544944975837a08dc072811d027525a622c84a68a030cac28084e10325258e0c781de92bf19ec6678774927f06c411b493d8306332a49ccbdf17b612c45ee4935866e301203bc3cd00ed24b60c780f508ba14e449649319a8e136a497c5130acd24b60c7845d04fa14ec081492b89da03cc0e0492981ca06f2492c10103c1248e0718190923f14ec093823681eb094c07a84ed0379247623e811f0275246e0c580e50375245e039800e922b094c11781b10289244e1fc8d92920308bc1108233025123e6044882291bf08bc11081bc86771fd404288ce8327064c19d471f8e361c7c209451188fa21da27fc19309c213fa15cc505057106460c8800e8a1f1444287412999ce04a411b4887832608da0d7c1af046d01de03b80bc836f06dc0a44873847e2042420c4a30825143e28784128e5b0954396481188f62402081c4130a16040c0f0450b8a06142c20940b984aa02e2405c27310151ade21286b689e30c34278480d84a6341233fc0170cfd14ce00c8d8288d714cc235477584de2d22398c02114c9150e1dd8542851f0944147472f84b22c22396c3cd18c51c461e38d6489a3338c69b41b3836613422a3c3cf0a8d1c3e1898d708e0b04046b046e787a609fc16441cd839a179236fc229043a06140a3436986f20da236dc27d153d0e4617083b90721134603084d08127017c04946d988ae129235bc1a901d919be01f864f8682055c36c80550b2e343c32789e513c60b5c4e4464f8c9e274416889cc8c9f0b3416589f88c7b112c01084ad10e518c600b842701d517f606387aa8b57080404a42ff85aa0d02083c2d3068102b61668340807f02b4083803f00b227fa056c03f00aa27fa01fc5ab05fe24a41198223015202b40298147007d16ae17f8929009602b405580dd001e0a8c2d5893c85ff0bfc49e802b009e041a17fc2ff05fa288c66f89ec8b570bf44f643ab878609242a24307860e1b8c34b80d50ded0c1e18383a981861aaa183c0cf0f590abe0e7888684570abc11582cf05b62792157c9c913aa0b544e8422b875227a20abc0ab015a055c1ff8401001d055e08382330156088c0568307001e103438780ad01560c1c007840d020e122c05680ab060e003c15186d9020e0abc2cb86df0466088c0a281050456055c4e485ab13b6) (ReplayFast.packedGroup 6 0x2d444c2863108e2169a006c055069610341ff848709162c94006810f16b50036057800d0542044408980ef00f20fac16783ec87d7307452e8ac30162028434d434b881a0ffc2458059090e096c072814508ee0164337840d07fe121c2458535015e0a94153810f07d60c6c1e383ad07a20af436080c90ec1043e23b80590cde10341ff84870a6a255c18d40af881a0ffc151800d054230dc0878b87021204140868bc5167231dc00b82d918d60d2c2d3859100a2015453f8a55097e008c0998c8118f200cc05780b1090e2af42a4896900f50d2e151867500aa29520b0c1610a65043e15182a1186e043c59c8017069631ac16c8c77022e04645e28c09050a3204000852318fe31f40e481a50b42346c0fa434b85460a8461b810f1672109c49b8c77022e04645e28c0900a2015453f8a55050a054c099834b055b0ab40ba437583920dd249bc2a3126e01645e249378546043c59c805100aa29fc52a863f02c317cc33a410f85460a8461b840d080e00340888113021e31dc5e282d918d6014425c8c7b190224dc25284a9011e09fc0b049cb85a601645ed82cf176926265e982cb1769184615182a10c2126165a88135194d260e0998a5e85a70b4c62182cf19250b4e16982cb189d25a615082a7169125661e3848692af0a9415383df07c20eb2404c5f30b411c6615182a1186a0b6c63689350a4600046388c73034a0ce6265833884a7063c1298d868bf70f0c58d83aa8ba306040fe45cf8b720bba1c8c59907210d8e5f1836315bd16ce1fc87188acb07240aa80fa8673109400b8d4706710fb60878bb502222fec0828b7f06820b4c621805114f20a140a9863f0b6616d425c84bf0ba6178c6298c5918a205d42198809025a315c07b81c9033a07d20fbc24708fa0ed42a2401d814a07da001c133002217442e785650b4a12b41a583ed01fa03ec001801d038a00cc57980b11a122ae2158c5910bf60ac24a4c4c1194d24de57b80bf14fd108e1e3842281d704d4075489787c615f236cc9a1136a0d744d3465d896227ca257c151095d0dde32e83768d1714ec11a822d0a6e1294255845902c519fe4e784c313ad057e29d853702be25a2324c3dd05c219c206dc0db0c91199e16b8a088c1f12fc500452b897e27ba257c53b0a6e12ba21bc499112d0d3629d85370db10bee082810f02220d0417d8437069a0e2c118822d03be14e41d08537074e0dc428a84550a56199c4d0452b85aa25621a6c43705f60d04088810f020a044c3078937110a19fc4f3868b137a260c4ab89f506c235f44a4834d0a55183e21b83a1074e0dcc68844d38bfa183c21cc0c90186212221bc4390682134c69482a305f6044408781130a7614e406e852b086e104c22b898505b625624c2c985133925664d384b9141924ee25c8a0289a70d0426982fa8a1314241b744398872079a33fc2d50cfe269a269c88509a62772442c885059e0b544e9488593ce0b6c4e544d387f2134c4f382db03ce272a269c2cf05aa079c4e942fb868204440878105022627044c4888513d6134c0e48a1f1276115417d44d389a6270249dc9dd13ae0b3450444d3931227ac26985b50bc626ac14281f9014e2822442c10f022626ac0828989022224ec442815519be286a442c989138225640e38231045a077c11a8cdf02ca26ac4e08225045a221249dca83022604144c48111138234a450f81c9046208b40f0810f135608d4112893b02ca2216145828511092a0e0878113135604144c48155143624ee694893a91170a144454a7d89aa11dc29f493b82220a8c089853b0a72037422b8da5082512be22b84ae85f7286c18082fb127601444fe4a3b88aa12ba4eec53b0a72037415084390825261625c89dc926f110422189828cff12fc2ef4667897227ca2f0c59713b9177e2cb8a0a8a4326144d3863f126d113e22585330be618c2211c2511aa10fd609a8a3a86af093c05a4339866e108c26d41b1836228e20fdc257078e2e72000c5f70a32147432d80010226045c0868b83173e2e645898b6f1716005c0d285a11a5216a456c85e3013e07ea000c51d0a3214842fb865b00020d5c19c8117000231345e0805114fa054c0538c6902262cd40d283f51a2631021fac73115aa16d219cc51d0a3217dc32d852100020d5c16683391a5224d46488113022e108c19b867f149a005c0d285a10b4616a4256866909b60fd4299805115050ce622781130671113e28e85190bee196c290800106ae0b346898c908673147428c85f70cb614840008357059a0cdc227867f15f2069419c444f889e343a1abcc5919723274089811716b62f9400b85a10b4612b41ab8d291902112c29983f180a22a3a1abc5a10b4612b458183571a263202000c309126a044c08b810d0c0e34a41ac85e10002316465c8b5b17ca2c0c00b801d0b42168c256844519be32da000c2d718d22cd45868af50bbe071c00e809f07e200041ba45e197060b5c5cc43ef821a2e6219cc09f038e07dc2ef8339095a0fba19cc5e10bbe199c256833895ab178c0fdc28503f50b9629982e50b2216ca49ac93518ea310416b8c80949b2f945e882cd178124d649a8c590596327249ac2bb05a2360a33fcb4116b517de32d851d0a4217dc08b8bae8bff112c6a445f78a3a148433f8c1b164614646198c051846113c49a8c2f02262cac00b83770bee)) (q (ReplayFast.packedGroup 6 0x2f2082c3cb06a103f61868de481d7011454b40af82f233d2019c363178900361e8837080070d04150800d006602bc07582cd05aa03f4087805900a201540ab812d13ae2edc53d8a53020a04440858b33170204cc0a9800302e904b6057810f00b203f408c8636821f0c6c05740fd8066003407e80eb006604e401982a3021e02bc00682a1025a0f841e3876f0eae11ec6b9412d854e0a8c01980eb02c20dbc00682d5059a0a840968001045504b615282a1054e0eb400089d6821f003407582d5059a00cc15182a505420a9c087812d02c207d43b0836f000208ac4eb83ac83eb0af4075416187a204e615e8760825b10341ff8958821f00cc00680fd8ed20e1c35740eb855a0ffc07580af01fa046420684870aee358207ec0fd01d6045c15181f5022604b40878bc9148204e40b0410f855a07d409680eb0226043c0578119001a0a8c6b08577014e1a7c367847d167a04cc52c42ad8066043c00680a70d5d04e65e48b19027229020fac0eb015e045c0fa8055029107d608980ea821f03ac08982a301d6046400682a1021e2c820b0c2ed0e2d04b602a80ae821f02bc0758119022e0a8c5d1810f01fa00cc086863116e6169c2e9805102ea054c539410f881a0ffc151812d026a122c60640fd815e03ac08c82a305422fdc08b8bb100660034028805514ee293c0538113021a2cb45bd86af0266054c34f836d0d4503ae0578033001a03ac07e410592ae0a4a07ec2a305420154527805100b22ec461c840d080e03f459686750266169c2e98175097205442548c3c81fb0a841518a77176210342038111020a03f45bd80a702a61abc35188510ae212940b340eb815e00cc00683ff05460b6c02c805100aa2f1c5408a5701d62e240a9810f1676044460580a70d5e1a8c1b6855701ed043e09982ad14cd03ae1518a57178e042c0828c0b1676029c09986af0d3e09341458229028902be00682a301d602bc16682db05ae31b2075c00d01d60b3416b81130c22046415082a30e323622075c2a301d60a8408c8bf7186a00cc00683db014e1b246ae86ae81d703ac150800d05a20a8c2948d890066148c089810d0a3a31243088b7d1896069401081f48067043c006816105a200cc16580af05420a8c2948d89022e0a145d942cb801a058416a8033021e0a8402c805505960b4c2918285014e14745de8a3f177e044c0868b1716c600441ba42d3850a2eda165c05900aa055c006816105aa00cc08782a1059604644eb895701921f02165c05500a2016415182a101fa291c5388ba1022604342918b2116e2300c22585330be617a20b0c2a100660a8c1658c3905a60d2c5fb81150222042c5d88b2d16f6110c028805514ee0584527434b80660b4c15182a100b20a145d842cb80660a8c150811702320b2c5d842d3854200cc151810f001a02bc08b8bb10a520b2e1428bf6806700cc00682d705b60b34151811700b231b2019c10f001a0b3416d82d7054600cc1658055050a029c5e38a410026148c089810d0a3a2f3458c8b6506ea2f3a165c285178500ce00682d705b60b3408782a3006631b42948c06806700cc00682db059a0a8c5d18119178d00ce02a8051001a0b6c166810f05460b2c08c8a571502004c0118111167604cc53385a70b22031401942cb80aa014416d82cd05460a846058a4914e6148c089810d0a3a30445908b73182617a40b88019089221a2087c00d021e046415082ca821f003415182a1021e0a14526811705970b2c16682d518bd0b2e15182a118820b6c643410f85460a846c640fd854203f416682d517f903f615182a118160b6c5fb40eb85460a8449a40af85460a840578c3905ba30d2057c2d505a23112006c0af05420034169810d01fa2dfc010811901d6044c30882a3021e24d415085230a3a315462b81a503eb353c0e48d2f03e9043e15080af001a0b4c08c80eb022e0a144c440fd854202bc00682d3023203ac0898611021a0a8c1658017171a008449a80010a46326c1f58c9881d72fec1658c16801b03ac087811316b602bc1a580fd01d600341508c5919660a5c1f8434b81d60fbc08740fd81d6043c08b8be481d7043c08c810d0226045c05782a10a4614740758bb5174a2c745b38be117c6005c01083ea81d7043c28e8523023204340898117001a02bc15080eb089600841f680fd0b6216941a58b3117f631542108d808697043c08b810d02321474057800d0226148c075844b0696008407e85b10b4a0a841f6842700a229a2213c1350c6103f62068407088a03f40a884271a9e12a46784427881a101c2548cb487db31445a98081183e32bc00b83eb9012353a1a5c0af001a043c089810d0232148c28e80eb08960a8429985b10b4a0d2c6bb8c50869702bc006810f0226043408c85230a3a03ac22585330b62169415083010696108409a80e9052e35c45fd434b815e00340878113021a046420385230a3a03ac22585330b6a16042068b2716ae2d640e48b55099613dc2aa84a4852f04d422740eb852e0a845bf8b7516222e4c5ca8b9701b2109c00b80eb034a132c22385a30b5215fc334847909b1043e150800d015e043c1678c51097e272a087c051015e2a2c08783011951043e0068ca700a22a2c1508c4f015e103420384a902a2015452e810f1396004c09b82ed1722112c172410f821604240828c1d17b6) (q (ReplayFast.packedGroup 6 0xc48b41f98006137a081c0030205078e001855c8253000c09441df800624020eec0031259057e001850e82a7000c28541518006138a07fc0031a0d00e600180388127000c14a40218006104a007c003001d00761ea850505c5005618f83bb0d6d00061a080150002007400080150042177c25884bf141a057c4d3402185aa117c2cb89ef0cba057c25f89a0803b117c44240158002118400a82fb003a046a00fc2db0681000600f8117003e005400082fb044a08c40108523037900860008015003e196c28e852300420e9c1cc834f012603fc0a981dd02a20a144df41dd850a270a0a9c2851375054619b88b7059a344c14289bc81ff0bec4b289a7136626d419c899c81270e9c1cc834f045a089414588af045a089414588ad0a6e22d41d08231074e344c1b788b106f6284427a88a7021a2742010c19d0a46024c1cc83a70a3a008402f807d0cb60d3a010c5350a4608b4112828b07420e6429b83a706e6181c2be83e3021a0e9c1d08373046208b40f180ff044a0a2c17d802102a225c44a889610cae0a1432588c280430e9c1d08373046208b40f1895500a200820a8c3a707420dcc0d28a0f12b626445178285038e0d8446140ff85f626644b281a51365024e17d809312ce25e40d38944812725340d281a9128d008611a822d02c6271449989bf133225fc1b08153055d007e00a801d003e00844a582fb046208940dd89ab138208b4145828501421f8a010c01f13562704142822d044a0a2c17d8973046a0e64049802100aa249c0a280bb026620bc06187be812726ac4e08285045a089414582fb12e608c40498651037a219409a80fe803f0bec4e0811b003e275c1a08a09059a117c4f5401f85f625cc0d281a3143a19444a5401d80020e841cc85350a6e01640c48896802b007400f8015022a01444d582fb046a089411685350a6e01540a2848d142e042c0b184b50956286a07fc597142d005600a80ff02a20d020e2c38719c620ca0a8c34d097212fc5068a2505b6178207fc01501fe22142cb852b05aa12fc2ef888481ff0054085801f0002149428f81c502a2194c25680ff132618fc028894281ff0bec0a886550ca6169407f896d0cea015449040ff9a7612b40b680ff00a2148207fc2fb06ba17fc4b080550cea246200ac001022a0054085897c802b110c07f81dd08c6194c00a8d3b0a760d344d0863d0bfe115436c401583ba03e411a822d0a6e26c40b2801483bb269c16a82db134226741a68597136212c44d740ff8a4a071200fc3410002007400f81dd01fe26aa0eec001003e03fc4d182dd134d071617d841d083225e20a8c96b08c610fc4c9414785b20d0207fc3a1073214d429b8289112d03ee68481ff1ad9007e00e801f01f603fc4fe84c1142d03fe07d84c30c1d03ee0b680930a7614d42188488812708942cb8146803f007400f802193ae27f43338340803f007c0b684c31276008417d8235044a14d446b402180961a2a00fc01d0cfe0074000801f097e13044fe401f9402285c16c85250006285c17d853b0a7210ec514801f087a110c20980df1319007e17d8977002e0ddc505401d8a52000200ac49d086d000600a8a210232000200ac01d13ee0e8429b83a714260b540108a2d002a28cc1b7835d093223f200ac01d13ee284c00082d508820bec4bd841d0a36118c51886550ca6169469d8015003e253c4ae805f03ba024a010c01d13ee284c00080210127042c4ca402185aa0bec4bd841d0042024c51987131af235fa049c02105f625ec16a8441083a25ac07f8653038a34ec0a8401d8002343c2288457144228b408a84b9136d0006000899508be284c4fb83410006037c29d853905aa0b3451089e108a610b420940019426271c15a801d12ba00044fb80930be90006001895d138e071c116823101f2077c29d853901f6116c0fc800108ce1d1c20941f981f20bec08d40fb81f20bec1d083a706e6181c08d401d81f2271c15a89b7044a08b4146823101f616d42c0801d1a5228cc0f08449039214b4001853b0a72181c228835909f6132c518842b08260a143a2401d938e0ad44db8a1301f616dc2ec85b50bc603e4112822d051a08d44fb801d03f228b40b281551116024e16a82cd1442196c4f0401d81f2284c4e382fb12f60e841168231074e28cc0f0836f0392024c4a781a3003907e6010844b136e05440e28285014e07e20a8c4550a7214dc28a835905860b540008a2081f714ec29b80fb13ee008439884451a9e05445168a3b146503ee6948a33089207242b280fb095e28b215ac059138e0fbc08b8a210a5a0ad40848994856b0bec4bd841d0886118c32a86530b4a12b469982b5129e257402f8d2903ba27da1f7ca05022e288416e8a1287db08bc11081ba87970f2c46a80c510650f6e001863885d7242c1ed42e9800610cc33642e785d20bac52d82e714a10bae17582ed18850ba664a8a5f05d231421edc8e711d60df440143cb818e03344174387818e032c3d243759b461a4a1b1cd9d1ba10d2e311860c866708740bb42d387a60b8a165c03d02890ab60be81b6854f09cc4274147846a051a152c3bb063e01bc35b42a3848e0a8665e8dc8845715b4681414785f6051a0fac3330a9506de127828a82eb0af418141618c2a0f720abc4e90aee151a09cc1b70cf104b6592848a821f0c3c6cd40bd84ba) (ReplayFast.packedGroup 6 0x4ea081c27d02050ea6123891c83bb08040ee42358e5a0aca0d7c2fb035d077e11a81de873b15a44ea439b84f615c40b5435186520d4215ac56b056906ee12d81bb01c2038c096853513d10c661268318846f0a0411b42cb84b20b2a18cc40f08021082096c2a7025a0b661128306825b04b410e840f08020f3c592848b0262053a161c1a7058504b6112812d054e0c1a161c3a90dc50a9e2bb8850850707ac0c68a2284df08040de42398da2375c359422583f60fc20e6c045093a0c3c54441c98e521d94022849d06262a220e3c40f08022c9424341bb8c9e09ba0d4c1ff0739037e06f80e102da06b44ef8164834f0314064869681d30a0c2be40d389220f145a2400380060344074828301a504c629185250e45034e209869701a61b12074c003041a1c8c0d4840f080206ec12b8489047208740ce80df0016037411285230a3a070468e807b04ce0cbc0e38bab17520a1c58a8b61132e2eb421285ef0996136c335858301d2069c09881cc838f103c200848901a2037c0e38bdd01022dac05381c90d4d089620784010376095c244821d01a2037c0058baf17e2071c4b18a3d1a39071e0e381a703de0e9a0d4c40f03760874068840901be03840d68165094a134c142856f07a617dc164400381a2002c0048225041a1c8c00185230a3213a415381ad083a023c2478285185e308c57781a9013a1a72153c48f17ca2ebc5f880a703521a72112c0d1050603243d641d7831a276a0e7c0c90d8902f61e780bc838f1c2c34e81ef0e1106b60d6870302e61ca20d6c16f02e21c2a068c0e301ba034410e81ad041606f430582d8837f06fc0e382c315b5071e0e781c716c106fe5d681c715c906b60df81ad03ae034413c827704f609841f882a7044a05bc383871b0486372c1da8c2c844b034413c84370e6506fe0d681d701a209e413b827b04c2103c20483f1041e129c3918461054e089438187330e560ed40df42a78f3a1d0c1cd8724844b1c8c24d8bf50a462fca0dfc31908fa33520d6c0d104f606fc3d080d104f609e439c8725023e1d0c12081d702de09ec13b874f0da207b4041800b011e063413089530bca17540d680c300d2374437f41bf81a209e4112873704f21a8406581bf0e65089654f853101a209dc13083f10856089447c82a688570fc4218873c854f10ac38d42258e96032c35341d781a209e413b827b03ae089439087a10e821d3439b8241054d089611280d104f610b406586d0885b0894068842d04f210de06586a0885b372c112842d0863032c352442d8d1a334c29780d104ee10b438482150e9110b634680d104c206344ff842b81961a72153c18d054d0e6e123852f0e9e1ce40c681f7023e350a112c1d707e2034413c827704f61c6c3ce874b0e661cf43cc818d04860a9a0ebc3f109aa034413c827704f609842bb898b0a8e089438d879d0e961ccc39e86f70f161dfc298818d023e09040eb8b3e844b13542bb8547018e032c34b40d1841e0344112828a85b3082439141a383521c8423d871481a3038407180d104a208dc1cd82d90cdd0346107828b049e068c149857b01a1068e0d1828a835311f423f87828347068c127829308fa1bec2bd80c70f31069e23e874c81a31b5438d80d10d39068e3378ce70496093c10781a282672ca45d481331495068e149840f0802002c06e81a30e461224291807918562ca455881a90dc2030c35241a38e460a4c20784010912148c00580790856037405086a50346069c5ae442b81ba2b1421580a70d4910ae5588acd034a2a82209c41301aa034437144138dee033c3b243f1965e0a0e20980c907e20f2420981bf081e100439d876b1a4a1c2c244847d1b4e1dc44ef8499198a32b4053828318510fc620980c307e1104e355842b0ade1b4420981bf0d96349434e8ddd061e1aca215c1bf0d96104c692869d0ff60f4c36883e906123772209c0c50d2d0a0e2b7877103d2147c1038745010e06343ae89db0eb2104c1414427881e100412c8421890e09ba20ec0df01c618ea20cc3c51b4d104e2048d0e825b36ac2078401025906fe0df846f001627c20dfc1bf001601e4209841d0832030c35c44198aea0f1c20c8421070a0df45a18776884310642ba83c716861af41bd86b0883301c41e380c31b4e1064368441d801601e420981bf0aea0f1c34b86f100de10745a186f30122021454d441d870a1ba220cc9df09322b1a209c575081e10044ea89ad04b6122a206c2bd0681101e3498d30837f002c35281bf13e2030c37041bf8aea0f1c00584e708de01e40df43ff8aea23ea1f8c0c90dc506ee00580e301ba06f40dd84ef00f50fbe054853504ba339a1d3c47d0d950e8e28c81e087430c3c47b439d820234720e1c3c509ce15d40e1859707390e1e29783bb0a950dde15d831d06dd0dce2b7814285d309e40be8cca855b083c1564177824605dc0bd816319ca0ba40a2434d87a615cc13d82c8867311dc69642e385560bba0edc3cf1b56151c0ed8ce885b311dc6a642b587a60f1c16482b5058d050e1e48dc6827f04fc0a1823683970f4c25541c78396071c5b642c395ca072456b41db84b623640ed8cfd0906008215ac45519fa11b404942af8a0e1b9a14ac46d08ae0082141c3d105050a361e883250a110a2612883a2837f18bc59b4003800606fa0c8c003032108c60018d04845b))))) (q (q (q (ReplayFast.packedGroup 6 0xf2454a8659005601a43c38299053e0a741a542b5839205dc16f81da8393064411682b503ba06b41bd877902861baa0c8c191035b07240ed822d0f2e34643ca82f9092605dc0ee829f05360a741c38617060506461168307035a064404286d2832307741de81db05320a7c14d8367052a189c29786210f46064419e41ad83ba0ef40ed832f053e0a6c68c834d09e60d941a186270a5e06b4366430783ba0dec1a042df85f20d1c1a642b58af6076a0bbc1db0af605da0edc2b5062207243af81db0ee614c40ee875106f60a6414f829b053a0c1c2a5860505bd0c1e0ee82b5060d0c4615a83110ea10d1e24984f3068d0fbe14f829d0a62153a183c3b90ea907760ee82b5045a1dcc20c875a83bb08b418381dd07de1c04369877903921e5c1c0898b0f4614bc1e1808505290fbe1e98b46868f0a7c14d829d06061f941b24343853e0a6c1a341dd845a1e4468c878f0a5e357418481dd0ef50c1e11683070af6050c1f486d30ef20c241c081a30c5616bc1a14307845a07246e68796845b08b415a83070ea108b62bd83e9061208b21edc3bf052908b614d829d04590eb62c486911b210e9e298829486970ee4178834b067d0c1e14d829d062208b20edc2b50e221db4297875105320a7c14e8da7075e1d5418a81da83930f440e483c907ca15ec1e881c907920f8c18483e5056a1d54692870d08fe0c1c2ba876c860f0a6414e83bf163608520e4c3d103920ad414c829f053a0e9c18387510eaa1dcc18a87110eda14bc0ed430787a20e9c1cd87870e020c1c1d687a2860f0c1c3bc43a787a20e9a1d6c3c70af20f921d3c1bb03930ebc0e483e486330c441a041c9856a07242bc86e507821d520e4c1c90dfa0f043c24295853e0a6c14a42b5856a0c641e48da706821e1c1888238871b00041d6423985360a7411c434782a619f21a1c29905360b7a0f9c1f3067d073614f829d03990ad61338225061e0ad41a187a306e60c621a1c31906820c3c14c829b0aea11bc6ac84dd1b56193426a842f08ee310407f834305a60074666434387921e441a18b430f2d0d0e14c829f053a0ee41bd82ef06960cf215ac299053a0ad2112c29b053a0c3c1128d30860f11ec183431986320d0c06286fd04621c443804343818a1bb2074c28101d10c660e4823f05320a7406286eb0dda204423d831516350c1e14c829d062a17ea16cc171058708fc187849d0aa10ad611f83bf08f6351214ac1530c4e0d9a081c17b020508e6112884084630a6c14e830f045b3644112c4990c3507e614f829d06fa0e1c31381a283c70f241f141dd85320a7c14e83bf03b7153c0e7c6091a9507361df847b071d06ee298829f053a06ea0e4c3c3077e1bb20e3c47b075506ee13a854d080d06b6064862105320a7c0a9852f0f1e1db419f80c300d22d2c37e41a796be157a0d1c29f053602141b3419189aa108a0bbc30907d1057e1a1838d068d054e14e829f0a95053e1e3814e82a3345c4b14079847a289a01dc00f00f201f401d8bde829b0a040bd8cec82632c942d98daa825b15bc16940ed926203b2001c00303f1040e00181768073000c01c40ff80060a52075c00303b503a600182b481c7000c1ed40e1800608b206fc0030205037600181e281a3000c0ee40998006057a049c00302a5015e0018150809b000c07f40498006024a010c0030041003e001800e801702640528ada800704b407580030092038409680dd0596103c20484010912079c0d18d0f00132ee45e48341059a2f72001c12d0006034402b804901c20374165853701a2002402681ac800704b4068804901c60374075800301d2095410681310379000e200840f009204b420e80eb0912034400580030e161dac23e8bf1035a037c13e86ab011e1d140418b0a81d7012407540d180921074068412d809204b40dd80d105b104b6161804906320342075c12d07dd015e21b8cf7039d01260c48048809b0a0411840498322015c02681c7081e1024004814d09521ca4024856f01d506461128056829b01340bd870b038e0a0402b853702da0384004876b029a124c11886e30c020c3c3a9414d838e375402bc17f009a0c1c0a6870b0eca0c4c0b6840f0812002425487290092011424e81c90b0a015c679876a81d71274075404d8192071c11c8537081e1024070800b0012069c05483c907e21cb412a81910c060a0402b804d0d6612a40e686a0847333dc36241c782da10ec20882690826053421f869d0472071c387847f0d6508e60a6869d02da08941d38238887f1044209800b01aa071c1f883c90e5a014c3014413834e104621d816d0d5612646c8868d0d22334c331843f0eca0c4c2638411082510fe112876b088210fc3714441849220443a9443f829a1c2c10a875288230534385847f0ea5071e0a6843b02da103c204840108221c7c6ec877e829b071c0a6443b8ee20324368414d81c2037401e814c886f33dc3b24431848e08542408cee885b0ed445c8542846308c41f8414d84b205320fcc1f9079a03fc66c442b8816122a213c25d124500e605580390295108603480b282ef09f4091853504b605dc01c80ab131d05de12d853504fa048c0a58d2102ed0b261ea85050ad20a0416441038402040a20ec1bb084d04fe17d813e855b09e4156408783da021a1d4c16f0751077e11481de855f15bc157413b8482) (ReplayFast.packedGroup 6 0x90c66341d783da075a0c8c583032106ce0d98a39084e0ff421541db84b627520e7c59305e507360ca800e839309744c3839d00f906ee24e8d66836f12741d041ad87fa145a0d3cd6b0bd9068e00280bc8327124c6ea40bd817a158a0c8c0bd07ed001605e800482ef01ac03688bc8277334c297813b1a7d05ae13d85711b7905a613d822a82c3135c268415f84f20a220aec49f061a33220a9c277040606da06bc17901ad03fe0a98020817b02f406380fe82a70cac0c940ff817a05dc06186c681ab1274138815c817b05dc07f80d502a61e340af817701fe1b1c05e879f073603243b340bd81fe05dc0a9878d017a1e6c1dd81ba817b05dc07f81530f1a035405e815f8f260df436340bd81fe05dc3c080bd0ad208c43cf40bd82a6064407f81770f021e3437c80bd19fe0fbc3cf816b003a0a042498735008a0e8205ecdab08ee151c26a8299053e0a74304861f05ee0d1401580690179054e07f817702a61e6c0b0802b0a5e05dc07f86f905320a7c14e803d0f02076c0af416182ee03fc37c83cd02c233e43b3416181fe05dc147415382ee03fc37c825d13160e743b381f30f3d03fe07f83d901a903fe07f831302d2085c30b81530e02058436e81a3019a1b920d1c0ff04f60a7c14e8271008a152c29782190dfa17342b6825119a1058607f8169042e185c0a98701053e0a7406686e50a9614bc0b086fc82a714c40a9416981fe124c24c849d0e021b7406686e503461bf4297831301fe0a7c14e854b0a9a185c34281f903ee01040b486d6834703fc06686e502c315b466e40ff82c214c40d380ff03461e3c1d881530c2e1e1418684990471068e0b081a701aa0a9c0d6875b07061ab20b0c1a701aa05843c883830da5058606a80ff034e07240e681610ad200746d58457039d058606681a302c1073e2b4801d08da03aa0e6c5691b560a6414d81b5188107263d1878f06f2033414841a781fe03540d381c90f461b341bf80c90521072612e839d13160ad43b941a781fe07244c58231035a1d520d1c1a307060dfc3c8839b0f11068e36986bb07360de435f41618ebe0de43ad40ff819603fc35a83b50a5e0a6414e81cf053e0a742a740ff861a1ad206ac0ff0346035406583b50a620a7c14e854f0c82069a06ac0ff0346077406a81cd0a62374403480cb02c2262c35d41cd8346072606586cc81ab068c0e480ff03460734298829f053a089406a83b30ce20f72112c30d01ab035435a41cd834607743aa83b304ba0a6414e8317052a0f743ad86430b260ce417741a381fe07740bb86c702ee07343cd80c90ece089438e853102ee0a6414f829d0f02076c240854f0c120bdc0158cf906ae0f3403481a2844b05dc06487670a6233ac01e8db9034507360bb81cd0ece07ce13482250f0107366e880690a62262c0d1c17705320a7c14e878d032207ca0afc54f0e3a18240d140ff83ba057c0bb80ff045a073414882df0f260e6c3b342df85be032c35f42df87360ed4297829f053a153c32083dd062e1d52148c79507361db20e6c1cd02ee03343cd41cd82ee03340e68780851f0324363423985360a74181422d82be077407f87a30f0e05dc3cf83b50a5e0a6414f829d045a1dcc2a9855f0b72188c11c8cf906ae0f34034833f0f2108e60bb879f076a0a6414e802b007a0bdc240872681ff03fc2b482f1045b05dc16f40ff845a1e1c0bb8239051e151c6d5825d13aa06d407f423984ba2754116819104ba27543bd854709aa05dc14c829f067a187c67f877d003a0e6c24982170ecd08b612e817705320a7c14e829105e236ac2a389d508ee13540da8191047203fc3c9822d0f110bc62bb85690ee50a460bb82910ad20b7e3cf82b581aa1b4a14ac3b305320a7414a8a6505e10a5614c829f0c1a188c1b1429184ba05dc6d5854713aa11dc26a81b5047203fc147c0cd0f2508e60c8817705320a7c14e879f0f2208b619e83170b9e189207fc4dd085e0a6414d801d01fe30da0eec1dd04ea08b40ee421785360a7410b422d82ee1be414d829d093215643488589042f0c4c18141dd82be1bd438081dd07361b920fcc29b053a0c120eec177019a1be20edc177076a0efc3c0419182ee076c0c8878c83b70ec41d9877a839303343b6416185320a7c14e83b103e5057e0bb815f0d8e1a640b083b30d6905860bb86c705360a7c0b084f306ca161c32281a783920f720b0c1610d9a069c369856903b5069e0bb86c70a62069c2bb81ad0d59069e12e8299053e0a742a389d509aa069c35d41db82ee1b1c0ed827b019a1ab20edcdab08ee0a6414d829d0ac2124c0e483030c2e164c17786b4839305dc18986c682c30584354852f053e0a6c0e4808906cd05860b086d302ee1b1c06686ad049e27920e4c29f053a18a20b0c1770d8e0a6c14e84990626058418141ad862608e20afc0cb02bd068e24082f682bf057c0bb86f90f1a06b43cf80c9010a068c3b38627079a19640348cf90056093c13d81770e5a1cfc675871d0f0207243cd856d051e151c67e829103d2135423b816d042d072629783da835b14c40bb808503460a542c3868f0f020efc3cd8177131621043b3415f8192068c0fc86270c4206b40bb829901961e7c37c87670f3637442b680690a8e13540af41ad810a05dc1d380cb03230ee43c04177835a07240c8822d02ee076c0ee82b50e02)) (q (ReplayFast.packedGroup 6 0x5360a687110f990536062814d0e221ee20a6c47f02e614d4054825d19e6374401580690e221f842ba81fb08de356409887ef13e2135427284dd00c2084c094827d0431052e0c5814b0f86206408f8711029a206a0a5c0b90295062e0b8816f0f7d02e6139849b05c20c3c05c4175823e053624f81f48297052c01287cc82971c4440287cb018a1edc09fc3c91a6a0c2419540e581de082449e86df14fa345a058c2e1061605d2057c09515cd00be59f831f07210016002802f049a205c0c3814d04f2048c1b682ad03d21ed41e081b1105211ec12481c70cde1a0434185950b72043c01580b1015e052c0a287ed01ca062c09f41b184f20c4a0a6c005005e205c3ee849d061e0b840c3824d1aa6098413d882b01730114658402f805e205c3e4847f000a02e43da83c1048a00c408785b90d0636c44088828817302e441588170f9211fc002830f0932053441483bf048e0c3466b414d800a00bc2bb82f0817300bc0028181102e1f2423f816910520efc05c87b5017b00c408785b90d060eaa05cc02f000a15c41784043806236bc2e185db021d00be40b87dd0f920096187832a800b134c012800502f6200c40b8259007a2c9439780b519ca0b0419b83930cf6102c2368ccf04ce00bc698882a805f05ec0688231029a349c0ec81b0804b200c3ee8171000a205c01282c31051009659284d2800b200c40b87c908fe05cc05c802510061f2411e8173102e11fc36184d305c20c3c0e4882905820efc1c785510cf61a0c2498495092e33fc2dc86630572043c1778823005e00b468083230642068c05e8305008600120e4c569068502e66eb882a804b1f7440187c9047a205c23f84d3004a02e441540258f921f74401881708fe009416086830cc60892012c5370fba08f44c3825d19e637442b48dab0a8e1fb401581c900d2009426a8daf051e16fc13f859505061fd205cccc70b7a2994414407384aa02e4039834781c602ea1a2c17b19c90d0e14080a904ba374409880eb0392018427e40998132159a19fc2ab0fb103a62ba83c704ba11bc07487ff19e62d0c40383b900562004170830f0a6219ca19ec7ab0ffe01c43f1433988ae117c0b3430d82de0ab43ee423181520964118412d8a0a04b2160c82910e6200a15fc85708fa20c20d1c2bf0582068a178c24f169905de0bb883b00de2162164c24d1915083e12681870ae227220aec28f00f9054e0c481528273093c186401d82ba007406580cd0ff9007609c82ad003904e609c815d803a0574164801d02ba0f5406680cb0766083c2fe82f1100a14bc17082b90a0a124c25083370f7e07dc33d8cff0a9e0ddc181420f8736057606680cb02ba083c2fe8807164a33cc3df847f03f300ac0fc420f803a09e40ae81810511057606680cb041e17f4403880506722014675815d0ffd0ce644a87be841f007406582ad041d0c466cb8214841f031c1eb83110f6e083c44a81c4841f083c1b6433784b200f40bd8ce5090e0964091803d01e1034609182ca807709f40548259024600f40bd80d1059602d417d828f00750946023800e8317062c0d541cd808e0732013c24f1ade01d4071401d803a0e6c01341398196031c3d74027804e094409c80cb0fad094601380cb103504e60658027018e1ebc09c8b250f86047c24d816f03eb01142e441398196009c06387af003a08e440c8dcb0d1a334c0fb87c3030e00f467583571026150c3f3813908ee14fc26a820b04a1009e01381f501961f820fac0270196031c3d381f519e62c9401587bb08fe07e66c88bef09e107d601380cb0fbe07d444a87ba83eb032c01387df018e1e9c67587d902bb11ec18b853107660b846c8868d0b26334c0fa40278196057418b81f9004e2c943e6832b82de36fa013c0cb02ba0c5c416832b004e1f32195c0cb02ba20b40fc8ceb104211ec18b83b3008a0a4430b85890b26334c3238d691a7a0cdc1ee4027893a009a0fcc01d054e032c1eb831104e6031c3db831708f6372c24d8dc3198e202c346816d0486071466987a901de34f410481f919950c4e0c382888623031c3dc430d830e348a183c02b1add0be623d847f0f950a960c48cca85230e8424c849d0fc108de11e823f10f1089618782368373130414841af837208920d4c37d054905ae125816a82f309f40d4414b86da048c13c8179029609340d742f78052003a132c26504d2227200ec31300390bc618687fc83eb35a40fa8d3c846f127411b406d80da22ba11bc47f05e10076066801c804f091c0b78550803b00742fe80cb1a2a1f4c40280450ffa0b8423d849d0742185c2c4859319a6191c17782151a7a0f743df833719d61ffa00ec01d01960bca00ec5350ad20f5400e85fd079e33cc6e88027046e0722179c7fd0fa6057440342f182de131a16fc50109da008215ac51f073d0a7e236844d094d06be0d78144820b0c94082429d87aa24ba14dc0ef07da338214cc125005104ae1fc812a852b2f641488c9f0972328a148c4b5097e3282147c0ab0b5909de569814884a303bc46f8ce084730ed41d98818812f2a945d2809715bd05066848140846f02ac4c042318a6e048c11b422d88be2e32115c47b142905061ca8140844b0bec49f421984321fe40f587ee843307bc0f888aa842f001c1968b0e83f3135468b415d84e201140ae41f3828a05242148ad083bb) (q (ReplayFast.packedGroup 6 0x39e65684bf195101c607a80db02120a9c063816b019601c43dc8dcb0d1a334c0b287b703ee03943d24071821209c40b580cb06b2055c396823900e20de440f81151026372c6e0868d01ce1f12038c10902ae032c0b5817900e208e46cf40718c82333c6e5864119fe05ac03841798472206c1ba8dca81c3038405a410981960d641eb85fd0e5a042411c80cd0ffa0bac3ff831f019a201429783170c9104262fe8987164a033408441699036045407e87cc82cb0ed41db87b682131ff408488068277032c06387b281eb007409d80db0196031c0b2818704961ecc592803d016a245410580f501de09da0b2c0cb0f8e009440a415f823e05bc0d381f68297032c40a413b803a0334090404388fa091c02141218196200205dc77509ea022405d40e799a6039206dc0db01961f3a06dc121019600743eb87db07660c5c063816b0f4e1f840ab872d0fbe036c6f283dd0f76190409c8ccf01cd048606580cd0fa504263df82730316042208ac37f06f22082084c49b08fe197a073c7750fa1036e06d837f0706227a06dc7d906f21f6a05fc35b0a9d02ee3168368808f040413e82070a0e1b6c6d689d1008e019400740038572128c0014087811213d40ea407d84e234aa02dc1df02c900c6018804d848614bc0d040318b8e01140dd4029831200a40b68037006222ec45988c100b6375a018c17f005200dc2be800502da061402b8511145601340f8886f11c2223c47988f100fa090410a811f04e600c2026c0370a22013443b890511c208dc44d826502f2047c09d85f0809b00dc0028511009a090c1df85450cf61a1c667858b02f2223c6e588f280fb21bc03e88e0805306240298117030a00a202dc47b117d013606488f08053016408a80370a2200140268341009e0424043805b04fe141c02e81e1043e06540078029072e02ec21c405b80b6064c4594087984a306416e8c1e80fb223c478811f0861015e0c2848c809b06142468037806e015c0c3815f006e015c5928187000a26e40b48cc3009a030c41f88550936020c02283a10b3a08ca02dc1ef03e222a202bc4d3164a00da026c0c3106d00de153814b100621bc21c8cf30056238423f819f11e600dc026872d11ce0ee41f3810e809b200c462808311e609d4470847f19e600ac1e788b3010e23ac02684e7064a0d3c1878d910552073c346404d900622cc679802b11c211fc2988241031a01340f68dd100d2239c03e83b900b60b841878499021e18243068cff0b1e17942ca830303a204840d580e701b501360b788fe806f052c401843904ba0f3c05480bf04fa00dc0c78d3709fa16cc2458057086609ba01bc14b100610e405f8cf3006e3744026807d1abe06544fd419f8296200c21c81c9017f052c43780bf11c1064e0f688c482f30a1c6a0826911490536049817882970324002413f862a0b8a081c47b101d03a624d817117e9034e0db8d0b13b102fe012888e817b2fc41428c2e8167061414d4079817e2bf2038c7e1008a0a42017c24304921ea2002c02f165e0012030c95f042900c60cf867a805f00140178d25006201843fe87ab077e11ec1248071101e201a038c0311a4a01843d582490ffa11ec1df852f07a615bc1578b370ffe0b841878341055635a430486130b72153c2cc8683063e355c4008335066214145a180b302820acc56740618062349405e823f1a4a204433d8ccf00c2031442087b880c334941e9856f166e11ec1df80c50f620b8416c8061071e379c18f87b2806300c43fe88050e22201c13a83c71a4a1eac170830f093232c402080bf008a1f4c081857503f62d0c0ed87e300fe02543ff8071153900c6692803100f202f606287ae80f31c441e38d250aea2d0c0ed80c50f721ecc3d8853105c221041dc8b0880c303143d34031818a1eda017c02f0a7a123400280310ffa1f0c23e80c50f5e0f2403083091bba206c2b782af16861fcc04a81b11029018629e82370f8611f41e4817304ce01843eb8d351036210424c868d0d2a0a84669858b0776150403c881309aa1cb406987e7082a06940bf8b1e80c3047c24e80450b0a17241848d351035010e24d82a08063001401783bf0a7a0be401887bf008602f43d540438f7e0f2410a867b199e36446d38806806300bc002803100860efc115867b199e08fc06287a70f4a05cc18788410aa2064c3dc4043805e0efc115867b199e001442083c90a7a0be4018848d0086369c3e64043877e08ac34186630b7205cc021830909920d040308d6902fe0b6c5ee40618fc20f4c2b78d69166e0cfa021c3c91a6a1f84187817f17ad00c601883bf0a7a0be424d804305461efa021c23f198d00c61df853d05f20b643df8807048e04fc02187aa805f00140a5802f0ffa1f0c3eb881902e614d406287af015209746798dd1005601a42ba81fb08de35646d581310fce27c426a84e509ba11dc0308213025207ac13e87f2805f00140a6802f100a1f2c17c81731bad00be00283c7029a14c40a581c70f7e1f4c23f82e1061e15d40fd80e916861f8c3d5880104820f04018802f0bf20bd43ff831d0c26139c2cc842106a5071e1e3814d0a6203140e387a504ba33cc015857508de2d0c67e87c50f8e11dc1dc831f05c20c3c2fc41c79bb605360a5814d091a20b43ef82f90ade0abc6f380950fee20940d8c089161505360a68711100d) (ReplayFast.packedGroup 6 0x2ada0fac0a7155a0b5455741f1882e0f920f7c1ef03e207d2129c163032606cc0eb81d48363075c0fb418b8432062c0d840b18afa005425580b083bb03340be80cb03ba058a0ffc1ff04a509d606480cc84df030c24e80c9106909a6044830f0192210a133c26304cb0324125426384c6029c04d8b0084c7308404e8aec8323132c0c8409984fe0262130c3150681097606480c31085095e0648004829f10d40a7424b8932127444942458aea2752067c171019e0342074c245026605c411140b197ea091411180b101d204ca122c16f02e6033211ecdb503a903d608680f483b3322425f8c8483a711f4123826302e607bc2c6413b806e04ea090c7a502420324597882e836f0eec150418b842e07e40eb818a81ff07641c281b681e703cc07f41b983720a5425d84c31975005600a81d2805300540144037802a00da002c015000908e600a833a846f00545034231802a1442115c015119d089600a87c8844700544314219802a1f7210bc0151145084e00a89048413005442f4207802a24220fcc015111107de00a883e83eb005445441db802a232a0ecc0151191075600a88c4839f005446841c9802a234a0e3c015120506ee00a881c836f005446641b3802a239a0d8c015114106be00a890c8357005448741a7802a21f20d2c01510b9068600a88ea833f0054401419d802a1d8a0c9c01511e105f600a88e082d3005445d4165802a1fb20b1c0151165058600a88be82bf00544604157802a1fd20a6c0151055052e00a87b4827f0054433413b802a21fa09ac01510ed04ce00a886e8263005443d4121802a20ca08ac0151091043e00a88608207005442a40fd802a20f2075c01510b5036e00a889a81a3005441b40cd802a223a065c01511e5031e00a8906817f005448840bb802a2292058c0151101022600a80c30009021e6558c59059e3202040c0c900d70054478808111da022403583c51b4e021c47a4089802a020447688dd057a23c404388f511c602ec05f80b10c32161c044836a817f00544788493093a375444840bb802a23c404388f507a613cc05d8493093a349c44840bb802a23c404388f5010223b405d831f083223a205dc015010223b4478808711ea238c46e80b10c32161c15e836701130abc0ab408791ba02044768499075a02c447140818102212c06188048103005447883d111c6237405483c91a4a0f8c438830908fe1234170808111ea12646c8868d0d22164c2c48663027e0c0c26288e905760b54192828d195a11cc2524081802a23c41e883c90bad008629c853b004101c6140896e80df05b40998135026e28da034c0890b36163c034406d84c60582035c8dd06f623a2034c223134a0742030c47d08f621aa01dc259068900be0be82031b66348a012c33d00da0076035806f1089005601281790102009400e80cb002a052c09d8827104a0ab403887db03ba1faa00ac025005e0ab401780cb0102064c03880150fce1fbc06d8275062e372c6e086930f7a179c67583dd06f21fa200ac0cb0102064c01280150fae206c40c82430086021c3e189410fe500560178081004a032c00a803b105a1f843e68169060e057a01dc081019609d401d824300d2331c3dd80610fa101a60a9802480771f7c6e087ca802b00bc040802501962504675803d00760d5c03480bb105a005441040bb8196064c6e583170d260594429402f818e032c0408193004a1edc3dc87af005e040c3d480d7029900be03887a7005e331a040c2a7004900ee3f087d101761f62012c03b003a032c1eb80cd09a61ff409083b3004a0a0406881630f7e1f8c120847f01d62014246852f01fa204433d86830b72020408a80950fe202240c685e5021e04bc0bf8ae281032014297850701020b8405f40eb819603341eb84d30242009401d828101a2058c0548dd104ba06740d984fd0ad204c4075419d804a011c01d40d18152048c01e825901a2067405a81af0fc5009606580cd0ffa04841eb84d300e21f4c3f1819d004a1efa0cecb25033a201201dc0cb07ae033426987fd100e0ecc0cf81a5100a11ec01d81630f7e1f8c120880e807704840658ceb007606820d2c3d709a633cc06680cb0ffa2c943df847f03f2201a0d0c7f101761ffa0cfc0cb019a0bca0cec03d04b233ac05a87ff00d200520b2c01d103e090c065816506f2331c3ec41658196204c0b28818810f126c0c68677010e05642ad4121803a048209fc3b9027d052e00e814a808f05fc023417b849e3712068c17b01a1064e11c80048317036c4414071833a01c20c3c0ab042d03b621280ec82f315c442840f78d1203da081c243020505ae0b58a43026e0fd20b5cb5313062f7206ac16f01a900561bc801482cb0de42164163829a0edc1d883b301961ebc3968812821304244ba414d818e032c066814d02c61efc3d588050e5a00740bc87fc82c705ac0a680cd0196058c0b2872d0f7e1ff4402801d02f3242c07e4165819a031c0b183d707960534425824710ea21320b1c19d0496082c6e28070829b05344c3814d0bfa06742b68cdd00e1053606680cb033a0a9c0b1872d00e2201c00e87ff029a048405d87f082c70a9c2fe415791da0224463414d89d2109c054825704fa063c10081bd09fa10cc0a6411584ce09b43f8410985f606f207ac16702c611340ef40e79272039c25a84b9194d)))) (q (q (ReplayFast.packedGroup 6 0x70c24640f9883200a207bc18500f103ae689851d06dd03160e98c5a80f3039406280ea809f06240c28029091a03dc027805300b202dc12e826100f22a1a07bc0c901c903ae07b812081cb06240c2806180c201aa06bc0c301922112068cac50142307a034c1b3051605f2022c231091a03a45f8403180620454064814a806306240bc804503d20a4c087806901a215dc1048dcb0d1a333c669803101fa332c11380d7101a03942778176806300c40fb81ed02950116087806901a2011410880370412331c0814045808a03f4087803103ee01a4068814b01d600dc10482431b9603be298826b0d1a1a3c349821b0bba167c0e88159046501160228227021e00c40fb806901a209ac01b820904160a4c6e5868f199e177406b814b01d6074407c80ef101a148c08d40d7843a089c09081af03f101160228ccb01f9011601b8209029600c402281f680d301a4100810e80d3035c01881f705d203f40c681fd03d61a1c297826d0bd6047433d818904f215c40018293034a07a4034420181ae07f46cb81ea81af07f412181af01ae03f20fec18904f20a2410441eb9022040a018c037006200bc0684031805207ac0fe8031024107f612680291a4500c608f816f041211f4138803083f311f42dd867b075224a42a041eb83fa03f20e9c01f015a320a0d8c1eb01be067a0c7c03d03e503ae04181f6808b134c2978243018601140bc810e808b09b404181ed031a00a4698827b0d1a1a3c020804504361774068811d03a209e44e64025806e0014012818f018603aa0c7c0c3036208220aec40b1472247a091c12304fa11740ae413b848a042611288db003e2f12076c21d07e5037e0f581d503da058a06ac3d11a7101360f3804387f2343a008c11f093637243468cd319f609cc2988247008601341d485ed043615041dd8011099a03b203ec07d01a900fe63780ad188d00a612b818504ee00dc014818900d500a60c28037046209241dd82470a8a1a0c2e0848d007e00a409d818f02da074c0c480cd09a609f412a84fd0402037c08441d3830a00dc1188275049104ee0c28249031204ec0e98257006e1234118806b0776010c065800503aa020c19780030505074e09d8189049200dc0bf8217019a07e41dd81d304310a0e175809515fd04ee0c2813b02fe088a09dc189030a04ec09982d9026908562dd85c1199e1a0c6e58215017d09d61dd824704e909de0c4813284eb151433d85c501a909260c4802904921cb4269424984ae06ca0d7c249048e0482098c037035e04c40d58247198e071a12dc25b04ea31240568c9884eb07c43778c5484b731f461f80d318e1094e1e284ea848b2edc5e380ad17b508965da82ff176107ee32d835483eb0e041a041f185a20d020f7c2dd068106ee032833681c30954070403b807a00ea0b2c185059500e60c2803882af07ec01b41058792180a001c1050005034e16b834080070e6c00184d28167067c061811480db058c0be830f05c227646858302800702cc06981f507360ae425081f1000600dc0ff8337019207ac0b28225037601b40ab41eb83de07aa0ffc253033d000e15c84a107aa14146ba8cdb000507d602380d381a607c61cd81b9806e095c0c9417787760f0c07540d384ae0e6c06680b30736058c02280d302f901f62e5807c81e7032411240b3841a02ca06ec17104e902ce12b80f30a0202cc15c848501b902ce082839b019a03cc1388177022a09540be80b301d206e2059c03d016506e601b81930a5e04cc1108215023e19ec218891b0bc905de1cd81050283030c0cf412d84ea0862079c1050736141426980f3028201ca082c12d0ade141466f8104829f0e141a0403380660d7c1ae8ae4828b2b740198361179d04161e881f0810f06e414a8283052a12dc25e8bec80cb00dc03283ff1a21019601b825b048a00dc0328d2503f601fa032c03707fe00dc14e82050552096c15b8cfd0e2201441538185000a0194043810d0a4e044431a8166810f00dc00282a904b604140a783411a4a07ec0434065806e001410282a904b60adc082814f06823494048809500ca07fc0a28229010e046408683a2810f09dc0bb8381010d051614e825b006e053c0c2805506820514151811303e904462558266820b00dc14e871104b6053c02a82a7040a0614155835506a204142a48ce50292001404884ab0222099a155ccfd07ca165c33242a98aea00da151c18500aa04440a2429d9ba600da0a7c597029e079a14cc3a5065a003e14c800e8537025411c8b048523025411c8ae2851b014402a82f683d7055c0f5816485170aac1a042878186211a0d1c46b0345088611f8247026506f6086816680b70a0406e805a81e70954054818f0cc2144c14e805d08b211d416f80f3037906a60d4819284070ce4687416b8af6040204fc16b014e027a0c0c0c3024104a61e28665166d04060c08d5a81ef11fc15f4097804204a2017c0f7005e025a07bc2031335025e1018101012e174413c818105160db41108db70a3a03dc08d428397ce12cc5f44205878e00da04bc205012d09ee3ea8d90813f01bc270409784fa371410f8924804b030c07e400b812e002c54c809f15450076012801d107109de13b8ab3157e0b6c55e427784ee2b0c1668ab884ef0b5413b41f583ea02840518bfb183a0b3c60441f583ea2af45618277859e) (ReplayFast.packedGroup 6 0x2a46758021024600ea012c15d03750086008800b000a008410784d3000633ac06480408043002c00e82c90016008401c84d30502002c0088259007a06ec0ae80b480430014001802101ba009400880c1001500960028031019e0502010c0950472134c00e8adf00160014675811680230084002801101c2046a010c00b007a03e2008c00b024a00746bd400b81f2004412b803700160ab4035400b80160ab4008400b804200940018257004200940be8133077e0b84187822110221a0c2dc82f5005a00ac6b480130a5e1a142a6867b006e12340ce81a11bbe0c8c19081b300ee009c097800b083612e40d1806c80170084008800b008e0a6a013c021002200740238290804b00dc246825700160074035817d0afa032c11083bf17e2009465f4011804e095c0028011019a03cc00181a1010a01f2008c0050236009c00e8011005224ac05d402981b600dc18882168023007401b848d0462009c0b78bf10ae200a41098011018d00a600e803704621234013816f17e215c41278d230066073c01481c88067007401b8231091a009c0b78bf10ae2001410a808315c600cc0b7811f006e049c015813d0bda09040b04033803a00dc118848d000a082c07b402784ae001400e81330446071412781351a4604fc041861c804b12e41504021806e08c200ac0d9084a06442d0400b821a002c089801513c6134c00e803704b2063a00ac1130016119c08c80210076093400e8037031e0a4c1b681150a460a7c0128005002a098a010c05d02ca2504269400b8016214408c8021004e007401b803300d202c2019c1190042009c00e8033011a143407982510db500ce010800b003a00dc6aa809101560654019827d008900ce08c8021004e002c23284670226007401b81e100ea146405980f3012e03d40ef825f0096027c27c8c63046202f402040278a0e09fc001810b03c9008600584650232119c00e80210076000c00280af047202540748aef0502016c27f80de80432144005c1190226007401b85230a3a03e408e800b125605ec01380730462123432d8005031601bc098814f17ba2e4c0aa8cac8017046428e80f9023a1194233801d006e15f400180050c0e08e404a803301d2016c140800b004100ce00e81bf006608aa010c51d006e06b4193811700ad002e08c851d01f2047401b857d0006025411c800501521194233821f045e002c0718021035a221c0d880ef15d5008600e805b033603a403b81bf01fe2b7a005c22f043e008400e828f0332002c02d80e8823b00dc0f281530afa09fc001810b83c2065404840f9811200c2012cd09038207ec01240f3803a00dc05840ef803a2b6c51a813715d207d40d340bd803a02f2060cceb008102ce0e08d5502a101d6281819680d3007438281cd133d010601b819f023a068201dc03b019606e401b84d30afa052c18c868d19a601040b189d902f901063968235063601a4626403b837208fc020817102e601d4096814b0d1a334c07984d3007611dc0a24041808200740598baf04ae00740cf815715ce02846848aa8816700dc2be4075819603240a64041800a083408581e9046e007401b80c903aa032c059816303fe055c07c818d02961a4c077859f025a030402080ed00e9055e04181d4815f007411c80ae8297210411e412786ae35bc6af400d865a0032043c689010d024e5e888db17810176093809300b905162a283af0e5d048609080d3003e2f52090cbb303de2eda08ec1b30352058a08bc14f03ea081a019c033028903e611d8243032501d61e68075068d027e08b8b4e80df0024689803f80de00fc06981f1187501be64a8c510dde31e2004c11d0226337c02a8051003a0464086800500de002404f80a701f103de07b8ba8823b337c062411b818600c2062c11b03a6031417f8c3a8237314465388db18f104560c18ca4821f12d465b8c8f015a319a081cbc117a202b45f240fd85da04dc00982e481f331445a98c79151a113c5c940f7814e2f72037cb77181a2ffc5948ba914ea01bc22740e597422e8c0568ba480ff0f841c6407185a601c448940739a2e0a9202bc23115fd00a61238cc6803b095c00e8057031200a403980f911dd01ce00e818900ae05b40c2886d02ea05fc446402980ae0074002818900b20014064802902060f246d38057003a0624472801d0312015c4778499030a21b403580e5048e06da02cc0c9050d015e0028189030a00a402b807300b20f241e283e1091a03dc134807e80b300a41e8805907c501fe002818901fa325203cc25d08fe060202bc02907a2015c3fd8079078e00140c4807f01fb053c06b407f830a123407b8cb280f32d0c014407387fe00a202bcdbb0051014e679848c809f0f24039401d803a055c0c2802900a618cc03c8029003a014c319818502ae1234002808506b2015c02785ab1aaa034202bc1f50009013e0c2848d01ee2bfa00ec00506b20074064817f00ae013c0028189030a05b407e404f800a00a415780f9012a01fc02740fd8186048441a81751099015e002801d0192015c072802906e605fc00280c90312001412584ab03ea32b200ec0290aea007407e89ac803b040c12b810f0aaa05fc0c48005003a01fc08a837d049612ac5634115800a062406b410f80520f1c6d3810304ae00140c480c31099040e01485751b0a33ca07ec029030a)) (q (ReplayFast.packedGroup 6 0x19c01640018006002432d8005003a165c01580010016039c05380a3013a0054337802305fe2b2458280131849008e05c8bc8802b002c00485970cb6007400a80b917962f1a00ac0030012196c0028597003a002c073809d014e000401582ff002a28640238c2700262c1a00ac0090b2e196c00e800b01ce0bfc0018005013a028c0538001005612d44d48ba7154e2b84009c349056a3552005c00903ce019c001400980aa00740048007000a002c00a80c480170024001803d021a002c226806d0a46119c20284ab069e35940ef83290519002e0018009001614a4002802b00a200740b3806d00b6148c1aa8d5504cd002e015832501d5002600e800900920024001804d00aa002c009811900a601dc03980051aaa013c1314013803a002400980510046236c04984b918cd008e0388cc08027321c64784b917a100260098003001200940368d0c8027014400984770006015400e811300ea01dc002814900c1004e23b8003065e015400e802114c62fac5498c5f004604dc1768013083e0ac401a402d806e010c0344003805a00e402a801d000602a4014804500ae02244fc838900a2043403e80ed00c601740184003807200140168077000602046b18055003a0024089814900f100e601680390006358c0128d0f0232014c02a800b00ee0014027826300f6133c03280a701422b1a027c26f000900e60168d13007200b40018d6300aa013c002852900de01ec25a805f181901ee63d80a7181d01be02f8065096a307c0568bfe80cb30840568c0080bf029c0508065096a098c02f8ac680cb026c05380d115fe017e02f807d099d013e01680031ac6007429480e5000a029c00e809b01422b7c5528d5f009e133a01cc039003a000c6b180498206043c6468c65015a32ca01ccd13005b00e422f807f0092000c6b18055003a00b45f38a45176e343c5b48bdb05da115c02880ab17d2080c002815b029e2262016c03900fe012402a801d19be00dc073802b005a00046878d110806061c002807d00f6011c25a80a31591011e0518aca807301fc0018d6300aa0074062813b000a02bc00ac0150072011c0328cf300f100e601c806f095501fe0128d0f00060204003804900fe3302024c0031ac600740108007004a0204687809309720122040c08b00ca362a010c021001212fc00e8cdf0211008600e8021096212fc5dd801f01cd008600e80c501ce02dc0104069998a12e45f84037808632fa001c0030d1200dc23383f900d23304687807f990e0144038c301152501a600e80030d1200dc233804307f201a425c8bf1036a343c0494069803a000c344803708ce010c1fc8cc5036a343c024cc6711b6323a021c043096212fc5fa4043998212d45f5403780061a241fc801d000e343c1598467002b039c062813b096a12fc05c80ad18b9000e1fd83f90076000c01b8071058e087400a820500910056001803700aa007401d82c704520874078804308ce123415980af0205000e66f82b3122600dc00180690202001406b801504ba053c1458c3680cf01b4344405988060fe404c8d0880a7007402881bc808f0184023825d08f60202018c07f006100562068058801f2edc25d8c5c8017011c029400788ee007433780150016001c154848d00aa01440488299002a002c23b801d0cde001c04882a90166020c04740078056001c03382c500fd002e1548015016600dc4f6848d008e0074008805500a2165c002800b017614a408981f306660442005c02b00a201541b8800b074a003a05dc13b00b207d42068c77097231ea059c12b1a1d0056154812b1a1e0052058c25d01ae09a405840158b2e023415484290a3a14a4291848708d2079c0138113021a02ec18c801b1886005c64d8c99171a112400a40b18516053c621408d8166023204ac0b1012902ee2948027014e0012030c0c900c102e60ec84b9096a320a05bc01f0972318205ac4c3129102ce05a81ef016502d605a81f101a630e205acc45015a31b2059c08d05fe007c61a40978a5200ca013c097016607c401340b397f202b460340b1816207c40698bb081632f0c0568bb2815f031425f8c87195602b462f4021803e0082055ca6f003e29b204fc12117b5025e6048c170dde2fea04acbc517a61bbc5da408d811a310c61b8107189d02360468c6b11b6324a046c6ef028e31da006c01b0dde2ce2005c00d001501fe03f800a80e301c4005404f809e002a044c63300150216129800a81070354005407d820a002a03bcb2f001501d60e1800a80e704a4005406f82d6002a036c419001501ae0f1800a80d3050c005405d8396002a02dcb470015015e535800a809b36ec00540479a4a002a022c0b7001501061e8800a807b0f14005403b87a6002a01cc573001500de2b7800a80670fa4005403187ca002a017c3e3001500b61f0800a80570f7c00540298792002a013c0d317ed00962d980650255008600e8cdf009a2ee42588bba802315ec005c00b0022009c126802104f200bc07c80a9007a00941ab4021806e00440138021001600140618941006233ac0c54021804200dc01480bf0172084a014c0270042002c0028089006204e46758029048600ac66381c903ae06aa015c00503b6075c0e34029804200440b480b902bd009e00280c9004e00840dc801103b9009e00584d304b200f405a872f0732) (q (ReplayFast.packedGroup 4 0x400f801d17a6310c00a8113003600946358297192a001c01940259a26008e000801f011a343c000801d17a6324c22b80218972325a00fc025003e0084002800100562ad405280228057009400f8021015a001405180011a262aea010c01f004a001400080a30041007e000802b011a007c6948d55008201ac2678d6d01f6347a00fc001004a001400f809d15e1007e00080250056001400f809d15f500ae6898005000200aa012c00500020094689802b8232029c0134025804a07bc0698001011a0014001809d005200f42678af2804b07bc0698005004a028c55c4025800a029c0698023800a008c0518aaa8047000404b4015802a008c01280d303de07c45c08d1316f500960008b7d003e02b45c78d131709008e000810d08be0232010cab5003e2b0200ac001002a08b400a8021028e008c22f8b908047344c00a4021802a117c5bf40158002023400a810d16fd005600a8001011a1bbc0868b86802b0004046810d1719004e53c8a7f0dde2a12005ca5b14a21bbc52a40098002007404f81471769000e000802f00823442000c00300aa0074028800108be344c6878d110406337c1c5843d07f2009402083251aea0014042805903ce0084004805b04c900265f48a6118ba2a445cd80fd19750006001801d0012196c2cb81e70002) (ReplayFast.packedGroup 3 0x100060acc01e802f0076165c0f38005003a021a002c65b00070004019801f000a0074001804b000e0b9c0048095001600fc09b8113002214a40a48027050a21aa004cd130009000e000801f000a000c6898012800b000400e808d000a008c06981ef19be003a002c001011a00740028bd31926337c0104005800200240028032800700040018032800b001c05a4003801a00040468003005200f40028001002202c2006cd130036007c00682fd186d003600081130036007c00a80190dde003400b80330a461474294825b18fe0fac013401b8046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19977 : (runProg 6 (evenMask 217) (s19977,get4 s19977 0) p19977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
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
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h56 h64 h68 h72 h79 h80 h84 h102 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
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
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u100 := (R u84 (R u72 (R u68 Z186 68) 72) 84)
  have u8 := (R u72 Z353 72)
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
  have good : Claims4 f s19977 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5006 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u124 Z1443 124),Z6612,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2510 113),Z7693,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3642⟩,⟨⟨Z512,Z5502,Z512,Z512⟩,⟨(R u93 Z1594 93),Z7139,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2754,(R (R Z7781 u64 64) u108 108),Z2754,Z2754⟩,Z3876⟩,⟨⟨(R u84 Z967 84),(R Z5782 u100 100),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u39 Z1996 39),(R Z7379 u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3028 124),Z4187⟩,⟨⟨(R u72 Z1235 72),Z6410,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2251,Z7591,Z2251,Z2251⟩,Z3325,(R Z4603 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5041 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1486 93),(R Z6672 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2529 49),(R Z7714 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3708⟩,⟨⟨(R u16 Z577 16),Z5567,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7210,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2828,Z7804,Z2828,Z2828⟩,(R Z4066 u76 76)⟩,⟨⟨(R u29 Z1050 29),Z6068,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u45 Z2095 45),Z7512,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u124 Z3087 124),Z4362⟩,⟨⟨Z1316,Z6460,Z1316,Z1316⟩,⟨(R u109 Z2320 109),Z7633,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3470,Z4730⟩⟩,⟨⟨⟨Z300,(R Z5138 u100 100),Z300,Z300⟩,⟨(R u29 Z1505 29),Z6973,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2578 49),(R Z7740 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3758⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z5646,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u39 Z1783 39),Z7266,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u56 Z2856 56),(R Z7839 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩,(R Z4100 u76 76)⟩,⟨⟨Z1131,Z6156,Z1131,Z1131⟩,⟨Z2159,(R Z7538 u64 64),Z2159,Z2159⟩,(R Z3180 u64 64),Z4462⟩,⟨⟨Z1357,Z6512,Z1357,Z1357⟩,⟨(R u45 Z2338 45),(R Z7651 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3531,(R (R Z4956 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z5186,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1553,Z7023,Z1553,Z1553⟩,⟨Z2628,Z7759,Z2628,Z2628⟩,Z3827⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5720 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7337,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u124 Z2976 124),Z4138⟩,⟨⟨Z1187,Z6352,Z1187,Z1187⟩,⟨Z2199,Z7567,Z2199,Z2199⟩,Z3259,Z4532⟩,⟨⟨Z1408,(R Z6568 u64 64),Z1408,Z1408⟩,⟨Z2475,(R Z7670 u108 108),Z2475,Z2475⟩,Z3582,(R Z4978 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5012 u76 76) u100 100) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1450 84),(R Z6632 u108 108),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u113 Z2514 113),(R Z7698 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3671⟩,⟨⟨(R u15 Z531 15),Z5527,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1650,Z7148,Z1650,Z1650⟩,⟨(R Z2782 u120 120),Z7787,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3880⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),Z5838,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨Z2030,Z7390,Z2030,Z2030⟩,(R u124 Z3033 124),Z4322⟩,⟨⟨(R u84 (R u72 Z1244 72) 84),Z6428,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R Z2265 u60 60),Z7599,(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3335,Z4651⟩⟩,⟨⟨⟨Z244,(R Z5049 u76 76),Z244,Z244⟩,⟨(R u93 Z1490 93),Z6680,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2549 113),Z7723,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3719⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5593,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1712,(R Z7237 u64 64),Z1712,Z1712⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7819 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4075 u76 76)⟩,⟨⟨(R u93 Z1083 93),Z6082,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2116 109),Z7517,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3096 124),Z4378⟩,⟨⟨Z1327,Z6470,Z1327,Z1327⟩,⟨(R u109 Z2324 109),Z7638,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3493,(R Z4908 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u79 79) u103 103),Z5143,(R (R (R Z352 u67 67) u79 79) u103 103),(R (R (R Z352 u67 67) u79 79) u103 103)⟩,⟨(R u29 Z1510 29),Z6983,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2590 49),Z7745,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3762⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z5667 u100 100),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R (R Z1817 u67 67) u103 103),Z7278,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R (R u56 Z2866 56) u64 64),(R Z4104 u76 76)⟩,⟨⟨Z1144,Z6200,Z1144,Z1144⟩,⟨Z2171,Z7542,Z2171,Z2171⟩,Z3195,(R Z4478 u102 102)⟩,⟨⟨Z1369,Z6534,Z1369,Z1369⟩,⟨(R u109 Z2359 109),Z7655,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3540,(R Z4961 u76 76)⟩⟩,⟨⟨⟨Z459,(R Z5454 u100 100),Z459,Z459⟩,⟨(R u29 Z1557 29),(R Z7088 u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2681,(R Z7767 u64 64),Z2681,Z2681⟩,Z3847⟩,⟨⟨(R Z905 u20 20),Z5736,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1937,(R Z7346 u108 108),Z1937,Z1937⟩,(R u124 Z2985 124),(R Z4150 u100 100)⟩,⟨⟨Z1198,Z6362,Z1198,Z1198⟩,⟨(R Z2212 u47 47),Z7572,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u124 Z3291 124),Z4536⟩,⟨⟨Z1413,Z6578,Z1413,Z1413⟩,⟨(R (R Z2486 u80 80) u108 108),Z7674,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3595,(R Z4984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5020 u76 76) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1469 29),(R Z6648 u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2519 113),Z7702,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3677⟩,⟨⟨(R (R (R Z560 u67 67) u76 76) u79 79),Z5540,(R (R (R Z560 u67 67) u76 76) u79 79),(R (R (R Z560 u67 67) u76 76) u79 79)⟩,⟨(R Z1656 u80 80),Z7159,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z7795 u64 64),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z3884⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z5868,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z7494 u108 108),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,Z3043,(R Z4330 u100 100)⟩,⟨⟨(R u93 Z1286 93),Z6440,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z7612 u108 108),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,Z3375,Z4671⟩⟩,⟨⟨⟨Z267,(R Z5093 u102 102),Z267,Z267⟩,⟨(R u93 Z1495 93),(R Z6708 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2554 113),(R Z7729 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3732⟩,⟨⟨(R u16 Z682 16),Z5602,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1737,Z7243,Z1737,Z1737⟩,⟨(R u56 Z2841 56),(R Z7825 u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R (R Z4082 u76 76) u100 100)⟩,⟨⟨Z1102,Z6118,Z1102,Z1102⟩,⟨Z2139,(R Z7524 u108 108),Z2139,Z2139⟩,(R u45 (R u29 Z3121 29) 45),(R Z4388 u102 102)⟩,⟨⟨Z1341,Z6480,Z1341,Z1341⟩,⟨(R u45 Z2330 45),Z7643,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3500,(R Z4914 u76 76)⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),(R Z5152 u100 100),(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨(R u93 Z1530 93),(R Z6994 u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2604 113),(R Z7749 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3774⟩,⟨⟨(R u16 Z790 16),Z5700,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1823,Z7312,Z1823,Z1823⟩,(R u113 Z2928 113),(R Z4118 u76 76)⟩,⟨⟨Z1148,Z6240,Z1148,Z1148⟩,⟨(R Z2184 u108 108),(R Z7546 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3208,(R Z4515 u100 100)⟩,⟨⟨Z1381,(R Z6542 u108 108),Z1381,Z1381⟩,⟨(R u109 Z2409 109),(R Z7659 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3546,(R Z4967 u76 76)⟩⟩,⟨⟨⟨Z478,Z5462,Z478,Z478⟩,⟨(R u29 (R u15 Z1567 15) 29),Z7118,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2714 113),Z7773,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3856⟩,⟨⟨(R u84 Z922 84),Z5745,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1946,Z7354,Z1946,Z1946⟩,Z2990,Z4162⟩,⟨⟨(R u56 Z1210 56),(R Z6376 u108 108),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2237 u108 108),Z7578,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3297 124),Z4550⟩,⟨⟨Z1425,Z6586,Z1425,Z1425⟩,⟨(R u49 Z2493 49),(R Z7681 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3615,(R Z4991 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z5027 u76 76) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1481 29),Z6658,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u49 Z2524 49),Z7707,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3683⟩,⟨⟨Z569,(R Z5552 u102 102),Z569,Z569⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7176,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7800 u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,(R Z4051 u76 76)⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z6052,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u56 Z2047 56),Z7503,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z3080 124),Z4346⟩,⟨⟨(R u93 Z1299 93),Z6452,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2316 109),(R (R Z7617 u64 64) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3458,Z4702⟩⟩,⟨⟨⟨(R u72 Z276 72),Z5116,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1500,Z6951,Z1500,Z1500⟩,⟨(R u113 Z2558 113),Z7735,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3738⟩,⟨⟨(R Z720 u80 80),(R Z5612 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1763 u66 66) u102 102),Z7251,(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R u56 Z2847 56),(R (R Z7831 u64 64) u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R Z4094 u76 76)⟩,⟨⟨Z1114,Z6146,Z1114,Z1114⟩,⟨Z2151,(R Z7532 u108 108),Z2151,Z2151⟩,(R u109 (R u93 Z3150 93) 109),Z4418⟩,⟨⟨Z1350,Z6494,Z1350,Z1350⟩,⟨(R u45 Z2334 45),Z7647,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3506,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u72 (R u68 Z398 68) 72),Z5172,(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨(R u93 Z1534 93),Z7004,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2614 113),(R (R Z7753 u64 64) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3800⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5711 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1830,(R Z7331 u64 64),Z1830,Z1830⟩,(R Z2968 u60 60),Z4132⟩,⟨⟨Z1160,Z6272,Z1160,Z1160⟩,⟨Z2189,(R Z7550 u108 108),Z2189,Z2189⟩,(R (R Z3235 u47 47) u64 64),Z4526⟩,⟨⟨Z1401,Z6550,Z1401,Z1401⟩,⟨(R u16 Z2448 16),Z7663,(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3566,(R Z4972 u76 76)⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u76 76),(R Z5479 u102 102),(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R u93 Z1581 93),(R Z7130 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u56 Z2736 56),(R Z7777 u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3868⟩,⟨⟨Z936,(R (R Z5759 u100 100) u102 102),Z936,Z936⟩,⟨Z1950,(R Z7369 u64 64),Z1950,Z1950⟩,(R Z3022 u60 60),Z4171⟩,⟨⟨Z1229,Z6392,Z1229,Z1229⟩,⟨Z2243,(R Z7587 u64 64),Z2243,Z2243⟩,Z3306,(R Z4587 u100 100)⟩,⟨⟨(R (R Z1438 u20 20) u60 60),(R Z6602 u108 108),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u113 Z2506 113),Z7689,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633,(R Z5001 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5007 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1444 84),Z6616,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2511 113),Z7694,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3649⟩,⟨⟨(R u15 Z518 15),Z5516,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1606,(R Z7144 u64 64),Z1606,Z1606⟩,⟨Z2769,Z7782,Z2769,Z2769⟩,Z3877⟩,⟨⟨Z980,(R Z5797 u102 102),Z980,Z980⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z7382 u64 64) u108 108),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u124 Z3029 124),Z4314⟩,⟨⟨(R u84 Z1238 84),Z6416,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2255,(R Z7596 u64 64),Z2255,Z2255⟩,Z3328,(R Z4614 u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5042 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1487 93),Z6674,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2530 49),(R (R Z7717 u64 64) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3710⟩,⟨⟨(R u16 Z578 16),Z5579,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7227,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2831,Z7808,Z2831,Z2831⟩,(R Z4068 u76 76)⟩,⟨⟨(R u93 Z1070 93),Z6070,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2096 45),Z7513,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u124 Z3089 124),Z4364⟩,⟨⟨Z1321,Z6464,Z1321,Z1321⟩,⟨(R u109 Z2321 109),Z7634,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3488,Z4731⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),(R Z5139 u102 102),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u29 Z1507 29),(R Z6975 u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2579 49),(R Z7741 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3759⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z5657,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨Z1789,(R Z7272 u108 108),Z1789,Z1789⟩,⟨(R u56 Z2859 56),Z7844,(R u56 Z2859 56),(R u56 Z2859 56)⟩,(R Z4101 u76 76)⟩,⟨⟨Z1139,Z6164,Z1139,Z1139⟩,⟨Z2160,(R Z7539 u108 108),Z2160,Z2160⟩,(R Z3181 u64 64),Z4466⟩,⟨⟨Z1359,Z6524,Z1359,Z1359⟩,⟨(R u45 Z2339 45),Z7652,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3533,(R (R Z4957 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5426,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1554 29),(R Z7026 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7761,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5723 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1920 u102 102) u103 103),Z7338,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,Z2979,Z4146⟩,⟨⟨Z1195,Z6354,Z1195,Z1195⟩,⟨Z2209,Z7568,Z2209,Z2209⟩,Z3260,Z4533⟩,⟨⟨Z1409,Z6570,Z1409,Z1409⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7671 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3585,(R Z4980 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5014 u76 76) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u124 Z1452 124),(R Z6636 u108 108),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2515 113),Z7699,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3672⟩,⟨⟨Z536,(R Z5532 u100 100),Z536,Z536⟩,⟨(R Z1653 u80 80),(R Z7152 u108 108),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2783 u102 102) u120 120),Z7789,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3881⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z5841,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u39 Z2031 39),(R Z7391 u64 64),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z3034 124),Z4326⟩,⟨⟨Z1254,Z6430,Z1254,Z1254⟩,⟨(R Z2266 u60 60),(R Z7604 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3339,Z4654⟩⟩,⟨⟨⟨Z247,(R Z5050 u76 76),Z247,Z247⟩,⟨(R u93 Z1491 93),(R Z6687 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2550 113),Z7724,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3721⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5597,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1723,Z7238,Z1723,Z1723⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7822 u64 64) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4078 u76 76)⟩,⟨⟨Z1091,Z6086,Z1091,Z1091⟩,⟨(R u109 Z2121 109),(R Z7521 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 (R Z3102 u108 108) 124),(R Z4382 u100 100)⟩,⟨⟨Z1328,Z6472,Z1328,Z1328⟩,⟨(R u109 Z2326 109),Z7640,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3495,(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z5146,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u93 Z1527 93),Z6987,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2591 49),Z7746,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3763⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z5675 u102 102),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1819,Z7279,Z1819,Z1819⟩,(R u49 Z2895 49),(R Z4114 u76 76)⟩,⟨⟨Z1145,Z6212,Z1145,Z1145⟩,⟨Z2180,Z7543,Z2180,Z2180⟩,Z3205,Z4494⟩,⟨⟨Z1370,Z6536,Z1370,Z1370⟩,⟨(R u109 Z2361 109),Z7656,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3542,(R Z4964 u76 76)⟩⟩,⟨⟨⟨Z471,(R Z5455 u102 102),Z471,Z471⟩,⟨(R u29 Z1564 29),Z7091,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2705,(R Z7769 u108 108),Z2705,Z2705⟩,Z3849⟩,⟨⟨(R Z906 u20 20),Z5738,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1940,Z7348,Z1940,Z1940⟩,(R u124 Z2986 124),(R Z4151 u100 100)⟩,⟨⟨Z1199,Z6366,Z1199,Z1199⟩,⟨(R Z2214 u47 47),Z7573,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3293,Z4546⟩,⟨⟨Z1414,Z6580,Z1414,Z1414⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7677 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3596,(R Z4985 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5022 u76 76) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1473 29),(R (R Z6652 u64 64) u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2521 113),Z7703,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3679⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z5541,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R Z1657 u80 80),(R Z7162 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2787,(R Z7797 u108 108),Z2787,Z2787⟩,Z3885⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z5935,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z7500 u64 64),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z3044,(R Z4332 u100 100)⟩,⟨⟨(R u93 Z1287 93),Z6444,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2313 109),(R Z7613 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3422,Z4675⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5097,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1496 93),(R Z6712 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2555 113),(R Z7731 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩,⟨⟨(R Z696 u13 13),Z5603,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R (R (R Z1760 u66 66) u100 100) u102 102),Z7248,(R (R (R Z1760 u66 66) u100 100) u102 102),(R (R (R Z1760 u66 66) u100 100) u102 102)⟩,⟨(R u56 Z2843 56),(R (R Z7826 u64 64) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R (R Z4086 u76 76) u102 102)⟩,⟨⟨Z1107,Z6128,Z1107,Z1107⟩,⟨Z2144,Z7525,Z2144,Z2144⟩,(R u45 (R u29 Z3125 29) 45),Z4402⟩,⟨⟨Z1343,Z6484,Z1343,Z1343⟩,⟨(R u45 Z2331 45),Z7644,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3501,(R Z4915 u76 76)⟩⟩,⟨⟨⟨(R u72 (R u68 Z391 68) 72),(R Z5156 u100 100),(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨(R u93 Z1531 93),Z6995,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2605 113),(R Z7750 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3793⟩,⟨⟨(R u16 Z793 16),Z5701,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1824,Z7318,Z1824,Z1824⟩,Z2942,(R Z4119 u76 76)⟩,⟨⟨Z1154,Z6247,Z1154,Z1154⟩,⟨(R Z2185 u108 108),(R Z7547 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3209,(R Z4518 u102 102)⟩,⟨⟨Z1383,(R Z6544 u108 108),Z1383,Z1383⟩,⟨(R u109 Z2411 109),(R Z7660 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3547,(R Z4968 u76 76)⟩⟩,⟨⟨⟨Z491,(R Z5467 u100 100),Z491,Z491⟩,⟨(R u29 Z1568 29),Z7119,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2719 113),Z7774,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3857⟩,⟨⟨(R u84 Z924 84),Z5746,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1947,Z7356,Z1947,Z1947⟩,Z2999,Z4166⟩,⟨⟨(R u56 Z1216 56),Z6380,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2238 u108 108),Z7579,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3300,Z4551⟩,⟨⟨(R Z1434 u20 20),Z6588,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u49 Z2494 49),Z7682,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3619,(R (R Z4993 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z5028 u76 76) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6660,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2525 49),(R Z7711 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3684⟩,⟨⟨(R u16 Z571 16),(R Z5554 u102 102),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7181 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u56 Z2796 56),(R Z7801 u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R Z4052 u76 76)⟩,⟨⟨(R u84 Z1037 84),Z6054,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),Z7504,(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,(R u124 Z3082 124),Z4350⟩,⟨⟨Z1304,Z6454,Z1304,Z1304⟩,⟨(R u109 Z2317 109),Z7619,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3460,Z4703⟩⟩,⟨⟨⟨Z281,Z5121,Z281,Z281⟩,⟨(R u29 Z1501 29),(R Z6952 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2574,Z7736,Z2574,Z2574⟩,Z3739⟩,⟨⟨(R Z721 u80 80),(R Z5620 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1765,Z7257,Z1765,Z1765⟩,⟨(R u56 Z2850 56),Z7833,(R u56 Z2850 56),(R u56 Z2850 56)⟩,(R Z4095 u76 76)⟩,⟨⟨Z1117,Z6148,Z1117,Z1117⟩,⟨Z2152,Z7533,Z2152,Z2152⟩,(R u109 (R u93 Z3151 93) 109),Z4426⟩,⟨⟨Z1354,Z6496,Z1354,Z1354⟩,⟨(R u45 Z2335 45),Z7648,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3527,(R Z4952 u76 76)⟩⟩,⟨⟨⟨Z406,Z5173,Z406,Z406⟩,⟨(R u93 Z1535 93),(R Z7009 u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2615 113),Z7754,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3806⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5712 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1832,Z7332,Z1832,Z1832⟩,(R Z2970 u60 60),Z4134⟩,⟨⟨Z1167,Z6284,Z1167,Z1167⟩,⟨Z2192,(R (R Z7551 u64 64) u108 108),Z2192,Z2192⟩,(R Z3237 u47 47),Z4527⟩,⟨⟨Z1403,Z6554,Z1403,Z1403⟩,⟨(R u16 Z2453 16),(R Z7667 u108 108),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3572,(R Z4973 u76 76)⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u76 76),Z5489,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R u93 Z1583 93),Z7131,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u56 Z2748 56),(R Z7778 u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3873⟩,⟨⟨(R Z958 u20 20),(R Z5769 u100 100),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u39 Z1983 39),Z7371,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z3023 u60 60),Z4182⟩,⟨⟨(R u72 Z1230 72),(R Z6400 u64 64),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2244,Z7588,Z2244,Z2244⟩,(R u124 Z3309 124),(R Z4595 u102 102)⟩,⟨⟨(R (R Z1439 u20 20) u60 60),Z6606,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u113 Z2507 113),(R Z7690 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3635,(R (R Z5002 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5010 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u124 Z1446 124),(R Z6628 u64 64),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2512 113),(R Z7696 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3653⟩,⟨⟨(R u15 Z519 15),Z5521,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u16 Z1623 16),(R Z7145 u108 108),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2778,Z7783,Z2778,Z2778⟩,Z3878⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z5809 u102 102),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R (R u39 Z1999 39) u47 47),Z7383,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u124 Z3031 124),Z4316⟩,⟨⟨(R u84 (R u72 Z1239 72) 84),(R Z6424 u108 108),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z2257,Z7597,Z2257,Z2257⟩,Z3331,(R Z4615 u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5045 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1488 93),Z6676,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2531 49),Z7718,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3712⟩,⟨⟨Z581,Z5580,Z581,Z581⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7231 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7810,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R Z4070 u76 76)⟩,⟨⟨(R u93 Z1076 93),Z6078,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2110 109),Z7514,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3091 124),Z4366⟩,⟨⟨Z1322,(R Z6466 u108 108),Z1322,Z1322⟩,⟨(R u109 Z2322 109),(R Z7636 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3489,(R Z4906 u76 76)⟩⟩,⟨⟨⟨(R u39 (R u15 Z320 15) 39),Z5141,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u29 Z1508 29),Z6976,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2588 49),Z7742,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3760⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z5658,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z7273 u108 108),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7845 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,(R Z4102 u76 76)⟩,⟨⟨Z1142,Z6180,Z1142,Z1142⟩,⟨Z2161,Z7540,Z2161,Z2161⟩,(R Z3182 u64 64),Z4470⟩,⟨⟨Z1360,Z6528,Z1360,Z1360⟩,⟨(R u109 Z2356 109),(R Z7653 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3536,(R Z4959 u76 76)⟩⟩,⟨⟨⟨(R u65 Z446 65),Z5432,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1555 29),Z7029,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7762 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3830⟩,⟨⟨Z883,Z5732,Z883,Z883⟩,⟨Z1931,Z7341,Z1931,Z1931⟩,(R u124 Z2983 124),Z4147⟩,⟨⟨Z1196,Z6356,Z1196,Z1196⟩,⟨(R Z2210 u47 47),Z7569,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3261,Z4534⟩,⟨⟨Z1410,(R Z6574 u108 108),Z1410,Z1410⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7672 u64 64) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3589,(R (R Z4981 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5016 u76 76) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z6640 u108 108),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u113 Z2516 113),Z7700,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3674⟩,⟨⟨Z554,Z5536,Z554,Z554⟩,⟨Z1654,(R Z7153 u108 108),Z1654,Z1654⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z7790 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z3882⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z5845,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u39 Z2032 39),(R Z7396 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3035 124),Z4327⟩,⟨⟨(R u29 Z1255 29),Z6432,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2298 45),(R Z7605 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3341,Z4655⟩⟩,⟨⟨⟨Z257,(R Z5056 u76 76),Z257,Z257⟩,⟨(R u93 Z1492 93),(R Z6700 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2551 113),Z7725,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3722⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5598 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1735,Z7239,Z1735,Z1735⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7823 u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z4079 u76 76)⟩,⟨⟨Z1095,(R Z6098 u64 64),Z1095,Z1095⟩,⟨(R u109 Z2122 109),Z7522,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 (R Z3103 u108 108) 124),(R Z4384 u100 100)⟩,⟨⟨Z1330,Z6474,Z1330,Z1330⟩,⟨(R u109 Z2328 109),Z7641,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3496,(R (R Z4911 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u72 Z382 72),Z5147,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1528 93),(R Z6991 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2602 113),(R Z7747 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3765⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z5688,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨Z1820,Z7284,Z1820,Z1820⟩,(R u49 Z2902 49),(R Z4115 u76 76)⟩,⟨⟨Z1146,Z6224,Z1146,Z1146⟩,⟨Z2182,Z7544,Z2182,Z2182⟩,Z3206,Z4506⟩,⟨⟨Z1375,Z6538,Z1375,Z1375⟩,⟨(R u109 Z2362 109),Z7657,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3543,(R Z4965 u76 76)⟩⟩,⟨⟨⟨Z472,Z5458,Z472,Z472⟩,⟨(R u29 (R u15 Z1565 15) 29),Z7108,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2708 113),Z7770,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3854⟩,⟨⟨(R Z907 u20 20),Z5741,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1943,Z7349,Z1943,Z1943⟩,(R u124 Z2987 124),(R Z4155 u102 102)⟩,⟨⟨Z1201,Z6368,Z1201,Z1201⟩,⟨Z2235,Z7576,Z2235,Z2235⟩,Z3294,Z4547⟩,⟨⟨Z1416,Z6582,Z1416,Z1416⟩,⟨(R u49 Z2490 49),Z7678,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3613,(R Z4986 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5023 u76 76) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1474 29),Z6654,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2522,(R Z7704 u64 64),Z2522,Z2522⟩,Z3680⟩,⟨⟨(R (R (R Z563 u67 67) u76 76) u79 79),(R Z5546 u100 100),(R (R (R Z563 u67 67) u76 76) u79 79),(R (R (R Z563 u67 67) u76 76) u79 79)⟩,⟨(R Z1658 u80 80),Z7165,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7798 u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,Z3886⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),Z6030,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u56 Z2042 56),Z7501,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3051,(R Z4334 u102 102)⟩,⟨⟨(R u93 Z1292 93),(R Z6448 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2314 109),(R Z7615 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3427,Z4687⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5104,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1497 93),Z6921,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2556 113),Z7733,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩,⟨⟨(R Z718 u80 80),Z5607,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),Z7249,(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,⟨(R u56 Z2844 56),(R Z7828 u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R (R Z4087 u76 76) u102 102)⟩,⟨⟨Z1108,Z6130,Z1108,Z1108⟩,⟨Z2146,(R Z7530 u64 64),Z2146,Z2146⟩,(R u109 (R u93 Z3141 93) 109),Z4403⟩,⟨⟨Z1344,Z6488,Z1344,Z1344⟩,⟨(R u45 Z2332 45),(R Z7645 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3503,(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),(R Z5160 u102 102),(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨(R u93 Z1532 93),(R Z7002 u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2612 113),(R Z7751 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3794⟩,⟨⟨(R u16 Z796 16),(R (R Z5708 u100 100) u102 102),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1826,(R Z7319 u64 64),Z1826,Z1826⟩,Z2946,Z4130⟩,⟨⟨Z1155,Z6252,Z1155,Z1155⟩,⟨(R Z2186 u108 108),(R Z7548 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3211,(R Z4519 u102 102)⟩,⟨⟨Z1386,Z6546,Z1386,Z1386⟩,⟨(R u109 Z2420 109),Z7661,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3563,(R (R Z4969 u76 76) u100 100)⟩⟩,⟨⟨⟨Z492,(R Z5468 u100 100),Z492,Z492⟩,⟨(R u29 (R u15 Z1569 15) 29),Z7123,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2720 113),(R Z7775 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3861⟩,⟨⟨Z927,Z5752,Z927,Z927⟩,⟨Z1948,(R Z7361 u64 64),Z1948,Z1948⟩,Z3018,Z4167⟩,⟨⟨(R (R Z1222 u8 8) u20 20),Z6382,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z2239 u108 108),(R Z7581 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 Z3302 124),(R (R Z4556 u100 100) u102 102)⟩,⟨⟨(R (R Z1435 u20 20) u60 60),Z6596,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u49 Z2496 49),(R Z7684 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3620,(R Z4997 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z5037 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1484 93),Z6664,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2526 49),(R Z7712 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3688⟩,⟨⟨(R u16 Z572 16),(R Z5558 u102 102),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7187 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7802 u64 64) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,(R Z4062 u76 76)⟩,⟨⟨Z1042,Z6062,Z1042,Z1042⟩,⟨Z2083,(R Z7505 u108 108),Z2083,Z2083⟩,(R u124 Z3083 124),Z4351⟩,⟨⟨Z1307,Z6456,Z1307,Z1307⟩,⟨(R u109 Z2318 109),Z7625,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3464,Z4706⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5122,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u29 Z1502 29),Z6971,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2575,Z7737,Z2575,Z2575⟩,Z3741⟩,⟨⟨Z722,Z5632,Z722,Z722⟩,⟨(R u39 Z1770 39),(R Z7258 u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 Z2852 56),Z7835,(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R Z4098 u76 76)⟩,⟨⟨Z1119,Z6150,Z1119,Z1119⟩,⟨Z2157,Z7534,Z2157,Z2157⟩,Z3158,Z4450⟩,⟨⟨Z1355,Z6500,Z1355,Z1355⟩,⟨(R u45 Z2336 45),Z7649,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3528,(R Z4953 u76 76)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5178,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1536 93),(R Z7016 u108 108),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2616 113),Z7755,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5715 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1835,Z7334,Z1835,Z1835⟩,(R u124 Z2973 124),Z4135⟩,⟨⟨Z1172,(R Z6292 u64 64),Z1172,Z1172⟩,⟨Z2197,Z7558,Z2197,Z2197⟩,Z3242,Z4530⟩,⟨⟨Z1406,Z6556,Z1406,Z1406⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7668 u108 108),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3575,(R Z4974 u76 76)⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u76 76),Z5494,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨(R u93 Z1590 93),(R Z7136 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u56 Z2749 56),(R Z7779 u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3874⟩,⟨⟨(R Z959 u20 20),(R Z5778 u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u39 Z1984 39),Z7372,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z3024 u60 60),Z4183⟩,⟨⟨(R u84 Z1232 84),Z6404,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2246,Z7589,Z2246,Z2246⟩,(R Z3314 u120 120),(R Z4599 u102 102)⟩,⟨⟨Z1440,Z6608,Z1440,Z1440⟩,⟨(R u113 Z2508 113),Z7691,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3639,(R (R Z5003 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z5011 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z6630 u108 108),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u113 Z2513 113),Z7697,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3656⟩,⟨⟨Z522,Z5526,Z522,Z522⟩,⟨(R Z1628 u64 64),Z7147,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z7786 u64 64),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3879⟩,⟨⟨(R u84 Z1019 84),(R Z5810 u102 102),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R u39 Z2001 39) u47 47),Z7384,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u124 Z3032 124),Z4318⟩,⟨⟨(R u72 Z1241 72),Z6426,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2260,(R Z7598 u108 108),Z2260,Z2260⟩,Z3333,(R Z4619 u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5046 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1489 93),Z6678,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2532 49),Z7719,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3718⟩,⟨⟨(R u16 Z584 16),Z5587,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7232,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2835 u120 120),(R Z7818 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4074 u76 76)⟩,⟨⟨(R u93 Z1077 93),Z6080,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2115 109),(R Z7515 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3093 124),Z4367⟩,⟨⟨Z1323,(R Z6468 u108 108),Z1323,Z1323⟩,⟨(R u109 Z2323 109),Z7637,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3491,(R Z4907 u76 76)⟩⟩,⟨⟨⟨(R u72 Z329 72),Z5142,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1509 29),Z6982,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2589 49),Z7743,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3761⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z5661,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z7274 u108 108),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7847 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,(R Z4103 u76 76)⟩,⟨⟨Z1143,Z6192,Z1143,Z1143⟩,⟨Z2162,Z7541,Z2162,Z2162⟩,Z3183,(R Z4474 u100 100)⟩,⟨⟨Z1368,(R Z6532 u64 64),Z1368,Z1368⟩,⟨(R u109 Z2358 109),Z7654,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3538,(R Z4960 u76 76)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5449,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z7087,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7765 u64 64),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3843⟩,⟨⟨Z900,Z5733,Z900,Z900⟩,⟨Z1936,(R Z7342 u64 64),Z1936,Z1936⟩,(R u124 Z2984 124),Z4148⟩,⟨⟨Z1197,Z6360,Z1197,Z1197⟩,⟨(R Z2211 u47 47),(R Z7571 u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3263,Z4535⟩,⟨⟨Z1411,(R Z6576 u108 108),Z1411,Z1411⟩,⟨(R Z2485 u80 80),Z7673,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3591,(R (R Z4982 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5019 u76 76) u100 100),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z6644 u108 108),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u113 Z2517 113),Z7701,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3675⟩,⟨⟨(R (R (R Z559 u67 67) u76 76) u79 79),Z5537,(R (R (R Z559 u67 67) u76 76) u79 79),(R (R (R Z559 u67 67) u76 76) u79 79)⟩,⟨(R Z1655 u80 80),(R (R Z7157 u64 64) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2785 u102 102),(R Z7793 u64 64),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3883⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),Z5846,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z7493,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,Z3038,Z4328⟩,⟨⟨(R u93 Z1281 93),Z6434,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2299 45),Z7606,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3373,Z4667⟩⟩,⟨⟨⟨Z266,Z5091,Z266,Z266⟩,⟨(R u93 Z1493 93),Z6704,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2553 113),(R Z7726 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3725⟩,⟨⟨Z671,Z5601,Z671,Z671⟩,⟨Z1736,Z7242,Z1736,Z1736⟩,⟨(R Z2839 u103 103),(R Z7824 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4080 u76 76)⟩,⟨⟨Z1098,Z6114,Z1098,Z1098⟩,⟨Z2136,Z7523,Z2136,Z2136⟩,(R u45 (R u29 Z3115 29) 45),(R Z4386 u102 102)⟩,⟨⟨Z1335,Z6476,Z1335,Z1335⟩,⟨Z2329,(R Z7642 u64 64),Z2329,Z2329⟩,Z3498,(R (R Z4912 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u72 (R u68 Z385 68) 72),(R (R Z5148 u100 100) u102 102),(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨(R u93 Z1529 93),Z6992,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2603 113),(R Z7748 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3773⟩,⟨⟨(R u16 Z789 16),Z5693,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1821,Z7285,Z1821,Z1821⟩,(R u113 Z2921 113),(R Z4116 u76 76)⟩,⟨⟨Z1147,(R Z6232 u64 64),Z1147,Z1147⟩,⟨(R Z2183 u108 108),(R Z7545 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3207,Z4510⟩,⟨⟨Z1380,Z6540,Z1380,Z1380⟩,⟨(R u109 Z2365 109),Z7658,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3545,(R Z4966 u76 76)⟩⟩,⟨⟨⟨Z475,Z5459,Z475,Z475⟩,⟨(R u29 Z1566 29),Z7112,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2713 113),Z7771,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3855⟩,⟨⟨(R u84 Z920 84),Z5742,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1945,(R Z7352 u64 64),Z1945,Z1945⟩,(R u124 Z2988 124),(R Z4156 u102 102)⟩,⟨⟨(R u56 Z1205 56),Z6370,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2236 u108 108),(R Z7577 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z3296 124),Z4548⟩,⟨⟨Z1419,Z6584,Z1419,Z1419⟩,⟨(R u49 Z2492 49),Z7680,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3614,(R Z4990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5024 u76 76) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1477 29),Z6656,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2523 49),(R Z7705 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3682⟩,⟨⟨Z568,(R Z5550 u100 100),Z568,Z568⟩,⟨Z1659,(R Z7169 u64 64),Z1659,Z1659⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7799 u108 108),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩,(R Z4050 u76 76)⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),Z6046,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u56 Z2044 56),Z7502,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 Z3079 124),(R Z4336 u102 102)⟩,⟨⟨(R u93 Z1293 93),Z6451,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2315 109),(R Z7616 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3456,Z4691⟩⟩,⟨⟨⟨(R u72 Z275 72),Z5110,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1499 93),Z6948,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2557 113),(R Z7734 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3737⟩,⟨⟨(R Z719 u80 80),(R Z5610 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z7250 u108 108),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u56 Z2846 56),(R (R Z7829 u64 64) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R (R Z4088 u76 76) u102 102)⟩,⟨⟨Z1111,(R Z6144 u108 108),Z1111,Z1111⟩,⟨Z2150,Z7531,Z2150,Z2150⟩,(R u109 (R u93 Z3147 93) 109),Z4414⟩,⟨⟨Z1347,(R Z6492 u64 64),Z1347,Z1347⟩,⟨(R u45 Z2333 45),Z7646,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3505,(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u72 Z395 72),(R Z5163 u102 102),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u93 Z1533 93),Z7003,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2613 113),(R Z7752 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3799⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z5710 u100 100),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1829,Z7320,Z1829,Z1829⟩,Z2965,Z4131⟩,⟨⟨Z1158,Z6260,Z1158,Z1158⟩,⟨(R Z2188 u108 108),(R Z7549 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3234 u47 47) u64 64),(R Z4520 u102 102)⟩,⟨⟨Z1394,Z6548,Z1394,Z1394⟩,⟨Z2435,Z7662,Z2435,Z2435⟩,Z3564,(R (R Z4970 u76 76) u102 102)⟩⟩,⟨⟨⟨Z504,(R Z5476 u102 102),Z504,Z504⟩,⟨(R u93 Z1580 93),Z7128,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2734,(R Z7776 u108 108),Z2734,Z2734⟩,Z3866⟩,⟨⟨(R Z934 u66 66),(R (R Z5756 u100 100) u102 102),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1949,(R Z7363 u108 108),Z1949,Z1949⟩,(R Z3021 u60 60),Z4170⟩,⟨⟨(R u84 Z1228 84),Z6384,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2240 u108 108),Z7583,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 Z3303 124),(R Z4566 u100 100)⟩,⟨⟨(R (R Z1437 u20 20) u60 60),(R Z6600 u64 64),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u49 Z2505 49),Z7688,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632,(R Z5000 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z5040 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1485 93),Z6668,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2528 49),(R Z7713 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3707⟩,⟨⟨Z575,Z5566,Z575,Z575⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7207,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u39 Z2807 39),Z7803,(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R Z4064 u76 76)⟩,⟨⟨(R u29 Z1044 29),Z6066,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2084 45),Z7507,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3085 124),Z4352⟩,⟨⟨Z1309,Z6458,Z1309,Z1309⟩,⟨(R u109 Z2319 109),(R Z7631 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3465,Z4707⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z5133,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨(R u29 Z1504 29),Z6972,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2577 49),Z7738,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3756⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z5645,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u39 Z1782 39),Z7259,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u56 Z2853 56),(R Z7836 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z4099 u76 76)⟩,⟨⟨Z1128,Z6154,Z1128,Z1128⟩,⟨Z2158,Z7537,Z2158,Z2158⟩,(R Z3179 u64 64),Z4451⟩,⟨⟨Z1356,(R Z6508 u108 108),Z1356,Z1356⟩,⟨(R u45 Z2337 45),Z7650,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3530,(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5185,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1552,(R Z7017 u108 108),Z1552,Z1552⟩,⟨(R u113 Z2617 113),(R Z7758 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3826⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5716 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1840 u4 4),(R Z7336 u108 108),(R Z1840 u4 4),(R Z1840 u4 4)⟩,(R u124 Z2975 124),Z4136⟩,⟨⟨Z1181,Z6350,Z1181,Z1181⟩,⟨Z2198,Z7559,Z2198,Z2198⟩,Z3258,Z4531⟩,⟨⟨Z1407,(R Z6566 u64 64),Z1407,Z1407⟩,⟨Z2469,(R Z7669 u108 108),Z2469,Z2469⟩,Z3581,(R Z4977 u76 76)⟩⟩,⟨⟨⟨(R (R Z511 u66 66) u76 76),Z5501,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R u93 Z1592 93),(R Z7138 u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u56 Z2750 56),(R Z7780 u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3875⟩,⟨⟨(R Z960 u20 20),(R Z5781 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u39 Z1987 39),(R Z7378 u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3026 124),Z4186⟩,⟨⟨(R u84 (R u72 Z1233 72) 84),Z6408,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨Z2249,(R Z7590 u108 108),Z2249,Z2249⟩,Z3318,(R Z4602 u102 102)⟩,⟨⟨(R u84 Z1441 84),Z6610,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u113 Z2509 113),Z7692,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3641,(R Z5005 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19977 ok19977)
