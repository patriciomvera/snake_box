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
private def s39324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 1153049058962374692) (lf 57349)) (node (lf 810742502000967812) (lf 1008905283517022260) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592313) (lf 7896125292435443646508) (lf 4362592313) (lf 4362592313)) (node (lf 1827031) (lf 1130538760896692312) (lf 1827031) (lf 1827031))) (node (node (lf 1140924421) (lf 3424567) (lf 8560181070686570725444) (lf 1140924421)) (node (lf 61026049777679) (lf 139646433132611) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259970569) (lf 8265042163909842763828) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 8560181037701221892104) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140973577) (lf 3195235) (lf 1140973577) (lf 1140973577)) (node (lf 101716973740181) (lf 7379562399781945344016) (lf 101716973740181) (lf 101716973740181)) (node (lf 130856783528078) (lf 9371864833728054919240) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735787) (lf 1153011674090078222) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1677910025) (lf 963849490866397200) (lf 1677910025) (lf 1677910025)) (node (lf 466997) (lf 9371765728147973521432) (lf 466997) (lf 466997)) (node (lf 53332287348821) (lf 137998642053140) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 9002983967960930648086) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597579) (lf 3195149) (lf 1153022670817132582) (lf 1597579)) (node (lf 2617548809) (lf 918841539252813888) (lf 2617548809) (lf 2617548809)) (node (lf 1630403) (lf 7896017207143898185774) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 6051171642093026263048) (lf 843877) (lf 843877))) (node (node (lf 900803497552822404) (lf 3178821) (lf 1153055658179723332) (lf 900803497552822404)) (node (lf 131403384971431) (lf 6420151563962208682000) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595131529) (lf 9371954894725486215220) (lf 128106595131529) (lf 128106595131529)) (node (lf 860233) (lf 1153055654153191432) (lf 860233) (lf 860233))) (node (node (lf 10134659219) (lf 3309943) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 8855355968876922372112) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716473473078755344) (lf 8855401037858544992332) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129722695761) (lf 9003074035555431710734) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119307280507029) (lf 864774695835664408) (lf 119307280507029) (lf 119307280507029)) (node (lf 499763) (lf 8265060162915189489688) (lf 499763) (lf 499763)) (node (lf 103971162662587912732344344) (lf 1130504672680280102) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986913385) (lf 8560036937906308562980) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11074084997) (lf 3490079) (lf 7305793459875714990136) (lf 11074084997)) (node (lf 7181017131) (lf 1144021520621748288) (lf 7181017131) (lf 7181017131)) (node (lf 8412634141899923931268) (lf 7896107279136445759534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 6789140484234552836104) (lf 1990851) (lf 1990851))) (node (node (lf 9887797105876965343236) (lf 3391821) (lf 1099005860212703312) (lf 9887797105876965343236)) (node (lf 131953073684624) (lf 7527046280379342618640) (lf 131953073684624) (lf 131953073684624)) (node (lf 44535388921925) (lf 1008906378532257846) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234301610) (lf 9076536751577721241612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268876947) (lf 3383707) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669491) (lf 7379472332187444281368) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 1130494775062216712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837160) (lf 140747421122580) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14765162636) (lf 810742495423397932) (lf 14765162636) (lf 14765162636)) (node (lf 1126004373065187498) (lf 783720898799976492) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1558297154291384394) (lf 1130533261190987832) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 2056435) (lf 7969876235535350530084) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617434119) (lf 3375405) (lf 8707836081472738623544) (lf 2617434119)) (node (lf 11068532865973856010252) (lf 963882476215304259) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1646665) (lf 9372026949020989390894) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 7305739390291907379208) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154255887) (lf 3424599) (lf 9003074085033454960744) (lf 3154255887)) (node (lf 1482805) (lf 7084360451406527102992) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 8855355995265201438784) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152620) (lf 9076861010750892507148) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 100615582834823) (lf 878300893047848976) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 9371729699350954491928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 1130511268005314572) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852433461) (lf 1153011674626949142) (lf 7852433461) (lf 7852433461))) (node (node (lf 6510092305) (lf 1080971124496269356) (lf 6510092305) (lf 6510092305)) (node (lf 4362592303) (lf 8264961094718503436332) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 1130533262130511942) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106302) (lf 1044925280483409956) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 1153051257985663012) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 864791194952532022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 1008900880974118956) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338137) (lf 1130537662458789992) (lf 6510338137) (lf 6510338137))) (node (node (lf 4899151881) (lf 3359035) (lf 1062957271447371844) (lf 4899151881)) (node (lf 11142328850567594852366) (lf 1144031961552699459) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57730333745161) (lf 7896125296833490157620) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 1044909887320621064) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361882121) (lf 3457381) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447589) (lf 8265006115321614434320) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418185) (lf 1144024264971288648) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735727) (lf 9002758783581515202574) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 48929945346057) (lf 1008885487811190800) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543129) (lf 7896071238244798824472) (lf 4362543129) (lf 4362543129)) (node (lf 6510288983) (lf 140754333892628) (lf 6510288983) (lf 6510288983)) (node (lf 69826975031351) (lf 1153049058022850582) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1089541) (lf 3162383) (lf 140748629082150) (lf 1089541)) (node (lf 7046750217) (lf 963875884313002048) (lf 7046750217) (lf 7046750217)) (node (lf 46734412161093) (lf 7379517380278345973806) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1152999579059339272) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3293509) (lf 8560262136579375169606) (lf 1006739467)) (node (lf 12953444525) (lf 7379382255796850196496) (lf 12953444525) (lf 12953444525)) (node (lf 1044945627757707400) (lf 864791189650931766) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108541542600) (lf 6051207673089068548108) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 1080943082922999824) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 9372026965513663807564) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662138960) (lf 6789077440436839301140) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 101715094446217) (lf 83568521404440) (lf 101715094446217) (lf 101715094446217)) (node (lf 417835) (lf 1008889885857841176) (lf 417835) (lf 417835)) (node (lf 123709622395033) (lf 1130522264866586662) (lf 123709622395033) (lf 123709622395033)) (node (lf 7986815033) (lf 1153012775078117412) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13221601413) (lf 3293473) (lf 9002893914660080746552) (lf 13221601413)) (node (lf 15772000427) (lf 963880282359513160) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504451858498) (lf 918829987132964910) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315726437) (lf 8707601867903835865096) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787531) (lf 3178833) (lf 140753326932048) (lf 112709673787531)) (node (lf 1466419) (lf 8855211853688846254096) (lf 1466419) (lf 1466419)) (node (lf 59928820162629) (lf 8855446061760190873654) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194637) (lf 828739302619283468) (lf 7584194637) (lf 7584194637))) (node (node (lf 12147957909) (lf 3506559) (lf 12147957909) (lf 12147957909)) (node (lf 101717107859607) (lf 8264916047727113371672) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 137997836746760) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 1153051256911921172) (lf 16577896691) (lf 16577896691))) (node (node (lf 188431) (lf 864785690951942188) (lf 188431) (lf 188431)) (node (lf 532541) (lf 9371729710346070769708) (lf 532541) (lf 532541)) (node (lf 2056413) (lf 1130512371275055172) (lf 2056413) (lf 2056413)) (node (lf 208914994659388) (lf 9002893903664964468772) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 10134560903) (lf 3359023) (lf 9003056044246666379320) (lf 10134560903)) (node (lf 95119232770189) (lf 1080976071694614604) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 8855256909476329340980) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 8707691939896383438856) (lf 16443547845) (lf 16443547845))) (node (node (lf 96216999387275) (lf 3391835) (lf 1153055660595642472) (lf 96216999387275)) (node (lf 64324987412517) (lf 7896017190651223769104) (lf 64324987412517) (lf 64324987412517)) (node (lf 990904631520952460) (lf 1080969471202066496) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080994217999302828) (lf 1153003977508569102) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 118209782145159) (lf 864770297789153296) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 810731501447970840) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 1130533258238197772) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443654372) (lf 7231952421693516349462) (lf 16443654372) (lf 16443654372))) (node (node (lf 319523) (lf 1008901984982138926) (lf 319523) (lf 319523)) (node (lf 516151) (lf 864785692092792876) (lf 516151) (lf 516151)) (node (lf 1843421) (lf 140754334302278) (lf 1843421) (lf 1843421)) (node (lf 141304358904033) (lf 1107975676206120996) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1153056755543883812) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1080963977066709046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17248559293) (lf 8855401020266358947884) (lf 17248559293) (lf 17248559293)) (node (lf 141302345490649) (lf 1130538762238869612) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 110511187370119) (lf 3522875) (lf 8707836088069808390212) (lf 110511187370119)) (node (lf 16040452267) (lf 1080987068958376032) (lf 16040452267) (lf 16040452267)) (node (lf 119310502125765) (lf 963869282075836468) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 8707908112678497615880) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724190736521) (lf 3285391) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 900799095949033488) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418129) (lf 8855446071655795523656) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718439) (lf 8707691943194918322190) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759285257) (lf 1080971122617221136) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 7527172385566955733016) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332425) (lf 1130494776941264932) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323415) (lf 1153052356557783062) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 8707908129171172032550) (lf 4630585349)) (node (lf 7046897673) (lf 1008911880586788928) (lf 7046897673) (lf 7046897673)) (node (lf 97926090784102505085681668) (lf 9371765740242601426990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 8707529810309797806088) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3227975) (lf 9003074066341757288518) (lf 13624254603)) (node (lf 16174817455) (lf 8264825971336519286800) (lf 16174817455) (lf 16174817455)) (node (lf 7181279307) (lf 9371810780636921724982) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 7231862344203410636812) (lf 7449976939) (lf 7449976939))) (node (node (lf 46730922074131) (lf 3375485) (lf 46730922074131) (lf 46730922074131)) (node (lf 93694038668630720082395158) (lf 9371909838938003128336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309182611) (lf 1144037459110920276) (lf 16309182611) (lf 16309182611)) (node (lf 16175194349) (lf 7231862348601457147924) (lf 16175194349) (lf 16175194349))) (node (node (lf 828746454143238280) (lf 1008889885857701912) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 8855401009271242670104) (lf 1548459) (lf 1548459)) (node (lf 1008925627905540248) (lf 1130537658029604902) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852466233) (lf 7969822192339821985828) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1105927) (lf 3211559) (lf 8707755016679445807160) (lf 1105927)) (node (lf 24741897609229) (lf 1080973869248479299) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736550504384708614) (lf 1008901980485746734) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693637) (lf 6789149491433807593480) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743109) (lf 3342673) (lf 9003056061838852423768) (lf 95117487743109)) (node (lf 7717969971) (lf 7379481334988652527632) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114947140) (lf 900825484228100160) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 7969876222341210996748) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 734170311808974864) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 6715398552731947221016) (lf 135801968418983) (lf 135801968418983)) (node (lf 52232775721031) (lf 1130534357481406472) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577880243) (lf 7305649325995941199894) (lf 16577880243) (lf 16577880243))) (node (node (lf 532505) (lf 918841537910636588) (lf 532505) (lf 532505)) (node (lf 12953559221) (lf 810742496564248620) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 1130533261996294212) (lf 1728715) (lf 1728715)) (node (lf 1720444884563640382) (lf 7969885242734605287460) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 11208351879) (lf 3326259) (lf 9003074058645175894072) (lf 11208351879)) (node (lf 12684992653) (lf 1144026463994478659) (lf 12684992653) (lf 12684992653)) (node (lf 57730333745223) (lf 864790090139303988) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 7305793433487435923464) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745239183) (lf 3318163) (lf 1153055660864077932) (lf 11745239183)) (node (lf 64324987297813) (lf 7084369458605781860368) (lf 64324987297813) (lf 64324987297813)) (node (lf 1062970472097415308) (lf 9371909865326282195008) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826572574823) (lf 7305649321597894688782) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7896026202252887867526) (lf 900827137522073616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543159) (lf 9371756720948718764056) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 1130494775464869902) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706416615604) (lf 9002839852772854530070) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1368227) (lf 864790095440904244) (lf 1368227) (lf 1368227)) (node (lf 1040447) (lf 9371810775139363586092) (lf 1040447) (lf 1040447)) (node (lf 8523620447) (lf 138004682096720) (lf 8523620447) (lf 8523620447)) (node (lf 141304291786976) (lf 8781623046772594769956) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 8560118003799113007142) (lf 1335431)) (node (lf 1035923583015338118) (lf 900825483422752832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 581699) (lf 7084360467899201519662) (lf 581699) (lf 581699)) (node (lf 1153045214564942040) (lf 140754334695542) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110511187435657) (lf 3440961) (lf 1153049061109858372) (lf 110511187435657)) (node (lf 12819226767) (lf 1144037463741677664) (lf 12819226767) (lf 12819226767)) (node (lf 119310502125705) (lf 8265105214304626065460) (lf 119310502125705) (lf 119310502125705)) (node (lf 860261) (lf 9003074032256896827400) (lf 860261) (lf 860261))) (node (node (lf 79724123619464) (lf 3408241) (lf 79724123619464) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 9371846788543219826704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192721) (lf 1008918473160163404) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 8560262105793049591822) (lf 1974385) (lf 1974385))) (node (node (lf 5973155865) (lf 774708756306296856) (lf 5973155865) (lf 5973155865)) (node (lf 101717040857240) (lf 8855337958876459368472) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973385241) (lf 1130533259848810532) (lf 5973385241) (lf 5973385241)) (node (lf 1144050111280365750) (lf 7231871364596804927524) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 1153051258119880742) (lf 4630683653)) (node (lf 1333122668064718856) (lf 1080969471201927232) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 125907840344261) (lf 7896071250339426730030) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 8707538817509052563464) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3408201) (lf 1062968266563715152) (lf 1155085)) (node (lf 16174653585) (lf 6641602564839673528336) (lf 16174653585) (lf 16174653585)) (node (lf 13758980235) (lf 9371846809433940754486) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 8560027917512914272268) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182836929063844724740) (lf 3473789) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407757334) (lf 6420241640352802766872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610181) (lf 9372026971011221946454) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419347177) (lf 8560027921910960783380) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 972878684850651272) (lf 1144003925751349272) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056383) (lf 9372026936926361485336) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 1130512370469748792) (lf 761931) (lf 761931)) (node (lf 1693418338862694456) (lf 9076626836764408348708) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4764803079) (lf 3375401) (lf 1062950674377605176) (lf 4764803079)) (node (lf 11068532865973856059428) (lf 112161125466188) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15503909063) (lf 8855401021365870575662) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076773038304034852) (lf 8707610875103090622472) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 13758472325) (lf 3473749) (lf 1153051261475323992) (lf 13758472325)) (node (lf 16308936883) (lf 8264925050528321617936) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939107644646129676) (lf 9371846814931498893376) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 8707836057283482812428) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5838921751) (lf 783715955024183312) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 783709903683698712) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 1130481581190922252) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679221) (lf 8707601875600417259542) (lf 7852679221) (lf 7852679221))) (node (node (lf 794689) (lf 1008900880973979692) (lf 794689) (lf 794689)) (node (lf 1548469) (lf 7084369473998944649260) (lf 1548469) (lf 1548469)) (node (lf 1810525) (lf 140754334285892) (lf 1810525) (lf 1810525)) (node (lf 141304358953199) (lf 9002902910864219226148) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13356032135) (lf 3473717) (lf 9076897063737167347768) (lf 13356032135)) (node (lf 130303739076749) (lf 123151745450051) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874309) (lf 9371810779537410097204) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 9002893888271801679880) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187857) (lf 3473761) (lf 1187857) (lf 1187857)) (node (lf 93091568007182266614972436) (lf 7896026197850478526480) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16040648847) (lf 918844280784126024) (lf 16040648847) (lf 16040648847)) (node (lf 69826438291503) (lf 8707601871202370748430) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1677910037) (lf 89619862028304) (lf 1677910037) (lf 1677910037)) (node (lf 3825655833) (lf 819738700702728216) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 1130531059349127182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986896983) (lf 1153030366324899862) (lf 7986896983) (lf 7986896983))) (node (node (lf 3557138469) (lf 98966985932852) (lf 3557138469) (lf 3557138469)) (node (lf 12819292335) (lf 8265042159511796252716) (lf 12819292335) (lf 12819292335)) (node (lf 1040479) (lf 1130531064315183192) (lf 1040479) (lf 1040479)) (node (lf 1157564758318907584) (lf 8707908128071660404772) (lf 1157564758318907584) (lf 1157564758318907584)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 8781713118765142343716) (lf 90117)) (node (lf 1026919682631049378) (lf 1008905279020490804) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362575929) (lf 8265060173910305767468) (lf 4362575929) (lf 4362575929)) (node (lf 17114587351) (lf 140754334449752) (lf 17114587351) (lf 17114587351))) (node (node (lf 1677860873) (lf 3473719) (lf 1153030369411907652) (lf 1677860873)) (node (lf 11142112669538808283150) (lf 1008923970718318659) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57730333810761) (lf 8855337974269622157364) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 8707754990291166740488) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898505) (lf 3228003) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025331) (lf 7527136352371890192400) (lf 134702591025331) (lf 134702591025331)) (node (lf 130856783495310) (lf 963880277192114248) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194347) (lf 6789149494732342476814) (lf 16175194347) (lf 16175194347))) (node (node (lf 3825410071) (lf 963877532305375248) (lf 3825410071) (lf 3825410071)) (node (lf 3825639449) (lf 7379562404179991855128) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603593) (lf 1130522263658627092) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 9076770944255903072278) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335443) (lf 3244301) (lf 8707745999584586399782) (lf 1335443)) (node (lf 7046750245) (lf 105564055699520) (lf 7046750245) (lf 7046750245)) (node (lf 1663171) (lf 8264952088618760306734) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 6124958618387998687240) (lf 876645) (lf 876645))) (node (node (lf 900803498022609030) (lf 3195205) (lf 972886377069412422) (lf 900803498022609030)) (node (lf 131403384971407) (lf 6641512492847125954576) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906121) (lf 9372026952319524274228) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461640) (lf 6051171644292049518604) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 3375481) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 9371864802941729341456) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716473473078722576) (lf 9371909871923351961676) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992464) (lf 9076861011850404134926) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 101715094462601) (lf 878307490654584856) (lf 101715094462601) (lf 101715094462601)) (node (lf 499755) (lf 8855355973274968883224) (lf 499755) (lf 499755)) (node (lf 123709622509769) (lf 1130511269750145062) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986913369) (lf 8707610890496253411364) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 13221568645) (lf 3211553) (lf 882806687403638840) (lf 13221568645)) (node (lf 7181033515) (lf 918844280247222307) (lf 7181033515) (lf 7181033515)) (node (lf 1026930679425286276) (lf 8265042160611307880494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 738665111048454152) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017446539126980612) (lf 3440973) (lf 140753058463824) (lf 81000834017446539126980612)) (node (lf 1080969475363537040) (lf 774698306382430224) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 44535388921869) (lf 1080963973643927606) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1153011673955860492) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190675) (lf 3408255) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091751) (lf 7527046284777389129752) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 1130504670667014152) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 1153049057888632852) (lf 1990771) (lf 1990771))) (node (node (lf 14765490324) (lf 878300894926897196) (lf 14765490324) (lf 14765490324)) (node (lf 1548349) (lf 7895990184446622285868) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 1130534360702631992) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 8560172045895129923620) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764917767) (lf 3391789) (lf 9002983986652628320312) (lf 4764917767)) (node (lf 11611234469) (lf 1008918477656555596) (lf 11611234469) (lf 11611234469)) (node (lf 44535120453701) (lf 7527091336166825705524) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 828737103596027912) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154239499) (lf 3490135) (lf 9076861061328427384936) (lf 3154239499)) (node (lf 31339638579237) (lf 7379508356586416799760) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886822541) (lf 9371864829330008408128) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 1153051256375050252) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118207768879239) (lf 819744752043212816) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 7084360455804573614104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 1130512367516958732) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852564565) (lf 7969741119849947774998) (lf 7852564565) (lf 7852564565))) (node (node (lf 1297089473536000016) (lf 1144021519279570988) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 532543) (lf 8855256905078282829868) (lf 532543) (lf 532543)) (node (lf 761941) (lf 1130534361642156102) (lf 761941) (lf 761941)) (node (lf 9445881521099733975230) (lf 1062939679261327396) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1153052357497307172) (lf 1106053)) (node (lf 1368103) (lf 918834384642531382) (lf 1368103) (lf 1368103)) (node (lf 17248559295) (lf 1080958476085788716) (lf 17248559295) (lf 17248559295)) (node (lf 6510338129) (lf 1130538761970434152) (lf 6510338129) (lf 6510338129))) (node (node (lf 79791760533807327459983364) (lf 3391803) (lf 1098986069003206724) (lf 79791760533807327459983364)) (node (lf 11142328850567594819598) (lf 1080987063388209187) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 99135754527527676485877828) (lf 8265060178308352278580) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 140746615816200) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957261) (lf 3359083) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 8855301925681393827856) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535388905489) (lf 8265105225299742343240) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194287) (lf 1153012773601722382) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677893641) (lf 1008913528579162128) (lf 1677893641) (lf 1677893641)) (node (lf 466969) (lf 8265006119719660945432) (lf 466969) (lf 466969)) (node (lf 53332287348761) (lf 1130531059885998102) (lf 53332287348761) (lf 53332287348761)) (node (lf 113039213249465437307715638) (lf 9003074039953478221846) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 872488965) (lf 3244303) (lf 8560262118987189125158) (lf 872488965)) (node (lf 3825508361) (lf 963875879145463872) (lf 3825508361) (lf 3825508361)) (node (lf 55531042086981) (lf 7896026214343152943150) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 6789068426640514777096) (lf 1925349) (lf 1925349))) (node (node (lf 2885804043) (lf 3342661) (lf 1153040265150922822) (lf 2885804043)) (node (lf 11745468561) (lf 7526956208386795044880) (lf 11745468561) (lf 11745468561)) (node (lf 1044953874296258696) (lf 7896071254737473241142) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131957033582792) (lf 1153003977374351372) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 14161436819) (lf 3539321) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508503) (lf 1143993478645710864) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704933395) (lf 1008923970718318676) (lf 5704933395) (lf 5704933395)) (node (lf 1657386792527921232) (lf 675621313334919188) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 119307280490633) (lf 963853888912908312) (lf 119307280490633) (lf 119307280490633)) (node (lf 1414164371881738282) (lf 1080947480969510936) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 123159866687688) (lf 1130531060959739942) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986683961) (lf 7231952429390097743908) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 1153029269094957112) (lf 11074183301)) (node (lf 11745452171) (lf 963880277192015939) (lf 11745452171) (lf 11745452171)) (node (lf 12027664485213765386246) (lf 7896125293534955274286) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852597349) (lf 8781388844198808289288) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988683) (lf 3211601) (lf 140753863868496) (lf 11610988683)) (node (lf 3691421747) (lf 9371720687753653223440) (lf 3691421747) (lf 3691421747)) (node (lf 44535388872717) (lf 9371954895824997842998) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 8560117989505461846028) (lf 7584194605) (lf 7584194605))) (node (node (lf 99516071190661) (lf 3539327) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669479) (lf 8855211858086892765208) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 1130522262853320712) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 6125057705276382412822) (lf 16443662547) (lf 16443662547))) (node (node (lf 778255) (lf 878307491996762156) (lf 778255) (lf 778255)) (node (lf 4094074925) (lf 7084360466799689891884) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 138001863278660) (lf 1827027) (lf 1827027)) (node (lf 208914457788476) (lf 9076680879959936892964) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 11208302727) (lf 3408175) (lf 9076843020541638803512) (lf 11208302727)) (node (lf 12684992677) (lf 1080976068271767619) (lf 12684992677) (lf 12684992677)) (node (lf 48933703852103) (lf 9371765743541136310324) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 8781478916191355863048) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956875) (lf 3440987) (lf 1153056760107286632) (lf 9731956875)) (node (lf 31339638464533) (lf 8264952072126085890064) (lf 31339638464533) (lf 31339638464533)) (node (lf 1062962225558880396) (lf 1144019866924777536) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 6125057700878335901710) (lf 1957999) (lf 1957999))) (node (node (lf 819738705199775878) (lf 878307490117713936) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3825655861) (lf 7896017195049270280216) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1130534357749841932) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706416615604) (lf 828744800177422358) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 352291) (lf 1008913530592428078) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 7896071249239915102252) (lf 8523341879) (lf 8523341879)) (node (lf 1810637) (lf 138003205521488) (lf 1810637) (lf 1810637)) (node (lf 141304358904001) (lf 140748494864420) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 7231952430489609371686) (lf 1597573)) (node (lf 100617059360903) (lf 1144014371850010678) (lf 100617059360903) (lf 100617059360903)) (node (lf 17248559289) (lf 8855446056262632734764) (lf 17248559289) (lf 17248559289)) (node (lf 141302345474265) (lf 140754334613612) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 84122371432581) (lf 3350935) (lf 1153040265016705092) (lf 84122371432581)) (node (lf 12819226791) (lf 1144037459110920227) (lf 12819226791) (lf 12819226791)) (node (lf 128106595147973) (lf 1008905279020630068) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 8781695088973470040072) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956877) (lf 3309935) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 7896107262643771342864) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192777) (lf 9371954905720602493000) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 9002839848374808018958) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945329673) (lf 1144003925214478352) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288703129) (lf 900803493995544600) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288981) (lf 1130504672546062372) (lf 6510288981) (lf 6510288981)) (node (lf 140204310323383) (lf 1153055655092715542) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 9003056034351061729318) (lf 1409392645)) (node (lf 1333096278577676296) (lf 1008911876090257472) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 97926681079912863791333380) (lf 7379562416274619760686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1153002877594271752) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3260743) (lf 9076861042636729712710) (lf 11476787339)) (node (lf 16174669969) (lf 8855121781696298680336) (lf 16174669969) (lf 16174669969)) (node (lf 5167996939) (lf 7527172402059630149686) (lf 5167996939) (lf 5167996939)) (node (lf 7449960491) (lf 7305649320498383061004) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801122323) (lf 3391869) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123407855654) (lf 8855446040869469945872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1089988771729391762) (lf 1144046255204073556) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303419363561) (lf 7305649324896429572116) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 972861642219094152) (lf 1008913529116033048) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056381) (lf 9371909843336049639448) (lf 2056381) (lf 2056381)) (node (lf 123159866572952) (lf 1130538757541249062) (lf 123159866572952) (lf 123159866572952)) (node (lf 7047159865) (lf 8560118002699601379364) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1006706695) (lf 3227943) (lf 9002902921859335503928) (lf 1006706695)) (node (lf 59926403964965) (lf 1080973874818842696) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430052551) (lf 1080959575597416494) (lf 14430052551) (lf 14430052551)) (node (lf 7852564549) (lf 747672310303211528) (lf 7852564549) (lf 7852564549))) (node (node (lf 11611021453) (lf 3375445) (lf 1153049062452035672) (lf 11611021453)) (node (lf 92487031301390908245950482) (lf 7527055287578597376016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344237589254090412032012) (lf 7896107289032050409536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 972854491232206860) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3691192343) (lf 878285499884830736) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418967) (lf 7084333434206809341976) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 1130537656016338952) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 738672807629848598) (lf 16309182643) (lf 16309182643))) (node (node (lf 794649) (lf 94563637682220) (lf 794649) (lf 794649)) (node (lf 12953559213) (lf 8264952087519248678956) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 1130534361507938372) (lf 2056403) (lf 2056403)) (node (lf 1720444884563509310) (lf 8560181053094384680996) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13355835527) (lf 3375413) (lf 9076861034940148318264) (lf 13355835527)) (node (lf 15906349229) (lf 1144026468625399884) (lf 15906349229) (lf 15906349229)) (node (lf 48933166964745) (lf 7896071253637961613364) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 882780299124572168) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 3375457) (lf 1153056760375722092) (lf 11745222795)) (node (lf 93089501971846011145191444) (lf 7379517363785671557136) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040681671) (lf 8855446067257749012544) (lf 16040681671) (lf 16040681671)) (node (lf 62129856897071) (lf 738668409583337486) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 963870386017198214) (lf 918823943845543952) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362543159) (lf 7084369463003828371480) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 1130504671069667342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443539636) (lf 9076626829067826954262) (lf 16443539636) (lf 16443539636))) (node (node (lf 1400995) (lf 864790088998453300) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 7527172396562072010796) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 138005084799056) (lf 794719) (lf 794719)) (node (lf 141304291786944) (lf 9002983975657512042532) (lf 141304291786944) (lf 141304291786944))))) (node (node (node (node (lf 1597575) (lf 3260681) (lf 8707691956389057855526) (lf 1597575)) (node (lf 1035927981061849222) (lf 900827140743299136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 7379508373079091216430) (lf 614467) (lf 614467)) (node (lf 140752589668572) (lf 6051162634893771505672) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 684626317392527492) (lf 3473729) (lf 9003074065242245660740) (lf 684626317392527492)) (node (lf 16040583343) (lf 1144046257687216240) (lf 16040583343) (lf 16040583343)) (node (lf 128106595147913) (lf 8855401024664405458996) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584161865) (lf 9076861008551869251592) (lf 7584161865) (lf 7584161865))) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 918813494458548240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078755400) (lf 1080976068271833164) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 8707836058382994440206) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 48932092846089) (lf 774702703288090648) (lf 48932092846089) (lf 48932092846089)) (node (lf 105565532897432) (lf 9371846792941266337816) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288969) (lf 1130534359360454692) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280234678) (lf 7305658340891777351716) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4630814725) (lf 3408159) (lf 1153052357631524902) (lf 4630814725)) (node (lf 1333122668064702472) (lf 1080971125838446656) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 112713432342661) (lf 8265006131814288850990) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 8781325793804024987656) (lf 1990891) (lf 1990891))) (node (node (lf 24740152582155) (lf 3424585) (lf 140751984590928) (lf 24740152582155)) (node (lf 16174817425) (lf 6715389541134645952528) (lf 16174817425) (lf 16174817425)) (node (lf 1925323) (lf 918834385179476022) (lf 1925323) (lf 1925323)) (node (lf 16040943819) (lf 8707601870102859120652) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981044251920580612) (lf 3506557) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730988573316399126) (lf 6641602569237720039448) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972254741) (lf 9372026976508780085344) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177961) (lf 828743700665794580) (lf 16175177961) (lf 16175177961))) (node (node (lf 12684796045) (lf 1143997876692082712) (lf 12684796045) (lf 12684796045)) (node (lf 1466539) (lf 7084333445201925619756) (lf 1466539) (lf 1466539)) (node (lf 778323) (lf 138001057972280) (lf 778323) (lf 778323)) (node (lf 1693418338057388088) (lf 1153022670682914852) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1543626759) (lf 3408169) (lf 1098979471933440056) (lf 1543626759)) (node (lf 11068532857727317475340) (lf 112155823800387) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430036103) (lf 9371909855430677545006) (lf 14430036103) (lf 14430036103)) (node (lf 15906709733) (lf 9002758780282980319240) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758734477) (lf 3490133) (lf 9076897081329353392216) (lf 13758734477)) (node (lf 12282388627) (lf 8855220860888101011472) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114897932) (lf 918839882737614912) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 9002983962463372509196) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84023517546404981246148614) (lf 878297594512916496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 7895990173451506008088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 1130484879725854732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958549) (lf 8781388851895389683734) (lf 958549) (lf 958549))) (node (node (lf 4362280977) (lf 1008913530458210348) (lf 4362280977) (lf 4362280977)) (node (lf 1548461) (lf 7379517379178834346028) (lf 1548461) (lf 1548461)) (node (lf 6510321749) (lf 138001997496390) (lf 6510321749) (lf 6510321749)) (node (lf 141304358887647) (lf 9076689887159191650340) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 7305658333200028598407) (lf 3522869) (lf 1153055657374416952) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 123158389325908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120437257) (lf 7527172400960118521908) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1153029265873731592) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 3490145) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025196665124454420) (lf 8264961079325340647440) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130856783528134) (lf 7896125307828606435400) (lf 130856783528134) (lf 130856783528134)) (node (lf 13503584177088541573222) (lf 8781388847497343172622) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13745439023113) (lf 79170474893328) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 7896026202248525037592) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061472918) (lf 1130533258372415502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 140747555340310) (lf 8523800679) (lf 8523800679))) (node (node (lf 6778363941) (lf 98961684193332) (lf 6778363941) (lf 6778363941)) (node (lf 17114325175) (lf 8855337969871575646252) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 1130533263338471512) (lf 15101321431) (lf 15101321431)) (node (lf 141303352131776) (lf 8781695104366632828964) (lf 141303352131776) (lf 141303352131776)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 9003074047650059616292) (lf 155653)) (node (lf 1026915284114751620) (lf 1008913530995081268) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702584) (lf 8855355984270085161004) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2089183) (lf 1130533264412213352) (lf 2089183) (lf 2089183))) (node (node (lf 40133852274697) (lf 3506487) (lf 972885277557784644) (lf 40133852274697)) (node (lf 11142328850567594852390) (lf 1008923977362178134) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933703852041) (lf 9371846808334429126708) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 1153030365385375752) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957263) (lf 3309923) (lf 5435957263) (lf 5435957263)) (node (lf 99517816152213) (lf 864770298930003984) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978770662473870) (lf 1008916274136907848) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194343) (lf 8560036925811680657422) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972893719) (lf 1008885487810928656) (lf 5972893719) (lf 5972893719)) (node (lf 4362543129) (lf 7527136356769936703512) (lf 4362543129) (lf 4362543129)) (node (lf 5973401685) (lf 1130531059751780372) (lf 5973401685) (lf 5973401685)) (node (lf 69826975260759) (lf 1153040261929697302) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1597587) (lf 3260685) (lf 1153029267886997542) (lf 1597587)) (node (lf 3825524745) (lf 105558753960000) (lf 3825524745) (lf 3825524745)) (node (lf 1728707) (lf 8855247898978539700270) (lf 1728707) (lf 1728707)) (node (lf 827459) (lf 6789041405042750504968) (lf 827459) (lf 827459))) (node (node (lf 900803498022609028) (lf 3227973) (lf 1044943972181082182) (lf 900803498022609028)) (node (lf 131403384938639) (lf 6715299469142098378768) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296258756) (lf 7379562420672666271798) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 131957033582820) (lf 6789041407241773760524) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14161191059) (lf 3408249) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 963849490866536464) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461164236816) (lf 8855446073854818779212) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1657386792662171752) (lf 1153051256509267982) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 119307280507017) (lf 918823944382414872) (lf 119307280507017) (lf 119307280507017)) (node (lf 516147) (lf 9371864807339775852568) (lf 516147) (lf 516147)) (node (lf 123709622509721) (lf 1130512369261789222) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986913337) (lf 9002758795676143108132) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 10000375941) (lf 3244321) (lf 8560172056890246201400) (lf 10000375941)) (node (lf 11745468587) (lf 918844280247222339) (lf 11745468587) (lf 11745468587)) (node (lf 1026932878448541828) (lf 8855337970971087274030) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 7969732104954111623176) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731940491) (lf 3457357) (lf 1099008059235991632) (lf 9731940491)) (node (lf 131954281660560) (lf 7895981161854204739600) (lf 131954281660560) (lf 131954281660560)) (node (lf 59928551710789) (lf 8265105215404137693238) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712141) (lf 8707610877302113878028) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12147925139) (lf 3441023) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 774702704428941336) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 1130511267736879112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 9003074038853966594068) (lf 7986913395) (lf 7986913395))) (node (node (lf 14765490316) (lf 819749694678155308) (lf 14765490316) (lf 14765490316)) (node (lf 4362575925) (lf 8264925065921484406828) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 1130537659237564472) (lf 1810643) (lf 1810643)) (node (lf 208914994790492) (lf 8707745998485074772004) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 4765048839) (lf 3440941) (lf 9076770962947600744504) (lf 4765048839)) (node (lf 11611234445) (lf 1008918473160097859) (lf 11611234445) (lf 11611234445)) (node (lf 48933166964805) (lf 819754093865517108) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 7969822176946659196936) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154239495) (lf 3277145) (lf 1153051262549065832) (lf 3154239495)) (node (lf 64325255864371) (lf 7527082309176361648144) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306960629901) (lf 963875879145603136) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218401956012) (lf 6051198666989325418510) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118209782161559) (lf 878301992559493136) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 7379508360984463310872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 137998105182220) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564533) (lf 9002758787979561713686) (lf 7852564533) (lf 7852564533))) (node (node (lf 1335331) (lf 819750800632234030) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 7379562415175108132908) (lf 8523358271) (lf 8523358271)) (node (lf 761933) (lf 1130537660177088582) (lf 761933) (lf 761933)) (node (lf 9445881521099197104318) (lf 1071946878650286116) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 9076897052742051069988) (lf 1138821)) (node (lf 3691372583) (lf 1008906378532118582) (lf 3691372583) (lf 3691372583)) (node (lf 12953559225) (lf 1144008871808499756) (lf 12953559225) (lf 12953559225)) (node (lf 6510288977) (lf 140754334580840) (lf 6510288977) (lf 6510288977))) (node (node (lf 84122371432583) (lf 3440955) (lf 140750642348100) (lf 84122371432583)) (node (lf 11745452199) (lf 1080987066810892384) (lf 11745452199) (lf 11745452199)) (node (lf 99135164195684672269221896) (lf 8855355988668131672116) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 8560262102494514708488) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957257) (lf 3244397) (lf 5435957257) (lf 5435957257)) (node (lf 134702859493557) (lf 9371810759746200797200) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192781) (lf 8855401035659521736776) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718443) (lf 828740402130911246) (lf 17114718443) (lf 17114718443))) (node (node (lf 3825410069) (lf 1080953530431176720) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719541) (lf 8855301930079440338968) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401673) (lf 1130538756467507222) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421719) (lf 9076861016248450646038) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1409359877) (lf 3260687) (lf 9002983976757023670310) (lf 1409359877)) (node (lf 7046897701) (lf 963877535526600768) (lf 7046897701) (lf 7046897701)) (node (lf 46734412128261) (lf 8264961095818015064110) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 666607517010395144) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3162439) (lf 9003056051943247773766) (lf 9597722763)) (node (lf 16174669997) (lf 684626313834856464) (lf 16174669997) (lf 16174669997)) (node (lf 1044953874296242312) (lf 8265006136212335362102) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 131957033566408) (lf 6125057699778824273932) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 945853788350218387) (lf 3187075) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65424633258023) (lf 8265105194513416765456) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309215443) (lf 1080981565829988436) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 1153003977911222292) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119309428007061) (lf 963877532842246168) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564861) (lf 1143997876692221976) (lf 1564861) (lf 1564861)) (node (lf 123159866687640) (lf 1130533259983028262) (lf 123159866687640) (lf 123159866687640)) (node (lf 7852597337) (lf 7305739405685070168100) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 891813886658396216) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 1008916280780783688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736542807803314182) (lf 8265060175009817395246) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047258181) (lf 9002749773083725561864) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758472331) (lf 3244369) (lf 140753998102608) (lf 13758472331)) (node (lf 7717953587) (lf 6641611572038928285712) (lf 7717953587) (lf 7717953587)) (node (lf 59928820162573) (lf 9372026953419035902006) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 8707691942095406694412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12147925125) (lf 105564055560256) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669463) (lf 9371720692151699734552) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 6789140491931134230550) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288081174635397134) (lf 900814488306475052) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 499765) (lf 7379508371979579588652) (lf 499765) (lf 499765)) (node (lf 1827019) (lf 1130522266879852612) (lf 1827019) (lf 1827019)) (node (lf 1711431637323710524) (lf 1153029267752779812) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 1153049060304551992) (lf 13355786375)) (node (lf 11611185293) (lf 1080976073842098252) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874311) (lf 7379562419573154644020) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 9002839845076273135624) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387271) (lf 3473755) (lf 9076870070726705397868) (lf 96216999387271)) (node (lf 64325255864357) (lf 8855247882485865283600) (lf 64325255864357) (lf 64325255864357)) (node (lf 1062970472097464460) (lf 8265105220901695832128) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574827) (lf 6789140487533087719438) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 963853893275631750) (lf 900809545336029200) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772813337) (lf 8264952076524132401176) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415255) (lf 1130538755796418572) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443654324) (lf 8707691947592964833302) (lf 16443654324) (lf 16443654324))) (node (node (lf 417827) (lf 1144009973803499566) (lf 417827) (lf 417827)) (node (lf 516143) (lf 8265006130714777223212) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 138004279394384) (lf 1826911) (lf 1826911)) (node (lf 141304358772929) (lf 8560262117887677497380) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 828753596270444582) (lf 1138823)) (node (lf 819750800901554310) (lf 900825483422728227) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1153027620231151800) (lf 9371954890327439704108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942040) (lf 1130538762775740532) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110510650499205) (lf 3375425) (lf 8781695121958818873412) (lf 110510650499205)) (node (lf 11745419407) (lf 1144037461594194016) (lf 11745419407) (lf 11745419407)) (node (lf 110514274869385) (lf 1080962874132299828) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 9003056017858387312648) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956873) (lf 3342703) (lf 9731956873) (lf 9731956873)) (node (lf 103915996881045) (lf 8265042144118633463824) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750363153) (lf 9372026963314640552008) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718383) (lf 1153022669206519822) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410057) (lf 1143993478645571600) (lf 3825410057) (lf 3825410057)) (node (lf 864792845495992472) (lf 7896107267041817853976) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287332377) (lf 137999715794980) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310192311) (lf 1153056754604359702) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483134469) (lf 3162391) (lf 1153049059096592422) (lf 2483134469)) (node (lf 1333122668064718884) (lf 1008913531800387648) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 97926681115941660810297348) (lf 7527136368864564609070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 6789077433839769534472) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3293511) (lf 1153051260267364422) (lf 13624270987)) (node (lf 12953428113) (lf 9371630615761105649680) (lf 12953428113) (lf 12953428113)) (node (lf 1679563) (lf 8265042165009354391606) (lf 1679563) (lf 1679563)) (node (lf 13355938164705535279146) (lf 738667310071709708) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 9371954874934276915216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972369477) (lf 8855446079352376918102) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194345) (lf 738671708118220820) (lf 16175194345) (lf 16175194345))) (node (node (lf 972878684850667668) (lf 1080953530968047640) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564851) (lf 8855446045267516456984) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 140754334040102) (lf 778333) (lf 778333)) (node (lf 1693418338862825560) (lf 8707691955289546227748) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 1153030368606601272) (lf 1543577607)) (node (lf 59926403915789) (lf 1144024264971190339) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503794375) (lf 1144009971320127534) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 7969741112153366380552) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758505101) (lf 3391829) (lf 9003074076237361938520) (lf 13758505101)) (node (lf 12282405043) (lf 783705505637187600) (lf 12282405043) (lf 12282405043)) (node (lf 100344827885064449117683724) (lf 8265042170506912530496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873101) (lf 1062926485121794060) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5838675991) (lf 774708755769425936) (lf 5838675991) (lf 5838675991)) (node (lf 105015642742935) (lf 7379481339386699038744) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 1130538755527983112) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 7969732112650693017622) (lf 2007157) (lf 2007157))) (node (node (lf 532497) (lf 963864884029186092) (lf 532497) (lf 532497)) (node (lf 1581245) (lf 8855247897879028072492) (lf 1581245) (lf 1581245)) (node (lf 2056395) (lf 1130537660042870852) (lf 2056395) (lf 2056395)) (node (lf 1720444884026638398) (lf 8707755005684329529380) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 11208417415) (lf 3391797) (lf 1153051259327840312) (lf 11208417415)) (node (lf 15906218125) (lf 117653516222531) (lf 15906218125) (lf 15906218125)) (node (lf 57729259986953) (lf 8265006135112823734324) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 7969876220142187741192) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222791) (lf 3408225) (lf 1153056760912593012) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 7527091316375616405520) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13624729743) (lf 9371954901322555981888) (lf 13624729743) (lf 13624729743)) (node (lf 69826572574767) (lf 7969732108252646506510) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870385950048390) (lf 918813493921603600) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655833) (lf 7379517368183718068248) (lf 3825655833) (lf 3825655833)) (node (lf 8191327264458147414166) (lf 1130511268139532302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 1153022669743390742) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 878307492533633076) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 900814489111822380) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 138005219033168) (lf 8523604055) (lf 8523604055)) (node (lf 141304291655872) (lf 9076770951952484466724) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 1204363) (lf 3326217) (lf 9002839861568947552294) (lf 1204363)) (node (lf 8486322024707295297670) (lf 918839888039215168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 7527082325669036064814) (lf 680003) (lf 680003)) (node (lf 140752589668568) (lf 6789032397843495747592) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 7379382255801213173892) (lf 3522881) (lf 9076861041537218084932) (lf 7379382255801213173892)) (node (lf 16040452239) (lf 1144046255204073539) (lf 16040452239) (lf 16040452239)) (node (lf 128107668906181) (lf 9371909858729212428340) (lf 128107668906181) (lf 128107668906181)) (node (lf 925801) (lf 1153051256106614792) (lf 925801) (lf 925801))) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 7896125277042280857616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396644407632368042000) (lf 1144026463994544204) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856946257) (lf 8707908115977032499214) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84122774184073) (lf 783715955561054232) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532881048) (lf 918817892505059352) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288921) (lf 1130537657895387172) (lf 6510288921) (lf 6510288921)) (node (lf 1112522164304265398) (lf 747687703466000420) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 1153055656166457382) (lf 9463472261)) (node (lf 1400875) (lf 1144019869408149568) (lf 1400875) (lf 1400875)) (node (lf 1026932878649893058) (lf 7527172397661583638574) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925315) (lf 1153003977105915912) (lf 1925315) (lf 1925315))) (node (node (lf 42334217707533) (lf 3457353) (lf 1062977062656868432) (lf 42334217707533)) (node (lf 105564794618000) (lf 7084324422609508073488) (lf 105564794618000) (lf 105564794618000)) (node (lf 1663115) (lf 8265060179407863906358) (lf 1663115) (lf 1663115)) (node (lf 16040943787) (lf 8781388846397831544844) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840614172431630340) (lf 3539325) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 6715389545532692463640) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610133) (lf 1130480481410842632) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248952557) (lf 7969822183543728963604) (lf 17248952557) (lf 17248952557))) (node (node (lf 14832279693) (lf 783720897659125804) (lf 14832279693) (lf 14832279693)) (node (lf 2056371) (lf 7379481350381815316524) (lf 2056371) (lf 2056371)) (node (lf 778315) (lf 1130522266074546232) (lf 778315) (lf 778315)) (node (lf 1693417238545760312) (lf 7305793448880598712356) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 2617368583) (lf 3424553) (lf 140749837041720) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 112163272949836) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15503777927) (lf 8855446057362144362542) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 1153012773199069192) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046280383705464964) (lf 3359063) (lf 1153055659521900632) (lf 7527046280383705464964)) (node (lf 16308953267) (lf 9371729694952907980816) (lf 16308953267) (lf 16308953267)) (node (lf 112713566560397) (lf 7896125303430559924288) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 1153049057351761932) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615582834835) (lf 810737552788455440) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 8264925054926368129048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 1130494775330652172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 958517) (lf 9002749780780306956310) (lf 958517) (lf 958517))) (node (node (lf 6509764625) (lf 1080958479508570156) (lf 6509764625) (lf 6509764625)) (node (lf 1564735) (lf 7527091331768779194412) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1130522267014070342) (lf 6510321741) (lf 6510321741)) (node (lf 141304358887615) (lf 1153030367264423972) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1122313) (lf 3359031) (lf 891820483728162884) (lf 1122313)) (node (lf 1433647) (lf 131952334995540) (lf 1433647) (lf 1433647)) (node (lf 57730333745221) (lf 900818887158333492) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 891787498379329544) (lf 7986798663) (lf 7986798663))) (node (node (lf 1140973581) (lf 3514795) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593222676) (lf 8855256889685120040976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122059348295822) (lf 8265060189303468556360) (lf 122059348295822) (lf 122059348295822)) (node (lf 110621361578709332567834670) (lf 9002749776382260445198) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 31337759301653) (lf 107212048072720) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543157) (lf 8264961083723387158552) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 1130534357884059662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 8560262110191096102934) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894341157) (lf 107214463991860) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 9371846803936382615596) (lf 17114325167) (lf 17114325167)) (node (lf 1843423) (lf 1130534362850115672) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 9003056033251550101540) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286739) (lf 3326211) (lf 9076861023945032040484) (lf 286739)) (node (lf 1026919682161262724) (lf 1080962877555081268) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575609) (lf 9371864818334892130348) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 1130534363923857512) (lf 1843297) (lf 1843297))) (node (node (lf 4899086345) (lf 3522871) (lf 1044942872669454404) (lf 4899086345)) (node (lf 11142328842320922066958) (lf 1080981569252753494) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 57729796874249) (lf 918833285667848244) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 972852292208951304) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140957193) (lf 3342691) (lf 1140957193) (lf 1140957193)) (node (lf 134702322573461) (lf 7896071233846752313360) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395977) (lf 1080973869248577608) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734831) (lf 8707610878401625505806) (lf 17114734831) (lf 17114734831))) (node (node (lf 31337759301641) (lf 1008895936393117712) (lf 31337759301641) (lf 31337759301641)) (node (lf 532537) (lf 864774696976515096) (lf 532537) (lf 532537)) (node (lf 48934106603545) (lf 1130537656821645332) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975260727) (lf 8707908120375079010326) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 1062940778772955174) (lf 7158066364012550996100)) (node (lf 7046897703) (lf 107215269298240) (lf 7046897703) (lf 7046897703)) (node (lf 1613893) (lf 9371756733043346669614) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 8559928836122088685576) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3260741) (lf 140750776565830) (lf 1138699)) (node (lf 8781505959233624260750) (lf 7084234350616960499728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 972888033719779464) (lf 7527136373262611120182) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080992019110461640) (lf 6051198665889813790732) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1008885487811330064) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 9371954907919625748556) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171728) (lf 6051207677487115059220) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 119309428007063) (lf 918817891968114712) (lf 119309428007063) (lf 119309428007063)) (node (lf 516139) (lf 963853888913047576) (lf 516139) (lf 516139)) (node (lf 119311441666201) (lf 137999850012710) (lf 119311441666201) (lf 119311441666201)) (node (lf 7986815065) (lf 9076545771971115532324) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 11074117765) (lf 3277089) (lf 8707746009480191049784) (lf 11074117765)) (node (lf 11611234443) (lf 109956800512067) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 9371846805035894243374) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 8560027915313891016712) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 3490125) (lf 1108015258624950352) (lf 95117487743115)) (node (lf 131954281644176) (lf 8264916043329066860560) (lf 131954281644176) (lf 131954281644176)) (node (lf 51132727140421) (lf 8855401025763917086774) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742765) (lf 1153012773467504652) (lf 7315742765) (lf 7315742765))) (node (node (lf 10268876933) (lf 3473791) (lf 10268876933) (lf 10268876933)) (node (lf 135802505339063) (lf 7895981166252251250712) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974708232082422267924) (lf 1130512367248523272) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986896947) (lf 9076861015148939018260) (lf 7986896947) (lf 7986896947))) (node (node (lf 120958896734348) (lf 864785697394393132) (lf 120958896734348) (lf 120958896734348)) (node (lf 4362575917) (lf 8855220876281263800364) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 140754334187576) (lf 1810635) (lf 1810635)) (node (lf 208914994790460) (lf 8781532974780047196196) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 8707908139066776682552) (lf 9597689991)) (node (lf 15906218155) (lf 1008918479804039244) (lf 15906218155) (lf 15906218155)) (node (lf 57729259987013) (lf 8264961099116549947444) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 8560117987306438590472) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448974183116652550) (lf 3359067) (lf 1153052362060709992) (lf 9961448974183116652550)) (node (lf 29140480991253) (lf 810727103401459728) (lf 29140480991253) (lf 29140480991253)) (node (lf 1062970472097464516) (lf 1008911876090396736) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 6051207674188580175886) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782145171) (lf 864780748316999696) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 7527082313574408159256) (lf 1515577) (lf 1515577)) (node (lf 135804653084887) (lf 1130531059214909452) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852433461) (lf 1153012774138593302) (lf 7852433461) (lf 7852433461))) (node (node (lf 303139) (lf 864786796906020910) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 7527136367765052981292) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 1130538759688732742) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 1098968476817162276) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1153055656032239652) (lf 1204357)) (node (lf 6912598055) (lf 1008913531129298998) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728441) (lf 8265105209906579554348) (lf 141300197728441) (lf 141300197728441)) (node (lf 12986944728738600517712) (lf 1130537662727225452) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499207) (lf 3473723) (lf 8560262135479863541828) (lf 110510650499207)) (node (lf 11745452175) (lf 1080987063388209219) (lf 11745452175) (lf 11745452175)) (node (lf 99135754527527676485861384) (lf 9371864822732938641460) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 1153040260990173192) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389073414974177288) (lf 3309933) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973625493) (lf 7527172381168909221904) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 9371909869724328706120) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 8560117990604973473806) (lf 16040943791) (lf 16040943791))) (node (node (lf 5972893717) (lf 1080943082922860560) (lf 5972893717) (lf 5972893717)) (node (lf 101717107974297) (lf 9371810764144247308312) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973401625) (lf 140754333909014) (lf 5973401625) (lf 5973401625)) (node (lf 140204310421687) (lf 1153051257046138902) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483101701) (lf 3457297) (lf 1153040263003439142) (lf 2483101701)) (node (lf 7046733833) (lf 1008911876090232867) (lf 7046733833) (lf 7046733833)) (node (lf 97926681115943860034904130) (lf 8855256906177794457646) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 7969660047360073564168) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3211591) (lf 1153049061244076102) (lf 11476770955)) (node (lf 12953444497) (lf 7895891089861657165840) (lf 12953444497) (lf 12953444497)) (node (lf 1663051) (lf 8855301946572114755638) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 6789140486433576091660) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 8855401004873196158992) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 1080987063388209236) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 6789140490831622602772) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 119309428007049) (lf 1008895936929988632) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548467) (lf 8265105198911463276568) (lf 1548467) (lf 1548467)) (node (lf 119311374549144) (lf 1130534359494672422) (lf 119311374549144) (lf 119311374549144)) (node (lf 7852597305) (lf 828752496758816804) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 8560181064089500958776) (lf 13221798021)) (node (lf 1417261) (lf 1080973872671359048) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 8855355985369596788782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 1153011673687425032) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731940485) (lf 3260753) (lf 8707908156658962727000) (lf 9731940485)) (node (lf 3691405331) (lf 7084333429808762830864) (lf 3691405331) (lf 3691405331)) (node (lf 59928551661581) (lf 7527172407557188288576) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693613) (lf 1153022669072302092) (lf 7315693613) (lf 7315693613))) (node (node (lf 810731505810817156) (lf 684626310546522128) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 100617327796375) (lf 6641611576436974796824) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 1130533257969762312) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 7231862349700968775702) (lf 16577880275) (lf 16577880275))) (node (node (lf 204817) (lf 918828892922937388) (lf 204817) (lf 204817)) (node (lf 499757) (lf 7527082324569524437036) (lf 499757) (lf 499757)) (node (lf 2056415) (lf 1130531062973005892) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 891802891542118436) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3195187) (lf 8781713129760258621496) (lf 10134610055)) (node (lf 15906218149) (lf 1144026466477916236) (lf 15906218149) (lf 15906218149)) (node (lf 44535120453641) (lf 7527136372163099492404) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 1153022668803866632) (lf 1892455) (lf 1892455))) (node (node (lf 9731956871) (lf 3490139) (lf 9076897092324469669996) (lf 9731956871)) (node (lf 64325255864341) (lf 9371756716550672252944) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854107422429315212) (lf 8855401031261475225664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929839) (lf 7231862345302922264590) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 963870386017198226) (lf 900799095143686160) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3825655861) (lf 8855247886883911794712) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 140754333827084) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706416615604) (lf 8781478923887937257494) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1351843) (lf 819754099167117364) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 8855301941074556616748) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 138004547862608) (lf 6510338135) (lf 6510338135)) (node (lf 141303419248833) (lf 8707836070477622345764) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 7969822193439333613606) (lf 1204359)) (node (lf 1035927981531652258) (lf 900825489529700416) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 565315) (lf 9372026947921477763116) (lf 565315) (lf 565315)) (node (lf 123709958095064) (lf 140754334679156) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 110511187370117) (lf 3408193) (lf 9003056050843736145988) (lf 110511187370117)) (node (lf 16040452263) (lf 1144037459110920259) (lf 16040452263) (lf 16040452263)) (node (lf 128107668906183) (lf 1144013269855010868) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 1153049057083326472) (lf 1908841) (lf 1908841))) (node (node (lf 9731940489) (lf 3375473) (lf 9731940489) (lf 9731940489)) (node (lf 134702322458773) (lf 8855337954478412857360) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843385361) (lf 963882476215369804) (lf 62127843385361) (lf 62127843385361)) (node (lf 9372026984762366017710) (lf 8707745986390446866446) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5972893705) (lf 1144021517400522768) (lf 5972893705) (lf 5972893705)) (node (lf 105565532897460) (lf 8265042148516679974936) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973385289) (lf 1130531060825522212) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280365782) (lf 6789149506826970382372) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 9076861025044543668262) (lf 4630618117)) (node (lf 10920940896786177097736) (lf 1080969474624847936) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 97926681115943859833552900) (lf 864786791604420654) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 675614716265152520) (lf 1892547) (lf 1892547))) (node (node (lf 909820592747806859) (lf 3342663) (lf 1044953867785797712) (lf 909820592747806859)) (node (lf 16174817453) (lf 6420241635954756255760) (lf 16174817453) (lf 16174817453)) (node (lf 15772262603) (lf 8855337975369133785142) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 7969732107153134878732) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801122309) (lf 3441021) (lf 46732801122309) (lf 46732801122309)) (node (lf 93696104703966975552176150) (lf 9372026932528314974224) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 46734814781461) (lf 9371954913417183887446) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248952559) (lf 7969732111551181389844) (lf 17248952559) (lf 17248952559))) (node (node (lf 972878684850667656) (lf 1080947480969371672) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564843) (lf 9371954879332323426328) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 1130511270958104632) (lf 761939) (lf 761939)) (node (lf 1693418338862825528) (lf 9002839860469435924516) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 1044936275599687736) (lf 2617319431)) (node (lf 11068316684945203691532) (lf 112155823800355) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13490512007) (lf 8265105211006091182126) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 8560036922513145774088) (lf 6778560549) (lf 6778560549))) (node (node (lf 11610988677) (lf 3424597) (lf 9076861052532334362712) (lf 11610988677)) (node (lf 12148170899) (lf 7895990169053459496976) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 8855337980866691924032) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 140746884251660) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5838659591) (lf 878296495001272336) (lf 5838659591) (lf 5838659591)) (node (lf 135802505322663) (lf 7527055291976643887128) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 140754333794312) (lf 65426915254295) (lf 65426915254295)) (node (lf 958579) (lf 8560027923010472411158) (lf 958579) (lf 958579))) (node (node (lf 794641) (lf 1008900885470511148) (lf 794641) (lf 794641)) (node (lf 12685058221) (lf 9371756731943835041836) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967398977738) (lf 1130538759554515012) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 14093884494345342271550) (lf 8781541981979301953572) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 1153052358839484472) (lf 13355901063)) (node (lf 103915460010125) (lf 123156241842260) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933703852101) (lf 8855301945472603127860) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 8560172030501967134728) (lf 7986864231) (lf 7986864231))) (node (node (lf 783705509597364358) (lf 3440993) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 819734302656217104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14966907023) (lf 9372026958916594040896) (lf 14966907023) (lf 14966907023)) (node (lf 69826438324271) (lf 8560027918612425900046) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1253401) (lf 918841536031588368) (lf 1253401) (lf 1253401)) (node (lf 466999) (lf 7527091320773662916632) (lf 466999) (lf 466999)) (node (lf 9076798002144061571222) (lf 137998239399950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800691) (lf 1153029266813255702) (lf 8523800691) (lf 8523800691))) (node (node (lf 1351717) (lf 918833290969448500) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 7896107278036934131756) (lf 17114341567) (lf 17114341567)) (node (lf 778327) (lf 17181925456) (lf 778327) (lf 778327)) (node (lf 1157564758318907584) (lf 1153040262869221412) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1335435) (lf 3178765) (lf 9076626837863919976486) (lf 1335435)) (node (lf 3825524773) (lf 918839882200670272) (lf 3825524773) (lf 3825524773)) (node (lf 1614019) (lf 810743596075876398) (lf 1614019) (lf 1614019)) (node (lf 140752589652184) (lf 1152998479547695112) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 900799099506311300) (lf 3547567) (lf 1153051260133146692) (lf 900799099506311300)) (node (lf 96218744414351) (lf 6346364587667236257808) (lf 96218744414351) (lf 96218744414351)) (node (lf 119310502109321) (lf 8855446060660679245876) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161865) (lf 1153052355618258952) (lf 7584161865) (lf 7584161865))) (node (node (lf 3422740499) (lf 3252619) (lf 3422740499) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 8265060158517142978576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716465226405969936) (lf 8265105227498765598796) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856913489) (lf 1153049057485979662) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715094462613) (lf 864780748853870616) (lf 101715094462613) (lf 101715094462613)) (node (lf 516157) (lf 7896125281440327368728) (lf 516157) (lf 516157)) (node (lf 5973286937) (lf 140754334023716) (lf 5973286937) (lf 5973286937)) (node (lf 1144050110474928310) (lf 7969741127546529169444) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 10000343173) (lf 3473695) (lf 1153056755678101542) (lf 10000343173)) (node (lf 3154485291) (lf 1144019866924638272) (lf 3154485291) (lf 3154485291)) (node (lf 918844288368394372) (lf 900815588623450158) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925283) (lf 6125057697579801018376) (lf 1925283) (lf 1925283))) (node (node (lf 9887652990688889487364) (lf 3375437) (lf 1071984262045827152) (lf 9887652990688889487364)) (node (lf 131954281660588) (lf 7379472327789397770256) (lf 131954281660588) (lf 131954281660588)) (node (lf 1679437) (lf 8855355989767643299894) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 9002749775282748817420) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981059645284720644) (lf 3359103) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107957911) (lf 7084324427007554584600) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 1130481580922486792) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952553) (lf 8707691946493453205524) (lf 17248952553) (lf 17248952553))) (node (node (lf 12617678988) (lf 810742501865848876) (lf 12617678988) (lf 12617678988)) (node (lf 2056363) (lf 7527055302971760164908) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 1130531062167699512) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 882795692287361060) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764852231) (lf 3457321) (lf 8560262128882793775160) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 963882481382768716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466154191170060422) (lf 9371954891426951331886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 7231952413996934955016) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3408215) (lf 1153056759033544792) (lf 1171471)) (node (lf 8929043885775664726162) (lf 6715425569931664982032) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871693) (lf 8265060184905422045248) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152652) (lf 9003074034455920082956) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 118207768879251) (lf 810727102260609040) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 8855220865286147522584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 1130504670935449612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564565) (lf 9076536757075279380502) (lf 7852564565) (lf 7852564565))) (node (node (lf 6510092313) (lf 1080958476085649452) (lf 6510092313) (lf 6510092313)) (node (lf 4362592311) (lf 819749695819005996) (lf 4362592311) (lf 4362592311)) (node (lf 794717) (lf 1130531063107223622) (lf 794717) (lf 794717)) (node (lf 9445881521099734106334) (lf 972867685371740196) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1140924423) (lf 3408183) (lf 7969885260326791331908) (lf 1140924423)) (node (lf 61026049810471) (lf 131948912214083) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933166948361) (lf 7896107282434980642868) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 7969885227341442498568) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361898509) (lf 3162467) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740197) (lf 9371765723749927010320) (lf 101716973740197) (lf 101716973740197)) (node (lf 130855441318030) (lf 8855355999663247949896) (lf 130855441318030) (lf 130855441318030)) (node (lf 13503521126143666995246) (lf 9076536752677232869390) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 48929945346069) (lf 963849490866135056) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825639449) (lf 8855256894083166552088) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 140754333843470) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 8707836062781040951318) (lf 8523800631) (lf 8523800631))) (node (node (lf 88255274414894044026257412) (lf 963869282075697204) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 918828887621337132) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 1130537661385048152) (lf 17114603743) (lf 17114603743)) (node (lf 3187075) (lf 9076843009546522525732) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p39324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c94fc49d08854a762a6879ca5371ac47f25299903a224c45b91f2a52f106433e8553089d4a5614b9192a52707247795291835e0292947c32507354a3693f8e4302023bcc03882291f394a2e138826507814a268be8fe6a50f457c457528585023f928ebc21123ae215a941c893116d4a06189814ea4ff019c779806903923d4a93ec4131fd549ee3cd879d0d16136a93cc4330fff1ffc45052778c761c5a93ac34d1fd149ce14c9214a4e307a433a8626a4df1b8431d8768a4db105c32985390869475e44988b721b515ee210849523ad15e62bc85cb0af549ae29d8434a4d3105c03184670ab2499e92c9265a4b6056a931c5b308a616b2930c66923b1444e20f9112a4bf1ecc3d68faf06263f9a92ec02f00563ad292dd2451165496633e8559089d495e0d2925580d202821b1c69100da117a1b0c361076a0d8a929c03d0222484a928c65d0d51493e02d80a90011214e429924d923e20aa925c56b08bd4926005816ca48f190c31a829500e20862922c911106d0c8e25180a4863f0c8c1d7831ea48718042298572a48317ec30b515d80f2457291fc5fd0c3548f630287070fbd45ae1fe916aa4770f241e78bcaa47317242e183fb0fc505ce01e809b002a03720b7c173002e05ba91bc37b246548d60f78047040148ce1c5838716c51dce25a84fc8edb1dcc316876c8dd3007406691168dcb1ba431586e4a463179405e85b90da248be12e922d9272219e48e8866816b140c27d80b501ed48ae3368208a4531d24334876aa44f0d1c1a083c0a44b073c0ea8b8c933f073c0ea899ea4470fe41ad5221824205b2093c1270781487e314921d8c561c5a90dc1cf03ae2d7290cc5cf09f9443e8878288a42f04840a75215815a03da909c0ad01b948463df87f48f3f1d243b7479b8f3618d43cf520f839e2d22906c2cb23930eac8e4893089c7138c222520b839e075c5da52098bce46ca30fc5c30b8e13ea30ec61f0b861872903c5e9236548164a588918756227c4485203866a2514440c929110148063c191ff8efa2e028fec68b0fb21e628fdc1d7039e07545c551f987ea1c5a8fbc1f3048e009a3ffc7ff115a436a8fac0190c8947ce34090db8832113283cc02b006a393221ec41f08790a6e14d87dd0e2d419683c87af0f5a419283cd0790f66436a8f8c1a9073947be20c8065089d47b616a83c0a3d717f427e51e98eba1d6c573484b9096479e4978816a3cb22ac46451e3915a24b440a493f927e250446951e1890e11b46a351df8a82477649b88d79252235a8edc71501ee13f28ecc41f093e475e0218442a3ab1d4c1e051d38c8a1f043a785d68e5f198c39786df23a343ec37051cf8d061a928e6c74d0ed1472e49687fca3932504444484d83ce21340ff51c787c21012493c9370f7220364068926a38b0f243e351c38bbe1f128e0c4170865112620c8448915724b44564809901222aa794c18b0302065479451bf80ce01b427e51bd955e056455251bb879a1f1a8dcc4170c9a11e421951b7831e14ec5d451b584ce0f028d9c5fd0c2d46b63df86030f2a1f8a2dcc3cf0da21f2a26dc5ff2359135626a85b909b546c62ed85910c1d46be2f286c9220d46b63df87ed23570fdc3f251a9a2aa20f28d3c4bb0f86181438687e5076e1b028d2c1ef008219ac1888206814b029400580a2a34701a405151a1809a10fa401c009100620028cfd0ff11e546761fe87e6a337197c21e519983e20d2410d519787f61f828cac56908bd464e0f8868904314646059829f01ed463e39f918d8cba1a928c5c6910e920d343ce518985ba0f028c3c2d506b9461609081708fcf1efc3f35183925e20c28c0c66d009e11028bfc8f1115145f63a4879ca2f714ec5c9517982460f02149c293051a0f02472c91111c945de2f39175896a13a28b9c1c70b920f0210ec7bf043a1a3c34987e6a2e31a4c10d516f83e208728b6c12102d543e62f490f8a2d71efc30287150fc945a60f886950439459e4528823923e208a8b2c8330279458e4539161922220ca486c91f121921ee3a487689023204443d515f925e228a8aec6950435456e486891f114923764a088dc90c724d44315159a20623d28abc8dd128224c2471c8fd11c5455640688e0a2a7238c47e8884a2a317ac8a7c3d50389213645488f1109943ee2f590faa29b189c87ed0fd11411f863df87e0a2971d741e687c8a2931adc370514792361c9a499c877125224da356c6290f311aae35586290d59202e49986cb1016246439551458e52246e49f8941122d203e407891aa28743fc498514187760a9a89fc0d9038944f60f981f50781049e0938026a2770df4642513983660c040db4813902621f419a5137a23e101243ac93510e944d621184250bad44ce4b8896d004d44c63a4876ca25f16142948544a25b14a42af512ba20a1caa894c6cb04b9449e36587caa24b0b54891c24507ae0f02890c37d0eba10143e3911fa206225a88ec3d9223705240e1511983aa2c5a88bc1c503820f640a7511585960cd2889c6690885213e496884ea223252c202889d9022227247fc7ff11fe189a887d10b0fa944360b081b6a217251c436c91d10d94426144891710d3250443451078e4e1f2c882c919220724d44994839928220e2880c949108323f442050ff928224fa87ec92d11fd43ee06d90f987b6071287bc4bb09f5) (ReplayFast.packedGroup 6 0x44e214dc0f925b109c694a8f9d044a3ebc03f80f900fa36547e781011de602b414d8fe925823d4c9658feb0e7e104c35592d3058e0b1425386370c72049e13882650532012409352d9a5a20b12965cfcf1fd24b047a981a7255e3f3c7f492c11ea61a0420c81e91b2a0c9419f83452516485413e828f04220f044288857081a24bc44982c7120222dc39d844f25963f8a960c681083207a41979259116a23c442a86fb842209f490a429b9f9e08947d7807d0d0a4b947f192c11fbe1bec969873f0e6a0a6c1589214853708947d7834d0d0a365490a829905364aaa969c6a50d56197c25352ab9b2a4a2c96e46fb8d0a1a0420c81e91ea64aac2aa844f115e22d449788f11202228c48992cd25621e647df86fb0cbe1a92960d2e51fc61a141128faf1b2a4aac960840d0826101c90a829d051e4b62960c2251f5e36549608397242a0a6496992dda5a20b1a96cc3c105371d443cc829b0f394b4e34282ad22461aac3a885a70f394aae6ca832506820d1c94592ab081a0f041479214a5571a14340841903d24aaa960c2251f5e0e6c192839d05aa1a0420c81e91b2a1a1497283471fc64a2c955c2bd058e09f4108885110ae24bc4498901116e2454966844f0df64aaa09ec2e106160c3479a8fe70a7e047409e52bb820e3ad2925c6870842125c92552b9852a464a94ad193052a13860808ef289bb138426e85d6a4bb14fc7f3519588421a1424b9194a36b3f94271c67921b50a6e30187e484e73f84139864705361a1c95a925d0d490a6e8da8fe905363e741128faf00ae191c310807d1f9e4a54961873b0c6a18dc35584e3252a1cec3558647093a3efc32992d8a53b0a3c13380b304994a563238fe30c9e3f9c96a91e78c6a1da28dac29b1f3a08947d780570c8e18943108d950d0a4b9435286a91fc61cfc39a864f0ca23f9c7df8749093a124c7ef8fcf25ba45f43cc854d0c0646ac2278397073622b41898177125a3cd440a802d01150a6e32381f10d12086c35286a9064a46d47f491e71f5e46647a9829b24bb3efc32892b91fc50a6e24e84931fbe0a6c7e751e7a5823f7c24b9294a36b1a240f8821b25ca0d2c7f18faf0ca24a5495a8fbe86af016494b435186a20d5c1e0427384e63f820c4c18900aa479a14dc1890cfa4b22139c29b0cb609cc34392ba84e70a6c9728fe90cb601f47e780590cfa4b0c31b86330d123e741128faf0e761aac13984e39fbe129c94b88b5115a23c44968855102a46d493e839b02ee022c01484e324b946d67ef81e9064a084413e927d057e09d492e92e684e708947d7827325c24a72139c73b0d5612747df92a103d23fa433e80590832196c6ca8325253a4b4c13e83f90422214442b892f1126228c45b843324b212fc7a986e3067e09cc8da52d3a5a63faa490c92f1202189a3c5c67d083249642ac88b50f1623c449052d382ee365420982bf073a09cc13382d507820d1496952e58cb61a14971c73b0d490a6e14d868725c63f7c9728fe925a21a9432e87a31fcd4b9695a8fbf00623f7c9728f9d00ae08947d792b1114624bc40b92e7832e022a972c68703e24b9410d52b58d0e124c95a52e59fbe0d2c1ac8faf1ea6066c02a92e50cbe19747df8fe723cf00c493691e701154b969548feaa5c70a6c96fc497258f4b44355429b9f9e016494a8faf258e3e7496f829aa5c305dc95752df9fc61a0c7f286b10d0a3fa431486350d0207a420c91f3115e24bc48086270e8a4b663b48fe6a57b0c4c3b7529d80b24a84967429b9fc60a6c7ef819700b24b649638f9d0d024b740f4805908324a74045802d1e6a4af422788af116a24bc478890112264b343cc86fb00621a9432f8fbe8df71f3c38c87351fca1ac437d529d8832205c40e892f1126240445b92cd253a113a96ec197064a01649648f53069a4b667f49297115a24b440a808b00623efc32f92d58d4a4b4639f8feaa593016420c8555089e22b4459892d1222205441b92c885374b440bb829b255f49f41cd429ba5a205dc95092c71f3a016496a92af0c5e18c4315865f0cba3efc96d8fe91fce1d147ce868103d210647f18433086a133c29f8eb51e6a0a6c31392d912010a6e7f18d950d623f9439a8feb008a0a6c209839d05aa0c2c1b283c1024202bc01352db91464b6649792d6a55f3f8c35287351fca1ac49638f9d25a24b547f4868103d2016420c92d7125e24043138745255e3f9c189818b1e694b5e45791f2a5ab0d34969c1811ea54b4695092c71f3a0164967d29901154b3631687430d4a4a6e313873525354b2e7f487351fca1ac43bc8626a58f016420c81f10d12466410d8f53064a0d2c7f492590ab222b4459892d1222205441b92c71fbe0624964c08b000a056a963c0592542060404552959f9e016420c82251f3a07c43448219252a0a5413e8fe51de619e422688ad116224b448f88151056039c001819501154b1632d86a4a587196c95d52c18f563fa295fc34b04354af62a685551ea646160cf9184a53f107c94f52bb8d4a4ae639c8feaa56f3fa43d192511fcd4ad632f86a8a563105c018843524da14ec9588fe706263cd2959c7350d55479e8f388a2a56300c49368fe70cba1e7a957c7430e8a3f9c956c65d0edd4aae2a68796a53f013494f52a98d121cfc35252a78d124662952c7d91fd54a8e0f8821aa54300a40188fbf083e)) (q (ReplayFast.packedGroup 6 0x75c41a8d0490a31a148be879d1fce18b435486a5093a1cec7df8fe30a7e194c96690fd08691bf6342868103d210646ca832507220e3c89c82c7057a1c6439a873b04fa3f947f182110d62214442b892f1126240445b8915089e1bf42a687cf22621e5c7f3864f259920d632f865d24ba3efa225c0750895188696584e284e700b4139808a83134b0c0c4444b81463d4a17cc62121b509ce40e8893116e10642254189831201d47ce8faf044a390a11bc5590656499a0c4cfaf1c863d4c1128f9d014701c4949407f8cbe19747df81891fcd001e7f0807f1c86001c07c80a30d0e126c1399251014a027c7f38177034606bc0d48043007a3d4c7ef8f351f7e3ad493a80bba2c64b6a051c00701f201fc7218fe11f9e106405d88350646028c04d8fdf0942003c014803f007a3efc79a8eb50a7608dc95382f91f3a0194340844f115e24bc4518431086a12fc26786471fc61cec35289138c661b7a11bc07f1c863f8400380bb01f220d404d803f1e6a028c2508fbf06463f7c7a9817f046d20d67f0807f1c86001c05d80f902ee068c0d78913013e128441a491380fe390c7f080070176068c0d7817701f2010c41ac2371f7d02ee07c8faf0176244c05140bb9f5e3f3c4898faf01763d4c0d28834817703e404f803f1e6a047401e8eb500863efc014806308321aac38c80fd1de61cec39a92b91fc63f947ce84cf0ca21ac40f4843311522284478892d121e1ff436980bb0011001e03f8e431fc245ec003529b83e24572429c85301cd45ee34384210936117c8bd924b0ae24adc7ef517b8d0e126c7a9827324a24ad43548fbf0c8e4a6c050803f007a3cd496f8fdf02fe45ea94dcfbf082e3f9c0bb81af03523f7c79a853900722c4421a88a7122220cc0e492db1de6044475a42739f5e1a1c24d86a90cba3f9c13987b11fbd09ce7f38faf232a09ca93ac029008649b47df4095807e026a003cfcf00fe390c7f092c3000e05dc93a8f53254e3e7494d84a309423f7c7df8095013600fc0c78f34812b1a040328177083202540c78f3502420be422788af125e228c08b8eb5006e49b49408fe6a53749d47a98177254e3e7435580a50d024b5c9555275a4ea128c0c28fdea4eb05dc050803f10f305e479a40079fc201fc72192c31f9e001c25184a11fbe3efc94d82370346026c01f8f350a762ab217cc54d0aa649d40b842379fbe01fc7218fcf08323d4c0318555046e1a0422788af125e20c417c809b005200fc43c8f3485f3155420c8063089e22bc497883103523cd408e803905f108de7e78fdf1ea615540318fe100fe390c20c8f9d046e07c4344821b03520c941a58f351fd20474933529b9fc201fc7218fcf2586001c2508fbf09463f7c08b8eb5006e4b749538f9d0d02045496b8fe50d061cd4352865d1fce4a6c93652dd9fc201fc7218fcf2586001c2508fbf022e3ad401b80950132128c7ef84191ea6018c2aa82370d02113c45788b3125e24444518831106e49b47f392db1e6a0c4c1cc832502b6046c0a752db806e21e608e82f98a7604ea11bcfcf1fbe3d4c2aa80631fc201fc1b384191f3a07c4344821b064a0d2c7f4857924b222cc11b87a31222217c7f38837123a056c43c811f023a0be479a831316d54a0e34081e9064a0d341088fe910ae4a0c94b529b9de6017c96d4007800e027c0518043007e06bc7df8f351fbe14ec5884007800e3d4c0d180a1008600fc01e92e4800f001c7ce868100ca4a6c75a92dd0142010c01f92e59f7e45ee79a92e122f63f7a970c1c10bd216ca96ec419035e06a40498fdf1e6a155408e8033089e22bc4978831027614f429d8fe71f7e1974221c41f08854a6e0889292800f1aac20c81f10d12466410d86a924a23d4c192834b0c8e196c7f380631fd23f8c3a2867d0ab2496445788b3125e2444480883702b6001c94d52d780ca045c08a8eb51de602a414090db2597039c92688b0a5873ebc48992c6a5831cfc958c65d252b1a1435252738ba217342b94913894620d67ef87b10f563f9c7f486ff8cba21ea312c8a3125e019496b42738f4a3fa2093c0390a76047421a815b114224b441a407f9fc209cc093807f0d0e4ad47df865125863f8a185c30b0739188e2b6834d02dd049e7e7805900fe03e403e8d95252a3e741128faf0202041c7798eb5015a244c3118fe925824ac47a986370c723fac39f84130d560b141638127094d188e7ef8fcf00b2191c31286210c46365434292e50d4a3f8c38c873f0e6a193c7f28fe70e921bfc7a9834d0f321e7430192730fc9244e1128faf1f9e01646ca89131fd24b047a981a725964aba96cc28f07814b2e90a83f9067e0a3c1e092bb881a0f641ce52b18c8e4b52489c64725611bfe2aa844f116a23c490a891304fa1bfa958c68525ca1aa47f1849d0ca23efa93ec30b06020f028a6c4b50a0101fe03f92ba84e31ac4369407f810203e494a8f9d03d208947d782710d0e4ad47df807f1fd219fc96f81011de6453493e92d8a29b3f7c7f4829d1fca4b5420b865d0cb63f9c7f1874524da1ac48a652ab8e6a3f9214dd163086901fe13892b51f7e4a547ce82251f5e01fc03e92e5232a3f8c7ef92b1115223c448288550536138289cc341068e4a2a14dd27d232a4ad47df84170d0e07a407c829b04fa0a6414e8fe50cf64b341088325072e0e6c3ce92ab0ae2) (q (ReplayFast.packedGroup 6 0x499c7f487a11fce06bc0f88d950692085410d839907361a3c1e8830307ea20ae1e0829f09fd028e05192ce8acf1ecc7ef40a39f5e001c7e780030146119c7df9261253d028e7d780070146089c7ce40a38006028c7a9800700d23ebc139927e89c3045c945817284e707c41ac917081473ebc79a8fcf000604740518fe9046e3e740358004846f089c00340058d260012051c419046d00160f88004805b17442be4003800e390c1188faf000601649428fce8007390c00382311f5e08a47ce800325063d4c0f880790d2a001610c82952525000e72180051fbe065c00280071f9e19cc20c8e4308ea159c2a6844f1162247c41588ad125a20541148f9d04623ebc016807500e24a342bc8ef301164b74001808184fa039a016c0071c8608a47ce81f104623ebc933857906924662002c02d1e6a001c72182291f3a08c47d781ad000a3d4c1a4807522d900167218181000e390c1148f9d0146001c7e786730832390c23a85670a9a113c4598911106e22c448f882b04523e740f8827300060014040815b064a085413e829501ce3bca139ce43000e3f3c339841908ea159c2a6844f115a24b440a82291f3a022c07c84e103e20a5410c868f106900b6721802d000e08a47ce81f104623ebc1398f53069201d410a82951de6062c7e780070ce6106472184750ace1534969844e8acf001c7218fcf08ea08a47ce81f104623ebc4d6834900ea461410a8f35052a46d40168ef3115a24b440a92df02ee159a96fc0071c8608a47ce82311f5e0d240b749ad800e390c1148f9d1ea6028c4d652dd83e20d2c3498216935b3d4c0038e4304523e741188faf24ce3fa44d692d58f4e3f7a4d6ce43030226b2964c4b509f54b0e0f8821b04320cf414949ad9c86001c1188faf04e63cd40d68fcf083211d41148f9d24ce3fa492c88b3122220dc2ac81f10d2e26b45ca84a9009a4b0c10c82150c520c94222815b0236009c374c5eb0dd14b0e0038e4304524b0c7ce4273800e390c7e782291f3a00b40bd92c900e23bcc13992d51fd109ce0038e4302f611d42ac928d04e54b560038e4308ea08a47ce81f104623ebc1a58693042e46d4969c8ad125a20542b352c99c8605ec08e80071f9e11d420c82291f3a07c41188faf24ce3fa492c85591166244441b815b064a4b2410d526783e2499a968c56b0b5d235649a88d4a4d7105c326926aa54b106495252cfa5423f7a966d2770f2d4b0e14a92c2a59714fc94ec41708691ae635c929ca3334664964c2150d1e0a5427f52c788260e6a961c29709fd4afe3ec8796a36b0a5c8da528da51a001a944c0070f5e4a2295ec007257719cc86d52b7a56e001a950d2a1000d4a0e0f89282a56f1e9c7f452ab81e6009a952c555089d4a863d98faea53f1ebc7f3528580ae4a140f88f9ca533156c470c5c111c224a4475528580ae01547ce8f5325070d248ae527f8f523fa293ac7490cd24af2933c693257d499638a919ca4bb06b42d7524b823a05fc0ad4889835222228ebc077249513de27b85d6a34f108403b857108bd44c639a86a6a1fb1cd427f4503896a175a27fc4ff0b9a140a7f0c0e7105324b44144623834e188a003c00708c24b1c7f049158356222601f80a090a3197c94f48358c0202d237ec7e9089717fc30d41898c0a44d2080c21900ff03c40524051928222241d540079fc2001c02880731de601b472180771ea61a1c96f8fdf25aa040403f4051800e49fc028407ba3b23efa028cfe1000e0624721844b1f3a3f3c37e807b106a01bc028800b002e062c79a92af064a0d1419f8851071a053a428c68103d2475c7798d9504fa0a047f28735058a0afc9458118906b01ec0378ef30dfa112c7ce8e430312014441a810110a222b449688151fbe390c7e7808b00623efc32f8feb08261cfc1cd91cf250a4a0a428cfdf1f9e4a5c2718fe91fca1a1439a92d2906b3f3c95092990acf0404045407b9c863d4c0c0844b1ea63f3c7ce868103d2062420c805100f63f7c2aa844f116a23c442a88351f9e1a047ef89151c8501ee2258f531f9e3e7434081e90312106402890fd01f201ec7f49259065e22d44788855226101ee72190fd020e3ad407c92a1089601ec7a986fd1f9e3e7434081890832014400580171b2a21442a685670ac6113c45a88f110aa45ec79a814f037a0c042eb91a70736101c94584b52425469e0f4832522720e34108827d057945ee20c844f1166244441b88af125e20c408e815b064a04e4170839890a31a1472192a10dfa3f3c2258f9d0d0207a40c484190032002c00a8d9510a206ec8bd8347068244e41e080f5057a0b0412684130e7618ec8d38796a2f7006400a839907361e7418084070c764a2c1e0828f049921466ca8f3510a244e490985eb2576070a87ece432542112c7e78f9d00a24b3a37ec1771f9e390c0c480510dfa01bc0d3816302c2067c7798fdf1e6a0404016808b103a224c45b929709c63fa47f292a50f351bf67e7844b1f3a1a040f48e43031210640288f530dfa3f7c2aa844f116a23c442a90fd106b03e441a8fe9065e44c61088feb04fa104c39f82c4a1fb390c7e786811fbe05dc48ad2c9065e3fa441ac68525a24b4a37ecf5302ee106495081ad1e6a047494c808b020e3ad437e8fe90ab2496419792648dfb03e40d68f350d0207a420c86850dfa21442d285a70d52) (ReplayFast.packedGroup 6 0x6bc030806b03e23d4c00284210d2a457424c8219064a222405080a508be09f403f8f35007a03e42a68ef3023a3ad40ad80a9106e04ec073421b8006018435792b68277244441640619ea63e7419f84091fbe06147a98f9d067e018479a821b08120a6c7ef40bb822a026a030c061000a000c05d84951f7e11842048fdf000e047429d81710072229c48888330275086e0038061000a000c05d84951f7e11842048fdf00da19d40d480991e6a05c445488a711e2244442a883325b63ad40e48ef308a6086c03081e90df5086e2048fdf00c20014192832f1fd21a44003917d0f5a3f9a05dc4091fbe000c10d81a91e6a02ec030800500da0724226809e8177000c021803d08663efc05d8eb48867000c003802900863efc23e926a843710247ef800300c2001403681e90006001c05080a5008604547df8ef308fa086a207c003111221e2204c00300c2001424c81c91de60d6608a9290867f001c7d785671ea63e747d7800700c20014001823780f649fa10dc4170006001c014803f007a3cd475a811d24d6493c8e588a082e300e4935407b893210842b48362800b000c0038fcf046e001423884671fbe26b47df4005846e00140bb80070d723ebc03d8fdf0f4e3fa47f58131869a4b1a03dc6b91f5e08dc0028177000e3f3c33984190006365403d81711e6a26b47df80390c463fa43d0821b1fd63f9c7ce841307360e741a2833f061a0f0409880f9022e045496b8eb51de63f94054873705221af415f872f049e3f8c05f84e1104e202421941318d723ebc003800502ee08dc3118fe90f423f9c0018feb08260e74186839b067e0d1410d8f9d03d205c479a89ad1f7e00e403d80691f9e10646ca809b0c960d6401e87371de63ad47f284e3015222bc497813086071adc36f421b846e1ae47d78003000e1e847f38feb00d200140bb8d9503e20d241cd8399042a086c204840f06061a3c41546b98716001209cc0070f6604e47ef4237800a3d4c11b887886b300140bb80071f9e19cc20c8d95078244f435c8fe309c249e211bc00502ee3f3c0018007007e0a6c7ef823708c2119c7df841f24c23f9c21f85b30f5e179c7d78feb2522028c1a3c11703890a6e00387b324be3ebc14c8fea846f000c01f800502ee001c7e786731b2a0d647ce82371f5e0a6c7f48feb0826028c1cd839d05aa0d1c1e0883101f24b5c7f2868b0e6e1f6435e82910e2d20c60018d950136192c033873709fd0d66001803f1ea600140bb806b06b2026a400c5c3086b171c27e41318072228c400843502620022325c2c522460b1a185c3f92249028e207830a800b000c0038697014600147ef87b30f4e1eb47d78fe91fce3fac0d49275094a4b1c1a6864b014900160518fcf0006001c6ca81ab000a11842338fbf083e49848d08fe70b5e16cc2f387a10bf63fa42b185028d5f01ac93340058146000c0d5803f000e3f3c33980051f3a07a411b8faf02e23fac209839b064a192c04d80671de64af445a88f110aa084413e8281058a1cdc7f2464b9ea6000c1acc11525250a7e44988568537001c3d08feb1fce0c4c14cc413073905c600181ab007e001c034812125023f9c3d08fe9069a15b48c240058006028c0d5803f1f9e001c03581711ea600147d79267122a3fa424f87a11f7e3f9c1898399029e0c9408d9268800b05c47a9800300d6001c3d480051fd105c600388351f5e04e63d48fe90d2615b41ac928880f7000c00386470c9a01ea051c0071f9e000c6ca8f35014604e43d387ad1fd23f9c7f58171258e068c7a981c908263bcc1cb8067022a0c34181829b05324b6214dc0f7057a485416280b30e7a09ea0b8c00708e219cc20c8325069a3d4c2aa924b24b6113a09cc0070d4204e209ec4b509d904e60518fdf053e3e7479a80071f9e10640b88f5302723f9c3d08fe91fd63f9c00181af1e6a104c1cd839d06820c8409e8fbf093e029408b92e0827b001c32580390a7e0a6c09e4139800606bc003867324c23efc01c869d027205648bd4139800649847df8039023a06bc00392691fd21abc1a08347000e000c9308fbf023a49a47f480390c9a06bc33984190272436c457892f114610cc3cf84e10cc63f8a09cc007023a00e433982e121b622bc4978831027113860018d95097e133c2708eb48e871a2c95f46af8e92001c339839b16fe0aec552917b0a9a49ec0eb8b7c889b0454779417180063f7c0d78f350832001c03489ad1f7e193401c844d1fce1e8429f8fe9086a0d342b688a7073205c448882e102364592226cf3500063f7c4d68fbf0072001c3398419089a113c457892f000626b47df80070c9a10644518433097e06bc6ca8901068a0cfc2708eb51fd6133c35787431fc5240600181af255d11360018fdf035e153422683250f060e6c7f4874924f616b2226c54d00063f7c4d68fbf007206bc00386730832390c1a68345067e3fa43bc8feb0d5e24bc457844c8d5f001c32680031b2a2404451927108661abc25f84e11d6a133c7f186630e7a1b7a721c00300d2001c1cd81710d3a003c5bf82bb01351d0e33187430ed126b6021849f24ad22b635b90f6853f028c003800300d6499c7f492d50006028c0d7806b24ce3fa40f88f35000e3f3c6ca87a11fce49847df88351ea604749348325042a0e641cd83d106060fd41e0829f252520d6003800300d6)))) (q (q (ReplayFast.packedGroup 6 0x3b9c77a919b1de2018c2aa91a11dee000c47691a2a34300dc3398941250e113a8cdc06d118e468477b51998b9a185a721c0031c8645947d788ed10a610d48cd865d230a07247a78f5d0c1a14e468247ff806e250433987fea32301ac47d4f4d9d523d5c7a88f4f0ce6017c01b87ff1281390e8d381a90006241c7218faf11da214c27f843523023d3404688fb232246628d3cfaf234d155e2aa85571fb5469e001890710a6469a8dac4cb235b00dc4a0851d235720dc4524e4380063ebc476885300da0d8c4668f350006241c48191a703520d8472181c91eaa3d7c7a5860d065232d28d3c1c91d523d547ab8f271e9e02a40b88033099624168b380c091db23b403688c7120a3f0423c8feca3473bd44298ee722ca3bc42aa8d0b8006183421a8d0aa3430d8c3d38efea337459445184fea30b07247aa5181962a07243068f549f5f3ebc8c04f4d9e9a3eb48c28fb0a3333d2c7cd91851f3d464646082271eae3f4c8c2c60d0aaa342a8c0c0431002110c21f917b8cca04f28b8c60d1fa13ebe0218d9580da3eba496c92d1b2945a639f86aaa2cb01b4463515d8cbe110a89fcf5508d63d42898c4b9016d44a60e48f56a24b3bfc77b87a91dd9448e0e48f4a9fff07247a64327864e0ca47af4f538996470217cc2f92381214e0348f53118e214a7fac00f02d93d4e7a9885390a600f401f88ee9ea7214c007806902da01a479a88cd0006214c0078043007a3fd40d280931fd6240c4838f529feb01a44828929119a05b47f5c1a3034a23064608fb09fd33ab42658f98926b3eac2658eae925324d47e984791f79241624184771f85214e4298069000624a4463809f0142495c07c81a3086a3ec47d6860d08d6342c2a98fb904e624147cb4fe78bfa16c27f2c5890b3a2e527f1cf9d0c953f7e41b85229e6b1a34207492992523cd27e7cef708f23bba7dfcfa108f23e627d7c40f0c52110a7ced1e50a453d4e3068b149e6b3cd44008069013e028408b819d03813cd642980690536390c779c1a301413ad677a84831ded390e7d88d959f721e9c7d94941899646e249ac46d08c63f0a497c665076d24b63d587b31ffd24a60d285ae923f172c2e884fc923b0acc3534911818a009a485c5e907b20712484c5e90381241e082810b1d45236e46d8fd108da3fb2482c64b116220dc29187190d55240e8d985fd0201214e03488531203233447ec4ff11f70a5c478c68f0431214e034809f022e02840ce925710a623be40081c091db23b47e884631f8123b623b846b1f7923067cf82271fd9214e07c8447081e231c337868d10a61ecc1138f9e90a73bdc7d08eb911823fec02e80a90502214c10848eb8c0e16c2474c5fd0ee5239e32d86a291b7120c2358fd2919b1a5420748c78d0e103a462c10515e523067d08fd306520a6c7ff4435a36617f421a417f8f523fd2093c17f024d22f634592cc9177063c96d478b80c61e2a45ac3cf246108760f8821c91530f3c894413b80e204ea030c03d00c102ee03380ba91471a0c898489f8cb64b8a449c41924b1223e1ff923683ff17ac89f41e783ce07fa217c417085d10c620b8430886f105c21b421183d20842227c419089d114620c845082e311f40b84887913e221a404c8fd1011223647e88fa911723f446d487d91fa231a3f2c8930fc91f7e44987de904f224c413481d912620723f1c8f10fc521e647888b4909323c44244659923a196243bc91d118921c648e88bc90bf247442f482f923a20ba437c92911752176494887690af24a442e4807926a201a3fec9350ff9215649a88c08d6b250435a482b928220aa423c94110f921164888846906f247c4664835923e2112169c92f05a520864978820801324b400446b592161ad232cc9090cb1189e48386269067241431348319206189a2e0c8eb0b8120b647685c09057239c2e0480991de1702403c8e90b810eae44683aa900b223c1d547fd91160eaa169c86f05a51f9643882d280131ff400447e3900a00223efc8070011198e331926e8e5f18ec37044e380be138a37dc1af06450d8e210836286af11cc1ab46c183de48aa35cc7bf2479192e03291f28c47107c8d045678f7e46aa299c41f233513860389190849b07cc126445f8f7e1f7a226c7bf0fc511163df87e4843307c410c421783e2085a104c1ef0411081e0f78206840707bc101420583de081210ac1f1042910fe20f843e8883107c22244338f861b02207c42108bd0b7e0fa82de88131094299420183de08021dbc41f088109ce03a8272867f1814932429b8d22469a11bc075254d086e03892b882b70fec8d6413980f245a202dc41f2301001e02f80651dd500161dd83b706b9000e00180071f9e001402f8ef3022a001c7e7800500ca3e74001805b00d204e402f8ef30136003414a80f68273001c7e7800500ca3e7402d8003034604e47d7413b822a027a030c1170135001e001805b00c2001c7ef81a525a101fe0d191a280c3000c24c8fdf000f016c00387b30f4e1eb47d78fe91fce15c48c5405b80b63ebc0018f53000e01fc03180611f9d047603581f1052a0862080c5c70a0101fe002800300b63ebc003806180c208dc7ef4061a542016e001806100d63d4c10d8fdf00b6001403f8499081d016e001821b1fbe06bc030806b03e23d4c031805b1f9e3bcc34a8499020101fe001821b1fbe) (q (ReplayFast.packedGroup 6 0x1ec43d585231f923f2c38c92b090a7192c4588837106a22bc410890710a618347f785230996132449a8719125f3aec3d5865b252a3b02429cf311d621834429919a903f0c9c00484a10936128c23080031f7a207c91591f2903f0c9c24d84a31fa2207c7d681a31251207e3d887ab1fb23f6c9608fdc8fff22c441b851b0c0e16b23efcf5b1ebd002640f80090fbe1ffc89191852252000c082832708c2000c32588b1106e16b4303892e918313248dc47ff9eaa46123efc009103e0c9c8c284991251046e8d5851e8013207c1938461000601a47f580610012017c3ef811b1f421ffc756411b864e109c02f8003083201a4030846103d21a0432588af116e0a7c08d8f388fbf1f7c7cf849f1f311f7e02f841900d2018423081e90d02192c45788b7053e3ce43ef849f02351f7e3ef88c0801300247cd84991f3d00264968feb00d207a402e80090932469c7e9400980ba07a47f680091d6d24b649684991ead24b67e884951f81207e7a88b95103e24b48948003064e15fc21384a500da0184483846123020724754492d864e11848948003020a1ecc001860d0d3a148c465915f02e224b40d48ffe925b0724793481f864e15fc7a88b95084e12940368461000624b440f918b1f41207e02e81e900c2109c7fa881f0f661e9c00491651d8204c4761492d864e3d445ca842708c2000c04c81a3033a04143068fdf06a7000c306857f094a24b43488fb30f620e041c38ffd20021d24462879d12060d4c5848aeb08220c627efc7b31e5e05c434e8fdf11493d467a89123064e1184001864b116220dc8948105000624bc7d7c60d00053d467a88faf1f421ecc3d38f971f4e04c47d44faf800601a4030890700be1064193846103d2192c45888b7106e3ce4306892e9ea3000c1938461034604143068f511f421ecc7cb4f51925a017c2238faf0c9622c445b8837053e148c34e8fb30f620ddc7fe9001042223141408ffa972b0c9c5ca8f511e9f07247a74f51864e12547e987a70f5a3d447ed4b9582a2496c24a8fc30f661e9c3d68b951f55496e7e987b30f4e3eb47ed8fdd034604c27f7c64b23ca147279bc735239d241629d84308ca7194c03491848ca7018404d8eb7007e493c79b40a7820a067479b8039249e3adc7fb873f0ca613244828fef014e09d4073925984fa0b02329c73f238219443298fef1fe609d4331524f80720414054923d8996030291bcea90c1a132c28e52319fea3d3c0c28555155d3fd60348ff4a45748ac03051f3a2e247ca915c069125147ce75984cb006e47ca2abc3610aae2be28f9ceb3015203fc413494192823a8a753c3fb0781200e13a87310581046e8af805d03d205b40b7922102360c9410880e3100647cc75880391d4d47ce47580331e61472e2098737058946b620982c6a34f002475947df80d2068c0308eb7015205b4910811b0fbe3cda79cc06900c23ae4054816d2442046c79c87df80661f7a7adcf5b1ec223147ae51a18a1a2c728cdc0a9006602fc0f1824f07fe0b1a8c5c0611d5a03fc3068f991d5a3fa48d6518191d6132c45288370c1a147240fc81f1d71002620b80a911d600dc00488a09feb3fd404d48278a3a030441388d0903f132c01b80a901fe105c004881f0181459607c81170c1a3efe757893523590026004811b02d93d5e24f8fbc9ea33f647ee88c509fd3d362ce8589155d2e567a78fcb23163f224a0c62511d5241625f84c901ba09d47f74901a50e23aa193c32700d62402475c037128123163a4874290a71c6429143638ca64a72193c32722ca3efa193c9051dd63bdc4298ee7118a0c9c00183631de2029407c82271dda192c458883711d605e40c28ee524ba3bd2475cb950aaa3bd4475892f8d3a148a1b1c06d06c63bfc3d48eed00c222240508ea31dca010c77781790996468c5c8490583920c9c052811701f22414462885300063d447ab8f4b1e9a3aa402f864b008602a4458924d106e039c1408f5b2302074c291851d0e4212fc4978f58a3031a7428f8b99099a1cc47ac4905864e214c001806d014a028407c8029008600f40e48f571e9e3aa405484cb120945761d68364a27f010c892c65f076d231619385af11893f3e2e6861a9f5f19d43408fd29d6b0b5418d48c58006231475a8ef522ca11ac77848ef80d60282476c6850d512316193800310a623140e4913e918b23b4021806d01410c9e4778117118a3ebc19388ef007a365477581af1dda089c7df8ef69f5f231419388ef10a63ebc7dfd2b309fd3ebe01e8f55022e36527aac1af1f7d342e0ec8b0111b70f540e148c5864e231477888531dce3bd42aa88db1a1524a60e48f50918b0c9c46d88ef10a6045c0018435020a4602193c8db11de214c001806d06c6231c4668929035e449408b83611ffe448c19388c49c870b5c096492990a624a403688c706c607247aa8f570f4e3d7a494d19b1de9236e00188db10a623b40d78e43125213fc40085ab0d5617f4399861a9c8701b446388cd1f5e3f3a6cac06b013d236e46d8d9511de00f421f87730bfa16aa46dcd9511de00f4001915d11b53656477803d1b2923be4298e43035606bc8d088eea34717ac0e04905920a25028d0c06d118e23347df8eed1dee089c7754fbf9ffe44a411391229f5f3efc7d7847922513ebe7e182271f55390e7d78853000623b47218ea31dde) (ReplayFast.packedGroup 6 0x168609390370fbe11840148041007e401c7a386570446438c251849b21ae42cc29d86252539049e19390730fbe118408a80670436047414a90e30d2a085432690b3064a0d247c681270136003407b412780c6105c0d481af1e8e435c2aa8126864f1f7c23080671c22207c8038041027e438c05685a1044e3b8481b811d052a18a434a8215040a081c85982d504d6098c1e083551f1a018c86d8901218d04fe03381150082026c3ef8461084e128c24d866121ae42cc8638205040e09b41708ee109d6132c09f8f47033a3e342bc810b0aaa2c7209fc03702ee14ec193813f114d1f7e08a8067014a027c0148041007e00f48038f471dc2195c3ef87ff20e6207e116821f21c6086c81b47ff835e01fc86b8f8d0a7622ec8b1929c8fbf019c08a809f0082401c05287df21c6086c81b821f20e606bc86b8477218d1f7e116847d20e606bc86b413fa2c204fa34cc0430942027a33ac0390a7610c494e84bf0cae494c13690068b4319bc33a811d206d02b6056803d022a019c2d0809b200e09b491a80dd0ca705241ec85cb8bd6070a2d0c067022a088c81b82952429155e3d981a920e5154686b8223044e401c83991a50f5a43ba278d167018513ae27585c709e10c9e01c8904814f45d425a85c309f5018615288f0800f0c9c03080071de212640538ef48a9f018c9524353806e132c17cc51f119623248af88ab05f10c3616a831884e71a4c10c42338b961744280406180c2001e223800702ff01ac47e41318d7a02ae057824c80c30c9c00180ab02620414030413182623f4c2518fd08263126424d8fec80c30c9c055892d000e01ac2308003026205fc47d80611fae08cc759417f80d6118424c88fb00c23fc41198eb6826302ac003806b11fa0c9c0038499230a068c139817f1f6102ae001810500060c9c003857f00d602ac030830d0c1a0d4c7e984a1026224a21a9c4610936125475c8fc3015200dc2658826861b001c035806111f613fc0018327000e01ac47d860d0d2e118424a830d0e3e148c465915f0f661e9c5ca8fbf11d61abc760430d9f8e46d475e42338e3e23ac265811a8157001c03588fb015613fc193809909361254894819d03460d4a0c2c4c1105502ae0018327000e01ac47d869d015618340008697013215fc23089030a462cb4465915f0b0a2e5434c929c8157000c003806b11f61a7430684ff064e0264003806b11f615fc105846100fa000c34a821904fa240c2918b3311920ac4156882916122b1c07383c7015602a412b886510ae1ecc1194131a4423ef47e8800322e23ccc21a91b680131a0c32d872d0d49001e0048eeb064e118400180071dea128c24c849f1dee3bc477781311282061418644c78bd6236a186c64b0d3a1ffa0c2c117097e13240b982751df104c60d782271dd9001e0048eeb064e000c2bf860d014e3bc4003830d1dda131c0988ee70aaa06145d7861d08262e241ce81d5155e045c48541318c1a118403480611d46241c0988ef709423bbc2658fee82630c3477687a71dfe04c478044c78d0211840bb8097034606a47738ee50aaa113c45888b3106e4914472924b0b420c94197853b0a7a3bfc7778efd094219a48be8ef708821a2c25f8efb0e3e146a186c7b30f621eac77b8efd1dfe4b0478040a7800618342bf83270842126c03684951dee1ecc3d387ad1dda3bfc77e8f0108261a443a488c522fa1e5c481834d0682181428085d10b8e12f4053839d06260c340e140a79dde025c0d48ee5025a14ec53b80268013000c1938009014e12847cc84a31f3e1184082860d098e045c7f48ead015200dc41344c7898e000c19380090946029c7cf860d020a126c7cd8ff510a615547a544c780060c9c00484a3014e3e7c306810509363e6c04c88530aaa154c7a58fa703461a147cb87b11f4a463c7d440a7864e002425084a308c2000c40f864b115e208405384c71f82041432981171d6e02a401b923c898f029c19384610006207c00484a1098e045c30680f90c9622dc14f88b1106e4934340805d1fde148c25f87190a9e154426584c91d76196c8e786a51d7a18cc14086e304220ad4947455180ba3ac405484cd01ce3f14140865b239e3f1a2a7cea9126a132c264892e898f029c19384610006207c00484a10936128c7fa854f020a0c9c250849b09461a5c230807d098e48c22a7c0030c9622c441b8ea921fa155a053c32708c2000c40f864b11624934457882122be017400484a10946026404b854f1f82029c8c2454f864e02642308003103e0024250849b09461a5c03e87df03463d3c08284c786ce000c30680031fde131c260823b10b2214c2a8854f1055214e21a8b2c8fbf0c9c04c84610006207c32588b1106e0024250849b09463aa487e88530aaf3cbc08290fd1e4e3ffc001864b116e0a7c340805d0f623ebc7f784c906ee084413e828105821f7c13a85572012401446290029e5f000c48392370aaa2cbc400843522ea46845964853864e118424d80030c9622c441b809921fa12847548177094606744298003020a192c457915f1e4e3cc47978fb90a7600e4342929d0c8e1a92798c0031e4e1ec4798860d06ee10d457d4f318c9622dc14f868100ba0c94108827d05020b1416083f307a609d420a860d1fde13248019007118a4012793c7ab0f463edc27f865d239d3aa67d581050c1a))) (q (ReplayFast.packedGroup 6 0x5ec0c98f8d23ae435a0cdc687103220dc86384cb0a3e1c6435240bf80663a6c10d91931e4609f402980a901f6188485980bf01163f8440a40bf80663a6c1a280331d3608dc8eb90730336435a056c029001600cc74d8229046208bc81b9073200e013c0258047213a3d1c7708481015a42cc02c80bf1f1a0d2410a827d052a3c8c05480fb0c4102fe0198e9b02f619e2056c64d00663a6c240822f200e08c48398229206e384440f92830d2a3c8c7c692c300a603ec0bd826b0612022c10188170cd6457c96590ee80ff43b40198e9b1c2202b4770807f017e401c04090e3045208c423a903720e6124c85940bf80663a6c11790e30103154485980331d364ad484e847b218d01fe0198e9b010202fc871807f200e0884115903720e608dc1a2c1811f1901fe0198e9b1c221984103820507ae138c7c6807f206e08948398263068901fe03a807e868b138c7c681771c220bfc1e08407068a0e6a271c0331d36061c0bd9073061e3d1a05fc0331d360204041802b1c2208a4118822f206e41cc803869900f201d403890b31f1a3c8c0bd80a909c63d1c457830f1042080412780be8d330edc9618629040e081417f826305260f041a18214810300cc74d802b1c221a6485988251e46014c07d808b102e205441088290102438c1148231045e40dc8399007092701e434a92c3076f09ac1848200810300cc74d80fb0152014c1db9007044240dc03c808123250ede0198e9b00561984102824f018612fc1db909d0996431a1dbc493076d20960198e9b0056207c87190c70436042481b822100ae0894803808b20e6198440b820722be0c4487786870d524ad424b909d24da435a40fc07300663a6c1149037052a1ffe34a82188d3300cc74d86798b42431a33ac207040a0c24323c2630781168633c80590056042421890da8aa300cc74d846f218d12560298494815b00cc74d80ad200e088481b822f21c608ac839821b1e4608dc2d0454f8066060474d40ad80663a6c2a89073015a40dc114854e8aa300cc74d82310a9f438c1368126815b3844056826d040a48d4314862b05fe4b0c1498015042e09341a183c0892b138c218d1e3011502b618480ac864f235c2e042778b8615da0bfc629040905c60af812c827f01a477941278cc20812060c53b253902b613b820080ff1a2433092a30432081c185820480bb19b410340338a9e00cc056805d02fe40da019c05d206e01ac0568f23253600cc770803d022e027c24c849b21ae438c3d9907306921682019c0ad1e46431c02e903700d600cc30690d7093223342b585a080670c9c7a380ad1e46431c07f80330152209c25f84cb213a010c24a843e80bb02b479185a1015a3c8c2a7807f01f2431c08b8ee1024e435c1938f47031e1834019805d216605c40608825108a078c09f81a3070e41ca09fc909172d03061938f4700fe045c7708033015a3c8c05490c701f2493c060909d097e039e021843e80bb02a402e864b115e22c47f18821249a20d438c80bf01ce078c127827d07fe0afa03fc12721ae153c1938f470aa2438c09f80690d32427401c853b00fe126c86390b30c9622bc8af929d0862191c32b84cb200e3b84020855584da081203fc13f00d2027c03f804120e6087c803413f827e3e322a8c551024f153c1938f470aaa127c24c84a3213a42cc86390e30072192c457915f237223ac25f8ee1022e19d40b981af024d19d6136881e8aab0c9c33a81170aaa1ffc871481f8446401a3ffc223037e401c1ed83d90fbf01041004675815a3c8c05281a50b4307247c6454fa18e1184056854f21ae120c235847721c642cc84e806d118e197c89f88a30aaf18048a6454f88c2153c8718555a2d243ca2a7c46108da11e4859909d00da010c93080a121de06bc3d79072864f00fc19390d70356153c859806d093202822a7c32721ae00fc0568f230a9e045c8638ee10aae168481b91910aaa138c87645a1864e435c2a790c70aae02b479181171dc200fc2aa864a8aaf11b423190e310a242722aac8af22be07247c69257135a128c84e88eb21c5153e19390d7035600fc2aa90370a9e02922aac06b0135153e19390d7093e427425190e3218e02b4791805f0ce6118486d88af22be23ac770803f044e41cc111900704da0c3c1004327807e04fc7c68069033a026c0568f23007e04fc7c6819d064e42cc02f806901f2045c8638ee10c1a11ac05492550a9e40dc8c890ed09c622c4926883701ce148c13e871f2326438a2a7c46b1fde3f8c265909d09421a74871432780d2026c07c8117218e3b8430680a102e3431c2308495093642748da90e2827f02b40e48f22824f089c83940ad80ce0454093909d00861a6404f809b21c6127c86b80ad0aae3d1a056c067022a049c84e869921c602b47708043013e125485990c7093e435c09f8f8d0af21554097810b0c1a2424596413f825e019c08a8127213a1a6487180ad0086026c0d19073103e401c336820504d606fa093c11500ce1f7c230832720e6049c81b85a1013606a40d781a31e8e435c7c68675115e04fc453916111763b8405690e3093642cc340854e827f0c9c8398067022a168404d81a91e8e06bc86b853b00721f7c2308171253a438c32b813f200d19d6193907300ce04542d0809b03463e340d790d703523d1c3ef846122be460c33a88bb1dc1) (q (ReplayFast.packedGroup 6 0x17a40e18feb835a46ca7f4cca506ce3b9c1f181d515e62c441c78ae31fb70f147ed4ca582760e6415c8ca51fd23d1e1ed8f469fd307641f18d11172e32d487d838f19fa32047f1c3c90d924482652c2b91706329466b838f18da1aac34e83db01a63d1c0df876d19a21d7466a81ad0b2643427f0c1650aed3f7e202889d12553f6e89b8f189f871df43e94f478bd2231209dc2b502753ce6498914a9e6f0cc40e4828282773d1c09d8f371e723f0a7ecc69d041a40d279cc3d310a617a479c81c29f873d1c09d8f371f860f4c2f481c3025e05241e98827197232141658d090ece0f342f1836f1faf0bdc42e8fd3926e1f227e1c7ed0fde345458c90fb1a123f0c6804fd18a223f2e3648fc78f8a3efe49c8f9b901e3df634e872a9e6f3e6c1fb8fbf0fd643ec7e381d70be63df45888b0f0bbe3cda7e4d15923853f1e6888b151a0a33f47e1c69d0eb6178c28886c91f8344ac3e24fbf87a610541c982b70eda1aac7e08fbf1a213f0615b86ab0eda075c7be8fbf8d3a3d3c8744f9b9a26075c58c4eff8a223bfa09dc2a91f3604ec2fc83f1056a3efc58a8ad10d3a1bd43ea90fb128e2c3c407850d0e513efe2fc83f103ae310c87d869d0dea33f43ea851122893e6e09d8f9b1ef93ef6106903c9f630adc3f84faf8ec21ee27d5c20d06653e9e0698b149f37075c15b8d109f3304bc0e14f8d85961dfc10683331102251453b4f7d856a0adc58b4f5f8bf6169430c4f5b8b8a46ca7abc5a5236504ee09d8f469eab1bd477d4f538d921f1277cc5a51837116c0b18578903f102440f413b8bd20f4c0e1814910a6034c0a390fb056e0aa4136813b1e9606b4355876d18363be27a5c5fd0c313be66418d070ece1aac3b688bb21d241ec807822f03523a8209dc4130d561db477c8b171a0e22ec622875b20d23edc070822f04463c4c736813b20393be63b68c1b8bf20fc460d8f4b0dea3be27a5c5f907e2306c07086f50faa250c4a3910310da0a241d18f4f1e953d4628891ae9e9f1d6c3ae8c7c9e971f1c3e486c90bc633e260dcc1b0d3a1d741c090689e8f0f4c1cc82b717320ad41548aa916aa075c1f68b9721f6214c2f481c317223ce45cd85f90dea1f544a185e50d92440c7994f3987a61efc1fb85ff0fda4a2c22684150ea2048c180913905bd3cde28686c90eb6164c79387c49e671f143ad8b929e6321b44414f2f8bd23bc2793c93b111a183a777ca770eb6250c88191c2873305dc0e881d307320ad47774f2386f21dfc53b875b0b323ac278cc5e322953bbe77785e919a93bd649b880d0d3a1ef21ccc17707b6074c0e881cf162a2c0487d85e921f217f458781c304ca0adc1548b1715a23bd458c87bf07ee1fb422683c1082a0d0418083989deb0fb42fc86f51de93bfe3648efba28e1f5277ccb0f1deb1f544a185e50d92440c3e2875b16213bce42a84d69de31fbc91f4eef87b623147738b83039e2c02773c1d503a22aa2772d22d04b13b86165820d100a21b41424ec18d161e5a75ec9432206452a75bc5e30eb61f22759d1430f913ac63dc8ea9901a2512751c8d70a813a6e294855a9c2317a446d4b958f121f4a53bc3eb0efe1f4a4a0c2cb00a124d624984d0925f1a2410b492d901a24da471c8e3129124a643e893a920f19ac1014905926e240640687bc91fb1d6c86a48f19e3207247be48e5927221dc26b48c581a6071245dc3811905229e025820091470fc40e687d302a21dd41af48578cc2080a429c5e9229d214610182010c52002c10c48298bd20712413c3f307221052412c66100820812410c045029d207e0de85d6902f20ac46985488d4f048c16f436383360f0203fc5110d4d014e29f8362806701fc02980331d36018481b8221102e401a030c07100c1205e02980331d3608a432390e2902b19b402782048e9b011c102467588160f0203fc0331d3601fc81b86750452438a353c625238119d60198e9b00fe40dc33a8221200d19e624b86aa8ceb014c323c6611e6d18863a682de89e3237c2ad43b7809210fa1a1c66d009e110219ec24d078101fe029868f1e4600cc74d8e11052e086410b8015001601fc39a90e3046208bc839900706860cf41db83c104c6066e35e824c80ff014c14b868f043201e4859821700663a6c70886210c561c5c30283fb089a191c871807f0cc2197c803909d045600bc839833d0826472c15f80f9049e4a2c8638ee1099602a4278819a8c8f014c14b868f0432002c10b80331d363844118822f20e6401c19e8413076e191c15f462180a60a5c34782190016085c0198e9b1c2218848718231045e41cc8038343067a19d2310d1cf00a501fe0198e9b08c211a403f86a68b43049420445518c7618ac3b7454f8526086227bc66d009e110a271c5650ac2175a24ac04d2225124e43b882c886713d427b419b8cae3d4a0c9c4b7086502fe16a835e815b197c24e86a881030c941cb407f8cbe4272029d0ed00663a6c03f8029015a438c04080bf1dc201240238045213a401c7a382210456195c81b90730d12086c11b8f231f1a014c2a790c70206022c24a88172166457c94e80c10a7e435c877849724a102fe05690e30052002c0198e9b017e40dc1109007009e012c330909d1e8e064c85990c7031616820c9c0331d36064c08490c68327064c0198e9b00ae066c0454345892e1aa20c9c0331d36) (ReplayFast.packedGroup 6 0xabc899923110ca219c42e8939255e34142ee85b8a56f180c2b352af8ec24a9e1e581f907020bf2899cc43187e17cc28685dd0b261d8430788f510aa235426b85bf246d44a625e80b69df707dc05c825696cb05240df4a4f8d92143477d43018cce081204ec081149e0c040e7809d254e496c36586c917e502760408a4f0602073c0e992af10a60f542f481c3008a02e45b285f907e244a455f92b7019a0f3c95e8931127220e487f88670faa1f4c91886eb0efa2b442fe84b523662c4c28084fb01be03d42718b11039a0274899875b030205143b68d52a57b3adc58852b7957e0114587921301ba02c42fc83f1079e17943e5893121fe1f5437585fd0a0144a615792b70afe02045278301039e074c95783d516ca17a442981c324b604bc05c91290dea2ef461e83cf0bca1f2c49b893911ae203443b8c3f0eb615142df84d70e3e0e2c3de51298102293c18081cf03a62d942fc83f1225149de31a9276a57317943e552b78102293c18081cf03a6481c957cb6517f22c5492d8cfd0d9a17e41f882af18861bd4894c7d5128e203c89452058efe0b2c90287d296cb2d949578f3317f22c5436692b3a4b633f2957cb1917fa496c3668d00a54f1b2c55f4b6596ca17a45cc844b16314a963a78408973317a4429925b17313cce2f4844a973302e4157844b188e2ff4680823f079e17944548b75a45a1f2a5b2c3d50e322c5492d8b65037e1b9468285b30b321d6c86a876d06260e2c8304b65a4b633f45fc80b9079e17943e5893910ce48c45aac2af18850c065a08301172e075c2f98aa924b62e44366850d0bba0f3c3e5893b111a183c2c98b9286032d0442980b907aa17a40e183cf0d962e645548b751272219c91888a916aa08f41fa8b6517361efc3f685ff07821054226830106823bc63a886a696eb3adc5c94b6587ea17e436583cf126224e441c90ff10ce203c53b826116ea07e47be8b65020a0e3416a88a297331b2c1e788530172496c5c885e51e6624e44338b989a2b0f4420a4b99a4620abc5aa4a538f723aa43e947d782b21f5c88081cc949f4a942f48a4f1de22e62527c081254a17a40e78a4f1de22c5a527c853018a496c2f48f2f17f633fc36885e5149e3454225c7ed0895293e1e78a4f14a6214c1ea85e90386011409783f10bf21f2c498893721fe217453b87d3196e1dd41f992a7071a0b540a2835f06ba01d401352a79a0e1d6c1e78c83070607e417e52a5a54a34445cb81cf05762c52952c1d703a62aa415d8b98a4df02e493752a180a2218412c529f8c0a159a94ecf6d20364a4e03a8214a5230f2c165836b03f20bcc8f18260a51f199c1014f37841a20161f483ab100a22044368f36a51b083414152898bce48fa943c93305e94a162f4923ea507179c37e52818d960f3c3ae87c7126e24e442e886724f549fe26b85bd0c1d49ee0fc927984b249d61d482f4a4e34414392526f825e06fa936c6f50fa149ae165836f05e949a61ea8414a4cf08fc498893910d2219c407828504b2088c39252658a223df292fc5db24bb164c307525b81aa454292ac1f910ce0982927c5990f7149360288872a47b143430752378b261512918c23f04b948ae36885e50f99488e2f285b8a3e712d427351e390ba21928dcc70b01e214028dbc5290b0a157a8dac5fb0c35469e30d861d0bf616ba8d0c405112a43fc7e14811902224aa8cdc8d70a89448e25e9122a31f084c91146db8eda437236bc6db0dae19128c5c5f51f8546161f287d2a303248c3dd516786b60d740b288bca13b1a3c47d91910e2e058431d81b706be16943a14ef3879a1d9c3e44ee79df61c9c2de8ef312310e6637a91ae827717c453b4081873204ec0408ee7170643ec667916719aa42740eb85f323022c028c1c115016d46066368cd10ece0f342f085930f9224ec446860f0a1a0ae466b516799a243ec1ed8a1b142e17a481b81c3025e0524636876722ce334c2d28163036e019c3b6838122e33dc40e48f12a2cf333c29487670bc216142a288d7126e3c628b2c5290b0a1df42a2893f0fa5458e2f38616a2531a7439240d181a244a28b0c37b0809456649e889d228f0e1c20251458dea1f52894c0c7004d448e07580b68b9b173427651138c3a185c2ff87f2a1fb20ac46b90f3898215027f0c7751fc143b627684e921af19942214fa7901224ea773c1d507323e9c7a38ee721ae2c443b090fb07c62c3c2f08fee9f4f0f6c0ea81d907c63e9c5cb81c5037e17640a48d0519021d9c7f7c37b194b0f24876408187320d9c6528fef03b207540408fa7172e0f6c0e281bf1a0a17640978149190243be16587671fad02067f780811e8e3b9a876d1370f91438e2fc8a76925b178c3dc892d0f91435e1ed8f470bd2070c0a48ae2810302041eb85e92235431e202911f0f950206652813b010142ce49484d09fdf04ec7f7875b19a142761eb8cd50292075c0df80d3160140de2f49036a0e71fa430e5037a1f2070c02280cb0282009a7fac1ad0c313fbe09d8399170632941b38ff521f6333c66885e11fde33540eb8b0101a606fc097814918da0b2c7ebc3cd1fad3fbe09d8feea00f0fa42fb81590f06073419a9003910220f27ffc21702721c4427f4ffb8d1e085a7fac32507ae0e5a7f8c5e903853fa63bf87d31d521eda652c13b1fd2329458081d719aa3fbe1cc8b8307b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3bec49b842711ae152a803c5df257a1f327a7d0d722e93bee36184ea89832f941e786d10981321633582088a6b180422d8504898333542ee81d7160217cc5f284c1190a335c28685350b7132161598c848a6b24c449c882b10ee1344668853517ed32166428c329a0f05246834c858bba32142dc4d0799a21d9c6364c859272219c11f825d04b202e40fc8c6d16cb0f645b244c199a216fc66a85dd17ca13042dc893711ae1d6c2c98540898333542f98be50982164c5fbc5dd1e4e16e2201c09d0102100c5f2909d18da0f2c5fb8cd90bf20fc42f48f5719a61df43e989432206401a5fbcbf717c931fe3f4870921cd2fde84e8c6d0eba0f2c2f486fd19ae1b2c6424bcd8eea0d72201c081213a17a41f181d517ee100c5718abf16320f1437e89712231100e0408bf71a0e17a47ab909d080644ec2ff86fd0c2e15fc3b6837d179a320c63f8c7d0d9617dc7a785e30a523adc49889371056235c257854121da490437284c12189341e04083c907c6427404e8efb1a0d49763ca92b2a4830df463d50ed8bd203548768908a3c716949034f8782c606da622c5e924812fde9038f8701020f8c2fc91e30afe169492a877d17ee0f141be83e3213a311468352558fa63aa47d74f8781020f8c2fc91e306fa1f3c903857f0b4a3e1c68189450efa20343ae87b8a1db051c87651e3a13a31f484e8bcd078e17a48d9909d0b4a31fc3be87d31286440c75b4faf86fa3eba8d0c3fb0f39459e3be91b6a1cf0ff4222509d8bd24472803ceb719a13f0e2fc91a09a0f0f8c202889722063adc63e889722063adc44a90ff07c6452c2da8d070bd21bf47ab8f879a123f0c6814efb8bd21c641e484051132203477d8bcd0d3a1d743de857f22253bee1e48c458d96101444b91031e9e1f1a5dec0d5038125c63659120813b0f5404e48cf87ee1fb465c48bb908e21ca04ec081013a233c4b885e9038622ec0d684131e9522ee2f481c30292051c1008f2f17f622ec6838c830ec207e43b68fb695a30b2c1b780e1200d25c65de83d515a2344468282bb05622c546218971047e31140e1812f029242746404c458bd633f41e7875b0da248bc9154ad187aa075c62282bb05622c4456883ed047e0f3c3ad8eb7126224dc49c805110ba219c1648f8715c60e4c0a481bf1df60c627c3c1f9254e49bc12b4c4587aa2c5c92d82af19fe311411f8f86a13b0f2c0fc8761254e3fd68f182569f0f341c1e786d11d6e24e4433825904ba07e405c8b6519053df634982169a1702e40df4cf98bbe452a5decbfb17f2075c15d8abe916b08fc45a496d8a5e04b2467c09d0102233c5de896c97b70fd41604b1387962f6a4b8c0b9017a2c4a4b6c96d03ae2fe468286cb079e3adc3ad893712722174433880f12e12c4e8a88cfc92e33df41ea851119fa17ac0e18149196632024b6c3d5162a2afc4b689711622177c36583cf0b263adc3ad8937127224ec46b8867111a497458781ff0bd6454468580b9019a04bc0a09231004e151456880f50a522c4c300845b0ee52ef604e8b551779321667c91ba977b020404e88cf177a3e1c1ea85e9038605246428d09025e0f2c3b392bd1d6d3e1e040809d119e2ef41f885f907aa17a40e18149025e0f3c3658f4f0f8e24c449b90ff10ba1f4c3be91b30b4a4a9c63f4bfd87961b2c2f187cb17eb495449c4bdb83f209825dec3d50bd2070c5fa814702922f345aa8bbd17f91f5e2fc83f10f121f5a5dec5f907e23c6449890ff14ee1f4c5ed87750efa0e445fb85a51df2059404f81b696ab17a41ea81c307ee1fb42ff8ff50829233e04e808116aa233c5de8f3317f932e61e8839308292ef61578bbd0dea49ec4a3880f0d3a1c94364925b17e5311e038821498531a748734b99847e32e2467c3d5188e0abc4138b550c0e03e41ff8b99119e30a25ccc6cb1731311e5aa8c470c0e03e41ff88cf928e203c4a1910302ee1b2c1e787cb03c6179442288cf0d3a14743954cb9841a0a12623c4130e321aac5aa87ed07aa0abc2058f872582311c34e909d19720ddc106929320314276623823f07da0f3c365871902c2059496192cb213a17f4963509da13a459a965c29b119a0d72963c4ff21ee13ec075824d0baa0f02961c2c905aa4a840fc8c84a5830fc42fc87d324f630a43be86f502ca31027c3c6cb0e321aac5aa869d25823c7492d86e49e3b3e1c0e48f1ca583044c429519ba33624da614c5f924f629dc37a8c28a57f1bd493d52b382ca0d7a93dc3f10bf21f52899c5ff0c3143862fe914c96ab0f545aa4cf9926e24e442e886719670e0493d4b5596aa2fe492d8bf517e6178461ec50d24ba23e4407869d0d921caa5aac6cb16aa32cc95982af24b633e461e85db07da0abc92d8c3d047e33e438c86e5079e1f2c3ad86ab126224e434e805110ce438416482590eda07dc0a4831899672d541c8839306ce496c67c8cfd18f632cc3b0859307961a740fc82cb05ea20443de4c3f90ba0bd25aad133257e02e41e785e50b7224e449d8867111a48c45aa925d055e30fa92ec5f30a1a497295fc1bf038a05242ec8c7d19020f3c75b85f30a1a164c7935133879644cc0df812f0eba48ac95ec937255f2174953513385c212fc38c80b9019e44cc372876d255e1d8487887610e321b941708413040241c41759004a55f0b843b68d050a1a1d7486251338796) (ReplayFast.packedGroup 6 0x4c8e1dd83b106352d062118b40a6432df40aa8cc4a63f0c6c18e804b04094c764eb89db0c894c6e5468a910c894c663658c02a62f0b5c013524f8eb6493a98ac5eb038d4bde3c992f6a627149c2af53118ba213ea25bc4b7097209323a7c6910f3915be3df919d0bae1a443a7856f0f394c3e0e1930b03894c360238126a60f0f84983530b808a0372984c1c503860114909530787be30b2982c2d907814c0e31686290f394c061e0913d04921912790c4231e414bfe04d84a8a5fb01ac10a52fb87520a1297cc0b304990bfe17f83c0a24f178c89352f78f1e1912382c6d10e094bd644b91031d6e324a979c8671de515560238554a5e31d6c698512b8d92144489592b98d924ae2977c45709fd1c1605e825c8e071c0c3828644a5db0f640e152eb8c0214027aac3ef1ea901fe28b807e9fd30fac7f4435388c60d4a91bc5db246d3bbe2f88eee8dd30034374514587de45128bdc4b522f544b62f7912ca4bb0fec92e528187024a02060c03901813f962cd8fe48fcb07b43f252e78bf24b9a5cac3eb17294b762fe92dca457179c09e4a158cd62852029c03900a544fe1e7922a918b0f6c46251218792448289bd1372375419683287a10f521e9c8314123860e048a250c4a1227d233603c88cc8d83013c36052e9a4ea095a973c3f10fa52e562fa8b94a5cb1a442b7840ea2f745ec27452e387b640da970c0d316c94b7e3fd916aa5bb179c30a432da1fe1f441968050a5b71fbc30d512d8b0244b296cc3c91d6d0ce619c8500809b013486b52d78bd60712310c59319a10ce690a807309f50cde19c83a5066d048e0918620a5a3457c96852d588f20202969c11109f916c62be861b0b6147d600d91f4a5a319348e052cf8f2a15f213cc04704f11e2e3a2878a8603013c18052cda3ce1a928d6c73d23594b1e3508080a587199421e48e78e761a2447352c18436140295ec19d013509e6333827904094ace0e981d11469227e344889ea4f3045427e524180820c028d5c1150a01469e39d86aa860309bc1804107820e022a89dc481010144662348080a1db037c27e507988de0202803d1ab23813e2e24380808fff01e43ff4f5d90ce226a790c42109f5336624d86a8990b1a2435245b9809616e24c1c9830b0225f2449c453010110c621888929867118c04048798c661b9a228c87908a12f9624280808237046c8e04b938ad20d7a5a0c4210a092c561968284942b0c4410148e58daa1b6432246b38f861aec2eb45b9862e3212295c41f0846139a130c6350c521dba12dc2610746096a016c601005a1412260d0871d1211a4852419f88f611e474b409da11a39ec2439098810302740e8819f172602045a083c707c63adc201c93d113a0b4a19ec0ef08b613fa169c3c7228d027604e819f0982100c5c181cf16020b4c66780d510520f646368909025e0f0c5c1875d19a2178c2cc8eb7126e235c2a5842722ed0b4e04e819f0982100c2f4923f013a0cf466c85f907e2067c5c181cf142a28640408be50982100c2f48b150e320f3c2f286d10b7224c449b8939127a43fc42e88d710ce29dc3e9927b0efa1ddc3bd8cd30bf6185c668857f0eb630cc79081c3025e15142a585bf0a5610ac472852311962484359889104be07e41694f2187b231b467ec135254d30ce05c882912120f6409792a718d92c5604e833d0fe51f7627184fc867b12fc19e809d033e2e0c0e78b011436285c0408be50982100c2f487dd0fd21b941e785e50da216e449b893911ae219c58a83d91052070c66880b9018a033c09781450eb625c42cc9231004e334c86a8c3301da3c840e48f8b0ada0cfa58ac5e50b7224e4433893710ba1b441e78c6d0eba32ca3eec09d033e13049428402867b1db404e8081033e130420185e91706073c58083d90386334441480c5060e03546678a171436033c0a2802717061784097875517ca0f3c9158931126e43fc46b897119a617ec8d380ef08b613f427f85d509761bac93d8cd90e2a1f7419e49718a52161c2a248e58bca239491544c183a607645c1440399aa07445cb419f813a020420184c103b2075458a819f17f20f8c4b88cfd0ed9341e44b840499fb1d541e383d902922d940e180b901aa170c2e38cfd0da248ac49c88671de646e46214bf5a39a0c624b8c75517f20f1c68889710172035467e86cd17ea32041ec8149245624e449e8867113a098420281f706ce0c6416a837319692fd65fc8d1119fa1d5436683c717ea48aa4b8cb650ed9067e26081d903aa2c545fc83e3033e3d746838d11078e0f8c4b84f5d97f2344406a8cfd0d9a02e41e385e50f9624e449e8867113a098420281f706ce3afc0fc8c809d7f052418f419f83b22fe40ea8ebf033d3bee2e185c723713afe0ec81d5162a02e406a8cfd1d7e1b441e3922b1272219c77982b318853bce1e392309d7f07643ad8d04926739247fc82291f45067e5fc819f126633f2683cb65190124ce3688d05078e24cc0df83d919021d9c1bd81f9245624dc49c885d10ce49e2499c3c7025e0524640876706f607e4915893305f9067e682871917f205dc25f85eb0382051c0a4820119020dec0fc87671f6e3afc001819f035214947ae8e4d20f2234402a881d011513065f28cd503ae2c041e784c1199e17ac06a81c1025e051c0a48cd118da177c683820103f2000c30690071de6)) (q (ReplayFast.packedGroup 6 0x73c5ae5349839e2df2196c6f50d9608fc1968861122e48c408587269f1b02e4a02487390e60f4c154920b104e3e3464f839302922d9465c826d26913e362fc8c5d19920dac1f78f8c90e7304c90583d5104e33244398c9f28f30e4ca3bc14916ca32e49d8c3b50e9921ce69783cf03f21d9c1b582cb05ea4ec44395475879a51ce34e912aa8e307e46094bdb97b610528a4c6cb229151be3659120a8db03640e0546b9e323022a34c3c90f95519e024921286670f3419954658a5a175a8e9c69123a5514609a8970a82308fc1e587fca2931d743e3433585960db419a47cd879a1f32174c8630ffa0ba412c46b7a2921adca285319a8221b2498c5411a822304aa31c6670dbd518600f801901ed517e3c185850f714fc61d482c927e20a0a4a0c3e7128151763ad8c92a8b7450c87142dd85ba0d72a2cc2cb05e9515e2e18100a8ab1d9c2f181351fad0cce1658332a8a70f3495c54518c521c5aa27c2db06bd0cce3bf8332987f43fc8c543ab987e0eaaa26c4b5052e1402a25c37d07062e2a9b3c3fb26cd51263438644a88f14a42a1544598ea0e245b64faf8b0a3ebaa21d0ff228951061f083ef19e909863a482610f314ee69dc8c2d07d6317a389c3bb0e250a8e1658cac83370a8c0cd520387d61e249018b94800b0a3400250778dea41da145d07b255a41b2143c28b074e0a1aa1fc65d270550f68a1918aa87708ac77b54398eea15daa1bcf7d1ff61f9a02ecebd21c5013e027805ca7434e84633837b19594e861b5837118e93c36007801701350e6628883989d933b249d08cca9d931dfc3c18d3681f73b2473180fb1e1950d61e38258a8671dfc7585431878e0972025c31d00960c6aa17c015001603727f4cc1317c21a747f4542d807a3652a15c3d9284550a60ce9427a802010418c5425a6be1ed2a11c1490e9a2d92a09c69d28263adaa10cbb7176a2ea4a0fc5f9283b1a743ad8fe8a8371b442858429283313544949222a65b1c5499652cd8cba4b329dad3b5054d505e385914ca82b01b404f54138b321d6c48254118da234922afc5b70abd44c612580cd2261094e12987c6a81f198432e831ea81b1a7c28b872a8c6718ec319879ca8171b2c9ed4887910e24aaa04c6930f391c4e3ec8712a253092c8945407901e1c92a02c3cf0d9622a4a01d22d0f8d400e30187e68663400c198540186324f94102471385420d72387c70f0e2619129ffc6eb24f54c163e09304a7fb0114023831ea7c718149f1833927f7171c25e930e833702cc0cd53f98b3234aa9b2c75711fd1f862b387e10c7618cc9b253f78e921ab43b453f591c6156a9f9c52f0bad4fc6105835aa7df298c5338026a7db44d42f58a668e9b4f943a68318a7d704bc213854aa79b488c91693cca7d324c475b53e78efe24b29f2c3190cd60c729f1c6050e0e4f8625a83388fcb0f640a6831f008e06fa313c7e50c4d4f7e42a88d509a64f762df8540a7b70f3c12e93d9a45a1f329ebc7051a4d4cf6382933ca7ab0c6c1e081f7047a09629e9c5e50d921f329e8c3cf1d6d4f3e05c9150a79b02f4368825aa797178c3e253c98a8216fc26844b7896e0f029e3c23f0e094ef69de87ca865b0fbc434832c86670f9c87f8847066601429dbc3f7276d4f1611f8256a787037c9dd53c187ee1fac65c428987de1bd414453bf8d361caa9dec5b50fa91c161e7913f245a1c129ddc7ff09fd4ee61f383ef1995395e3c185290b0a05642af4e5187ee4d6a71fc2d524b91c067288e3f045a395a0c9c70103254ede3f5935a9c4b0424712538f8d064e3a773c51107de1bd477353b5a53614129d9c26d06314ec687f90e2a31f05848c753af870e0e2c5c553ad8efe1ee23e8c3e70fa14eae1bb838b16f94ea63478716a74f12d49c653a58e2a0a9a9d1c5c925d94e863be8cc4a73f119c73e539d85aa0d6a9cdc51109ad4e661eb814d01ae06fa9cbc93121fe2e529cac03d01354e4e8ee87c4a723170c2e3850482d701a40b5538f8d0a1f9a9c6c4530c0213ea9c5c76906414dae9b58e5ca62318049885389841a33229c3ce211c4a08b471353859b8e38341168d9ea7071a948e786850fc14e0634d8728860b0c141e0517387ae052418c826d04c645ca9bfd0211cba08ac7d4537d87ee10529bdcffb1efa1f829bcc0871aad4dde626820d19790cd60a98334a6eb18041fd879524d94dce2f284cd0f9500b603a802ca6e3036c9b7c5eb02794db67be8139042a01d42bc536b9c9e088c74b536987921f229b3c7950fcd49b638387e68fa31dfc936433386661f420c9c6d503254d96301879ca6c7144468f5311a62215d29b0c453094d4d7e3ba833ea6bb0fec9adc70708894d66302914ca6af18143838338a6ab114c27f5353927244fa9a8c50b269f10a426a534d8e124cb29a5c1f5262d17362e185cca6930ed418c533f847e4cfa124c7c304920f02196c32d05094d1e033809ea68b1b2c11f8258a687038462e531581b64c529a0c04701b911163028444a67f0b240284333875209fc199533d8ca6337a955c0f525550cee14183a9067524b63ad859912594cee0fb83189fff311c7ff533987520a0a99bd2150016484a99ac76906354cce03a8218a6631da418e515ba2b61b4a997c145029a009a996c605096a17ac2b784faa6570e241b98b7ca65319ac3b4532781723bca992c159175d) (q (ReplayFast.packedGroup 6 0x4cbc97681bf0b8a171c067874f09f6009c14d8e428e931c1c30287e707b21efc89e828f27c64d3407a80f3268219043a453418c0a1c1c14783d90f7e44f43f393e3269a03d407993410fd60f6498785c71e4213ec9978691053606fc3ce80dd007a15a40d99382a6830f6498785c70e9e3c843a4c2d90e924cbc1909341037d4f8e3f583d90e0e4f8c5b29382a80f0f6431d92f926094e2e2ce94068c43166c310474fa71a1d3c27d4fab87ce3eaa89cc59315850a3e383860507f60f643df82d507820a3c8a691390a02171c25d938b251607129c5c24d05664c3a89cc4bd28850a3e383860507f61f9ca25943f0f1e0f643df913d05aa0f04059828f1e424e2c0a2802700de01cc03890f709f60d6c97c85c72272445a9c5c2d507b24dec9c59139037d4e2e126862b27154e0e30391fb03a64e0aa25c2d507b205241c7937a92a7074c4a9538b840a4e2aa1fc14d287e510c2e392eca8871c1c3028500a87f05341fd83d90f7e0b541e0800b001a0a3c07b80cf037d501e2c98b86a7070764553537b863a1d2495653318b262e9a956d3e5266149c61e78bba9fb317dc0ac81cc9f8714249df4ee187ca3f0a430c6410c5e1dba1a0c86124610a2e938916b0c0a159c375828b0682327c61183ed056a2f4c92d8c8b26320f3c93392b8868349c48b5860505160ad4a21927122d60d0477048bb91760bda1a0d27122d60fdca218341270618b49bd92811fb22f8495693d38eba3ef29c1d37b27063f669408fd917c10d06938916b0c0a159c386828b07ee11343df83d5104e105415a834106c60f04098824d037e4c56006814e9dc34a045e2428b87ee11343ba85670dd61efc1438aeb16662b641ea944507da0f341458afb05963b847d5823d047e21fc1e08ac722061d443539315163e4f4c3b38b2685172bac1fb844d0eea056c3c78b2d0bee1a743ae828b0f6e0e4449189251562237488181550b1e157e2af914a85172bac3ae828aa4e30a1c9388c9f19422bac92d8c8b055e308c37a82b50d3a2f4c93d86cd26ef501c4a35271a4e20f541438b3524b60ad460a8f3103f250fa938d377056a0a1c9bb944305522b6437a828721f62c7c36485e50d3a1d7493887c4a6ef510c1ea937724b60abc798943f03f2300c5e293438bf24d0aa22c3d506ce10529bbc28726ed510e1ea82871666496c15a94711e6250fe98c86e52011508611f8284a7af20549479389a46a13aa430d44310c14dde5759281158d4d260fc8ac6a43b473c341921ca6870f34992d14522864ae2196d1430f950a1e143832d01f245ac1624fe982c2084c1b04287865a0f541fb8287082a32e41c6920b0d3a4d0c3ad8fe905524dec992903d287e40d27f4cfe906594d0e0e78ba8a64b4d24106947a9e6348d445381be9de302e4277480383f23eda143c32d07ee45ac992937b0f7e0f54302844d0ace1dd437580f905824f5c1b390fb10061db4143941d207a43c43649376850f31749a193891992327c1f6828705963cc47d548039006099c0df8ef107814c9619686050ace1bac8b580f905824f5c1c890fb28fa482ca1083cd1ea14c869929320a8831a6c040543b8cd61daaa0ec75d28b94f5e196937d87aa4df28fad46123ea19129e7c1d514694c960a9932486c7007416d8362a7134e2462e53b981ae051c0df5387a896511297dc04101354bc600e801701ed47d68fa802101ed3c3e9c3823128753bb67768f0f045e4e1a873c60321cd49a634e83811f6545ce3a882dea22305440e64fe981f245ac160432d865a3fa40ea8cf49fd30cb469d8fe921f6349c28885e50d924bc47e34fe9865a34ec60a86cb1fd234c42f192f1222208fc62f83f519724a046505111a7ae4f3c9ed4fe9865a073c5db4f39841a0ddc97d8faa9dff085497e807503610cb60ea832d1dfe47ec8888ce721f6337c2fc8cf306ce3ce4a0e8cac9e730e3ca3a8c7486670ccc79c4eff83aa3bfc196926921f6337c36493b91fd245cc6568a31146a0ddc1ed907504ea06fc7678147028203f49558f14a2e70fe487d8cdf0d92339ca20917328db0e0463a517385aa45caa20c3f921f6337c2f2824507b6371c83a830b078209d463a82c9283f06fc3b3812f1fad4ee60ea8c3b19be5104a3f5269865a444288fc5eb028e51b2888c0f9058d41de8888b949fd30cb48fd4eff865a0754679487387920da478c8399a23e471a196cfe9065a0aa44398eff277243eca40839307320f34a0f926918450e661cc926920ed5206a3d942128ff1bd428885e50d923b9c7a8872701fa0e8c8844eff872251ec37a83ef21f63bfca10c1cf17413aa675487baa0ef51cc6264fe9865a21cc1e9841507e60f741da82a920ee3fa487d941f24d2308c0a493b316c949a637a820d24d1507e6338c2d197a2d942f286c901723b9a934c0e124f6442c1434fe985520f4c20a83f3079a43ec1cc82cb06d63fa46288c4d0bc61d9c3648fd720ea04bc13a81be873330b41cc8cbc9fd308347f45077a8f64d2437a820d21f63fa41ba8ba11dff17e477f4fe9a0ee3fec810432d90e60cb4934836707220e4ca0f8bd30bf23fa2a0fd28118ce507c649526981f20b041fa9268a41f0f544134fe98eba3fa2196c873241e0cb41b3947f2692073ca10520382b2480aa3fc38d250251f60e78b6c865b0f3c1ea841507e60fd49a4832d28f7) (ReplayFast.packedGroup 6 0x495c48a812d004e034489154c7922a06bc18e54c5a53611e4240842708c219ac6a494a91be6010403680a1035e4f963d78dbaa537512494d8d4d00825314333866b1c123814230806d0142109c2ea83b3077217241de8ded09ce11dc2648df924ae24540d7807b1b160d7c6c293e51b7e382c19582ef18c55316a24929b1a9a118403680411f4210841df85d5077a174c0f782051bda11dc6fc9257122a04b401380d1230551260f7866128914a6e23d8dec97274a6c5c988cca98700c446053298f824ca2a5fc7c10f7e1a4c3cb4db3a97e36a4a1d8db129821e846d954c18f821efca5c54bf88421f0c2ea85cf0b9207bc3d38db323a619ac3d68db0a97b119c02954bba876354aa5cc6910ad21e5aa5bcdd50f5a3732a5ac4811b9550ee3e08311287551263e187c108425122a59c04704da52c60899212a95f1f0c2ea85cf0b92375c6e4842123a552b63e08768a957133c8e04c3188c213da615cc2b0efa30c2a54d4a91b9a11e46f554a988fa120c6e5466d8cda15eaa53cdf50f5236eaa52cdd70f5236daa51cdc70f523862a50d4a108da11e46e454a19bb6119c6e5549f8c2e4842327c64f0a7213242175007899219448038524a93b1b2c3688b20a9370f540df44378cae10da9bfd37f044a087c727549984da2052083c02b020d4c36136930ca3df1a048f75471a8e2327a729c21f1ca5525e60586d11a355256a4a8b170a0e2c82a4ac5150a1e33fa426c84d1c9239a410f8e58909b213411582251f4521367da8221203510de4268436961f144c28c8b0ea92741d4804821f207144de1e286cb226d52464939368a91f164c3ad85e50a5217bc92f88f311ea235488185410f8a131441548f9901e23e2a46c60509f53b861be8ee0a9170fc48c5519b9e321d9c8cd547f87e20732787d47f09fd3bb67878eeca85b0804101800b0c524a8a72bc5f71cad3f661f48fd8a747045ca16512981e644a2451c5f911454ba61e592e88fbb18043ee51658bea4592902c3eb240932ce1e58cb285f3118c17c52cb80ee4b2a92ac3e524a90bfe18793a305fd522631786a8a90f107c21084a88b2b1d6c80e40b38c0e02cc15d85949ceb39d423c8e8ca90b0c6c24a8318a9070f3c3e44e4583de1c020b8c14302e102ce059873728ae13fc7228607223a498aa40c07524414cc69118abc9c8b4cc4722547b8b9e175428053fb8c0215d2722d47b28c21cdca3d80b309fe1cfc9c18e450e7a0f4427f82b10ffe515c97681c5008a1c0440a82050c5251f4a2b81c509fe4feca17947fa5d6103a722c2b10ffe3912a3ec4b5223551ee080860708261fd2722c45308ae3912730ce5f08ce3982827d04508d2413a683c7cb22060f946835461829206e2a1fc01d001e0372059c7370165501e2e785d509f54ff62409084862f0f5c1368316a48f187c2954317862e06fa059d3310165485699781c29fff199c3734b199646141c58c4e47a7fa484a0b8c52f02e102ce0598e470202181c3fa8607072644740a4943f0c3d02ce05984b50e7e1cf4a308e470202181c3fa83d105623ffc38084f722353ffe923947a81671cfca308e470202181c3fa83d10562102ca0380b30c3e4c22059c6070b661ffc039921501ee3ffc0e281bf01663e7c2e48304a8f701c410c8c470c520b543b4931ea3cf479c98f54758cba198418d546188264e0aa03c1d7280d51762f88bf6a5f74bec21f459582021fd22c5c595170e162c67245958b2a16045c44e479c8e4cc615b9330a89720343dd53a783a62ad2998c1010c0e1fd2980c5dd0bb62972723d3011c8e187c30383d90e7e12ac0e2911d24264e9c2d653019c8e187c0a692ec9c8f1cfc08086070fea104c15882b70ffe391c3298b652426011c3804e478ffe114c039860724c639161848e471c894bee1ec814d009206fa88dc5eb09cd417e318863f0dcd05c616b817090f318a443c4fe580e23f92006c00d001603da815c3d726013ffe82f8e650452405a7f6d0a3216e11d47434fe58c0a3ffc13983fb0fcd0b761fd878f05b90c262ce83089f4301b4020809e8613162499842ff86120bfa753c7bf05aa3a9a72ad30310f5391e40a92fb09591c067238f9f1caa088c11787009f3f391c11882270e01395672082291f2d391e7238e55043e08ac3804e55a03208847334e479f663e841128e469c8b3f947228223045e3952722ce4504523e7a7f2cfed1d1a08848154b418cd21da2478c7070c0a4dd41fd840f0f261f9a14dc5890b263392147c06f00e24e72080c28f07b21fac38386050c0e0a6c5a0873f0a0213fc2e384bd02020ae488e926307364d0488d932f08ae01dc7f280810d4223c2a21c3d9262f44f498b83c0a2370f6430281c70e9a033c1da82d705b21f9c0138691067a1e72080c6050e0e0a6c1ec87eb2706040488d543f837206c42b585aaa80f164c2cd8b108c6b18d431487689fcb115c22d8fe4a68307bc0fa9340a6e31b749b8429b85361fac15c82ad27064d361ec934ca7c7171c9ab534da236171c9ab8b649c87473475f474f8d421ef214dc28f0fd61c1c302829b076a1d3c07780eb1e42390a96bc0d525ad390e1ec811316ca390c0df53418c8618c499a4e43a65e07bc32186310ed20e6c18d474f85360ff49f14749a206488a14dc28f07b21c1c30287bf227a1f9c3a483d901e203bc0758f21280e)))) (q (q (ReplayFast.packedGroup 6 0x229441b82071a7e07a46a082950ffd07a66a2841703d2089c47f8d430eae52ea103c71d295902ee37584e7296651ea02dc0bb0dd6081c314866b085e126402d94b6885f01b42ea8fa1081e0454975405b840e19ac05d86eb0d86173c2e487bf093211743a0805b0f66104c30b87f480b7030c26484170ce2192435884e7003a37fc327842f14ae016a327c53f1b060d1c92b445d840e19ac24c80c30992139c31480bb0e3a1bac68d845d0eb637fa22ec4e71a3614e429d8d87068e37141138db1023a51ea103c0bb00820814136804703de081c0208205049e173c21081ef0b921f0c2ea91d30c9201b406184c90da6243c8bf88eb118235b401c87a708ba356c323c499122902ee02080c30e3a1ac400e8dcf0ca2132432382050aaa093c05d8d668c8f01b40208421077e0ef42e981ef0cd6191c24c866d1f42009c08b91228c8f38240618dcf0992194420b86b109ce00746fc85390c9e295c450875711fe19ec33b87b11b56382c3578dbe8c4b19bc34186850d12378c6f38da50d621d140f488fe861f01a495e42ff9c1e1e84a608032840f1ea4a5740c3808e376ca248ded00be011c6ed94491bda10843e185d50b9e17240f7866b23a650eca5340a98f863ffa02fcdf30f421eb46fa94c11bd5011e273805f0152359422385d50b9e011a054c4e70f5e017c1038ded088e0bfc6f994ab015237bc3398419003a030c453830f27c9030e326929b22fe133c6f98d810a7e2ffc52b86c70eae20ca054c24f0f5e017c1038ded0c9a00746f780a91be21ac438d826d1aca133c05dd15b253502a602f80a904da3592054c05f1bde093c3d782071bda1934223801d0baa173c01b84cf2536229478688231b4e08a41138d491b7602ec6bb80a901fa030a17fc64d003a17542e7866b295615546f78d65099e4a6c452890d0c4a093c3698df11e1a369c114822705fd18963358205142a01046dd82311a910bfe6a491a51b75081e223940700be19848e787331bed017e6ba86471aea1ebc02f84c90996081c2738447003a17542e794ab0e6e3c347028d691b5a09b42aa94b3044e48d43358d7b1b820c3c8c194a4840f139c22385d50b9e35840238d6880bf35d43d784e700be081c6b08e050ca2007414b8dab116252cc3128d66840f017c6ba84e7088e00743e187c107661efc1de82ff19fe1294254804111620a7405d8067022a1c5c04d862903564ab410342ff9aea017c14b84e71ac2111c2ea85cf0e4236b411482271a9e370405d84fc80bf017c6ba84e7088e17542e78f0d1b96374417f94b31aba08a41138d3d0176357a17fc3bf077235c46ac822704da35cc17f92349ba3111c2ea85cf21d9372e22385d50b9e359c023c04704da52c427e405f8e3235d43d78447003a17542e783530e6e3c3402f8e051b561944312c6252535017e2e785d5088e35d478687af00be23ac45088ab003a1f043df8db523de15346e58ec12945372e2238d7f017647821a9c4e72955017e02f80ff06a505ce1368173223a08026b0c7c328c51ebe27384470f861ebc6e786611ac249846e84d618f5e373c6e584470f8617542e787bf1ac21c6438e8dd31b6f1a0c38b8da3853a13f26b0cd611aeb111ca034d618f5e373c3308dcb09ce1f0c3e081ef0d0619146ba8d61099a1cd45364d758f5e4c346e748b1888e175490c47af9b96139c00e94a91aea529445888372956374439087a91bae52b46b085550cd637543d78db724221a4c6a282291b4552b626680ff0a3d52ae3e1866704de1b9a908c3b3234a52dc6ec81af082648440b98828a953111ca558db7044e52a2a55c697088e02ec6a282292953368c03094068177010403381150176027c0d784a4a94b017c95d4f0d80c213f20b9c26d022e05ca1a3c3b30b920d1c786529b806e52aa930c6df0e5a501a3d9c7ad0f66371292bc7af1b791a4e3e087bf0d260d2c3cc5183915e457c8c14f0d80820c3c0d48f0d029d0a5e3e187bf052e4ea28f0cd57045236d28c1ce171bb252f46c4445d8f4252b46ff405ba6ca228200ec461003a460c02d845d23c211bc2348dcaa3c335242318d4488bb0074230918300b611746a38dc908f6376a8c1c46109ee139e2ea85c909d209e42734dcd8f7e1fc2618d38323f62ac40e88b0881a347846a484751bb5007600e80670b9e11742ea84fc803b010422e84610142007420f862f0c6e081c23083b3077a30c4a5094c724a2013e6ef8dcf08c637b200ec461008202841d983bd003a3734930804e803b1184020809f24ae0074050845d07660ef40f78c31122a06bc8c180d10e9a08028c1c04108c217541df809f2306495e0208461077a174c0f780270cda37362308041013e1174618881505721aac6e68ddd1bb611c46f64ddd890611ac6ef4dcd9bba37e42368dea986330c46e68ddd08c637aa6e6c47708ca376a618cdc91b9611ac6e6466da4ae2454096445d88c21174618929b298a010403680a10cda52a40d7807b294919b6618866d2535498693094c6a98b51243368dcea97317542e48301293213b2618d4b9289211746188dcea9731174230848909ee1f043df8dcd0f5252e46eb47a98f521e846db943b1ba91b4e358871b0da54a6e22e8c311a89117621087c30f8207bca62864508ba531494d847908fa12042308d4903de10841df83bd0ba601047d082051bd6) (q (ReplayFast.packedGroup 6 0x18dc352873f0c6e18bc35287190d52118407c841f1cf63a2c01c90070e763a7238dc2ff031626ca369c3d10da50bfe09782ff0e361ec4412ca351036209450783df06e6299c2f287b314f5209640d8a670bca1904412838f05aa0f649564825946a15fc31784210c82107c502876b06fa1d748a58937101a1ef434b8825035e1a842548a4c904b1a5c210841f20a641242338a4d10470264254481b8bd62ef2401d2b90d9224e443b84d48ff3398423a848120811ece3ad8ca48f63262c38d93ce8e8b1fe4143471b8e3604bc31780130e8a0e443d883d105aa0c6415b82048f6304bc38d8745072218bc0098641140a1dac3ae82b713b608243d447458c5e19043a28a050ed61d745028a0f0c6e18bc00d801305620adc4f5916f13b608240fc820d1f491d165078637003619041c983d10e8a10543f582b115321e644f5916f0efe1ebe1bb820d203d1d161e883930c821d123d4c38110051d5e1588fbd13d51d161da92ac8e730f441c98cb9076a0ad4a00471b825e0f540e185eb0a3a18f431786df0b8617249f68a7b0c8218dc98d841f0e362934214871d8a12422238dc12f07aa070c2f5851d0c7a18bc36f85c30b924fb42ec8a7b0c8218dc98d83ff02ee108420f84610ed21d6c858909b0f8a00e449c880f0e363a6402c871d01f2078c045884510351c76932898a8e3702644c5851121890bfe097863d0c5e006c009841f0042147c5268a7b05fe0f54a4d81c30bd611744c580dd0e361b7c28e82a901ee27ac0708f170a763c6a38dc3d5038617ac01080132936147c526845d056e037217fc51f149a107c21093cf05fe262a336c75b0cd91b5e2678ed68da70b541c6831c8d630b541c686a387e60d6a337c51912ed19b63ae89fc8ccf467c307445d8842107c17f40a98c9e02a422e861c8c9f02a4324c6370c5e1a92085c5e9021510c631e862f23a210c2312d14325b114ae2958a6d0da22782295c6c90d962742054c51f0842107c0544437884210dc295846508fa11dc852451f8a3e189421b852a8c4b147c23b847d08ca118431b862f08421aa485246118bd21862295c421083e14ac840848320f914ae238846b210d147e23086370c5e108428f852b0d5242a2295c4210a3e107c83f84792145147e23086370c5e1aa420f851f210a119c85b451f88da118c847443788c218dca44403b807610da28ec63d0c6e18bc320931b0d92299a273d43314ed129631786410ed1117639983528863179c29543538bfa3c821a3c5fd0bad0c4623086370c5e1a8a0f6c481273d07ae0f581ed0ff90bfe04c84a684e31a9425242078c26184489a41e98eb629720b9c70709f5042e3df85ff2269030e344865f123a464a054c4a50101015602a843080b70f3c36585df0f95011e34e86a11a2101062e785c9293d007600e94b906850076023801d0ffe01e422e401d80b6011ca248041018600740548dcf1b5600c432884c92382229441b810b044a36fc3df851d0a3e181c38c8e0d08261fda085c0472892010406184e7020604246bc94b31acd02a60238041045208c46d98da080b7011ca2484e703d2010403e80472892016c25680470082139c11894ab1b8250ec17f405b808e512402084e70baa52ac70282291b5a1ffc34a807911f60a54787404789ce011c02d94ab1bc1016e0238dc900b6377c32680c3008201f4254841709ce00742ea85cf0992530c52188a1046208a46dc8da528763c346f28de30d6219c49b2405b8082011c6e480310186139c00e81ef0cc2016c6f0865109924704452890d0216093c0b98de301521c648e741738e3a09c2085c0471b92030c02d8de109920104018801d0ca247044508661082e1f0c3e081ef10ae049c00986450d1218946d28de5044a0c446dc40a98f861f04341864514da1ccc6f4405b808e51242738d610e7237a2020c041008e51246a38825049e372433080c309ce00743e185d50b9e1efc0f794ab0aaa37846b1865109924a6c452890d00b61c6438e8db71bc5016e3e187c104e2378c341873514da1912020c0c3008e007402d8dc91a8e377c1a98de109921c840208d6311d6229441b810b0a3d010602084e70b9205ca02dc4e700b6081c05494ab1a9d02a61a3842109ce1f040f793290c921eb43d38e0f1c2a358405486910dad192621087c30baa173c2e481ef1bf637fc33387a123a638021a3c01d068d081e02d84e703d352ac702405b8842030c273801d0f861f040f7805b03d2081c6e78e0709921a34322866b1c120d1c6fc85391bf2173c2e486170c1a3462103c01d040e374c1a381ef0f821f0c210868d0c8a19aca5b420780da081c3ff845d91f610be14a947a840f030c2648721008200741038daf085e37f422e8dfd0186139c2e785c90c2e183458f8105021635f4a598d6a88bb03e408b8d6b006e1834803442f80da12640508227035e370a103c0c309921c8421084e7003a1f0c3e081ef0d1a19143358207068e36c46d485391a361cdc6da4207844e07bc3e087c308421a34322866b003a081c1a3c4990101081e2738207085e37fc29f83471c0510be3d6853b1c2e0d1e39b8d1a840f081c3d687b3068e361a103cdbd068e360a0f4c05b08421f0c3e081ef1a9a354434686450cd602ee6a987a10f5a3554a608d4a80b7030c00e86b100b635346a286490ce202ec69e88eb1142) (ReplayFast.packedGroup 6 0x10c615d8024884b05cc98081e9065a17c4375927b1292223430784250afe1172212c60f086e02020f4c1e9004a109415d8834884b1094283808103d20094210841f01321cd4254442583d205cc01282bb0b2907a619685f1004a1bac210801b0042075c385895b07de1f544a1910301ee2004412911d03d10cb6012808303b229040b98a730026008439b82bb056e265c4f180dd0a1e02f476b42a58b8615f214fc429214107a64b08f1912f906f673d82a51d0905ce211841f2236009436e86c3010621142f588fb27fe250c88185df0f960f341e789c3223a2092083c3cf00a70cb493d4025853e042c14f8039004a1efc31b862f0842107c02987db020e19bc48687b10101014e01c863d0c5e014c37088fd0dbd014e012829f0f7e18dc3178423083e446c252866f121a181438a8081226a014c15a84491069014e211841f223618f431b842100360084295824d213e42d4878866d07b23a9c8b790390c9622bc8af80531e9206f477184cb03d1009614f87bf0c9e15fc211841f0c9200940b9810b0072206421291350bda10c406a84ee886316545fb81d91395109641a88190bd61aa42ca41738c9205ca16fc81900710a962338e9682e718f431786e0804b192431e862f0846107c152829f02160f541fb86490c9e10840098425004210c42d985ab0c06009406e81bf034206b42be87d90829009614f81730c060f541fb87bf0c7a108401280130846190401082af049a13f41e082df29622d92218c29f021610c43d0864f0c6e18bc210841f0b5a180c3d8c6a50952108421192788f4318dc31784488863193c3248013004203741ea86370c5e108420f86a5086212a40d581be8c930a7c32482b50a3919ce35284a88c930a7c08587fb083e423447e863d0c5e190428e80d30ed21b7c76b90cb2192133c0f4444981321a94a4344318c6e18bc210801b0026107c47f42a58dc2446a14fc6370c7a1c5c2108423054a0a7c188c1d700710a7e14f86370c7a1c5c37583110862265c93d894310c621d4211841f0ca6446c47e89610d86255c4be8761196510c62108423083e10c2188c4210846107c188843181e220043d84311904a10c401c429f8c6e18f438b842108460a7c152c5fd1b450a7e3248311007218dc31e8717053e19bc15780390842107c040882310690a7e188863d0c6e1c5c32784210fe2429c8618673053e1e84866429f8842429c13e8637084619043cb87990a9a18042b68325089213f47bd88b7054a018c14f821120511e8631786410f421da486543118072243418887f10842107c84690a708ce430a486c5130a0e29b20cfc19f013923fe35292fe91fb108c20f85eb01b613a247dc1d7132d23ae2f881d724f6260c333481983b22062460c6e109d519be33789910a1e29b2458c59311f909c631b862f0842107c138466f8a1a19ba452c3c9257120d60e981d9134520960eb89529033075c4b547578a52466a354c5dd0be607643078bf7144e23d44e5910325c23c644fa459583b2288228ec6050842006c211802123b613ea104d4950a1a2c3a0d2c4751ce50626080935a82e7180c210842502ca4b3a083c5eb2269026e1c6841481071084211860502e500e600d8637104a28d41ea80830136209c01c898b050e0ac48b78a0f14f612943ad8756813700e44c58825146a108c20f809b056e0ac44ed89eb116a1cf488d8a66813700e44c58a7b004a006c00980211522026c9f785e10a2214743ad8fc68137209451a80830c5e004c32990fb140a276c10484130b2900e60c4809b126e235c0418177104a28d407c81e3106a206453d8013004a008400d83d525ae4fbc2f080390c7a18bc210841f094a1d6c8978a85034a1fc436f851d0f7e180c7a2909b216244d421481bd149a3b7c04c8e9900b2041a0d2c825057628d20c4c825146a020c1ea86370036209c1578a0f22de129445281a5283a1d5a04dca7b0eb6209451a808314f6004c012802100360f5496b93ef0c7a18dc3178641227e4c749708f191409020e4128a3501060aec35440838c5e190404187690135020e04187f10f7e062204dc825146a0f5435492d70a3a18f431786df00260094010801b27de00e420f8a7b0eb63d1484d81bd1dbe132c86240839366209451a801b0026229415d898b0136020c31b8825146a0ac400d821900260adc317820513b60aec4c589eb0846107c45a936b14ce1cec88d48a5904a28d41ea863d0c5e0a1c4c592d70dbe147454886370c5e1a9434e90e4904b22c450283ff279e262c95989b30292209445248b194f61d9c2f1803906fa3f5c1d28fda914b147c22e8a4c8ff31fe48278e66908b108c20f85eb0f630354274479d8c7a18bc211841f0bd6035427788c50dc11c6e92682f28b2b190431786370c7a4c6c35281f924d10bfe15887f0834b0f4431b801b07260abc10c81a505aa0fcc9ce82ff056a50a20d2c01b0c6e0abc10c89eb072629ec3178a0f06ee083438d81a510f616520d2c3770842109480f877f1532180c17f8573034a15f238dca0f0c6e1904542879d0f06407a17fc6370c5e006c00982af04320aec15a86a5040a1c0201cc71b007204bc17f89b314f604d450283d90842108c97681bf0b864b4a01cc0390e370bfc354c9b3039e262a01cc421083e00e428f84a7149900e601c82ff290e16ca01cc71b0c5e))) (q (ReplayFast.packedGroup 6 0x37146ce821f1b6101960328bcf0d922f52032c6d10d963232021c0650085018e0e88bca809f01ac48a4043803a365c0208dbf008608ac6a640438082018c03d919111de0304021804f010101ee00e8d971b7e087c6d5406387661724031819d0385018e03183b30b9201ec39b947b015a00fc0e1407b8b9e02046c580411bda00746cb8dbf076617241de807b1b9e02ec6fc8617036a183424a831b1c120bb464f81c90a2e35e408a8aea81770ecc2e481ab038502b608a934680f7362c6f6801d1b2e36fc1d983b9077a109c23b804f1bf201ec0d58e0b06be0c646c2832b05d631a40e485171af2045456f405f89120202020c08100c60194061813f003a01046cb8dab00be0c841108d4c80bf104c6f685d50b9e17243df8df908ee12146ee8dcf1a9a01b4021861701590106031805f0826010202fc13f0642017c11b80bb090e11e46a240bba96a352202fc0d10176121c02f43218baa173c1ac8500815b1fdc04f873d022e02b211bc7c1168104fe209873706a5030e03180c30e6e0a5a08ec749112d013ea50804e8187501c060c42f0ffd02b6276843e80cb45a4031c01d1b3e04746f483211c1a030c6c480631bb2195c0568e0308ca030445088ab027e36d403291ef252e153429f8e18827f0efc08e8de9064238340568e030186362400e8d9f00c6376432b846501822284455813f1aae14ec11b844f0d5e363c2ac8d02827f00746cf822106ae36d43498e18815b018c28284cf1aad018e1908e0d023a0efc00e8d9f0b9e17242e9865f11da018c05686891b6a08846ab89ad035e16c2031c013023a37a41908e0d077e197c4768e190cfa030c6c4801d1b3e1f0c3e085cf0ba6380c2b985530c7a018c52488b30c8a49143448db5044201946ab8043027e363c197924a8c7b380c08e8de908d637da29fc7c10f7e1a143cb444f8b9e174c29f4063a3de113c6da8063046e363a29fc2370d2615f229ec475010114161df811d0baa173c1ac84fc864304746f48df705e311b4040411d803a367c2ea82f11c1a088c1178db51aae46444668695023a4baa178c0c31b12141470c83bf003a367c2ea83b30b9e0ee43df83bd0d0e494470b832105e214f46ec853f192e31f43d18e0323ae1aac3bf8c6506ca01e48c991b90df64de4573453d8026362400e8d9f1c2e0bc41de83b306421f0c3e0865f015a1914701853d13f11416040863d1c1a530470192b50a0918f61df801d1b3e18f46ab86af044636d231ec01d045e367a1dfcdc7003a367c1df822b1aad18de1dc83bd06ba01d41af451f8cba1da228ec76d1c2d12963148796877f00749c284a51b8e00746cf851d2746239c1df44a59b8e00746cf84a50a3b087c6da44a59bee0ee41de9191094a3834236848308f237a47018dd9135a2e4a252c5d50b9e4b02061c01d1b3e12946e393850456087c6ab8db500d600fc6ca88e72746245406183bf1c0614166ec84771bed1296009801d1b3e1f0c3e084a51aae08bc1108e0d1b6a07c434486450cbe133e6ec80251bed12962ea85cf237e22221dfce131bee00746cf83bf0baa0ecc2e484ed1ade09ec266825517e5108e25a85fd0e2a467499690e109f61e4c3ca80f5081d0136276804d22e910861fb9002883f0eec1d8831886a71efc3f942df8026033c48842079e5238ac0bc8e348217003c92440a98152042c76984c91da1042e26684cf210902a685c8ed909964242041c3c522c1004e1a98012807310a4845401b8efa4952009c03903b2004c00d85051481006e04180130036108c054938d0efa28b2054d2e7128a203405484a501060264009801b0842107ca4384a70c3e1a5c2bf8a270f6a44743b089f48107020c08580388107004c0418a411436147c25285a5040d042e00984a5015221145108a1b0a3e15fc28386a88107004c50d851f0afe129408585a50072020c51d85130152129401c808300261e743548a208217004c50d851f021616aa054c0130a3a290431b80a905bd18de009863d05be081e0098a2d0f9e129431b8641213a1e5c4fa8861144e1df43b08e15040e43d231ec4a50026169416f462f8eb6178c8b245598ab238622f6c7f3247d141600d842108465232252c01306a620d401c43118b92173c30d40db8eb64592009c0db056a004a06dc311002617ac06d914e86230c44252899100260d4c01c801b0c7a18dc31784210846190433789770bba0aa48fa895b0a0a4bac30289970dea23aa188c353062111761f9845c8b2b0e348c3452b8be24512252c2b70025119e333813a88bb0e3405f44498eb6520a21bd36b044208bc81a44258b02199a138c3931d7d029e8a585891e4d004e2128437014e004c31b862f0842107c22485eb07aa070c13881ab0ce5112621b83530072020c0098423083e446c361844903ae265c4be8eef12c911261ea873d104d10de1a98039104a109692d8012814f004c00d8421248e004c05383530102147c009842509ca44d430085aa814f006c210841f014d10c63668f548027108400d84ff0c3e453c00994b0884b006c210940686a7006c1a9432d88da121c738402588f6020200dc0250e6e006a0f4d143244505ce2f18529026a466a00dc01b250a00e207bc115000d00862c0860e80370094385817326021bac0f4832d084a108400d8423004203dc27e860111d5109621884251069) (q (ReplayFast.packedGroup 6 0xac44ac895112ba07e41ea81f112f2258c35483f3015a105439f896a92f307c40f7820d06d63e5a4a8c3d5121e264c4aa83cf0b9625e44a8934106ce0e349f389628b970f640a485cb16c926b64b3899787c6265c2f18978934725740cb8fee932f0e1c652875b12f109ee0f981ef07b609ea22fcffb1efa117a4c8c77d2316163c754435586aa0d3c1e0417f83de009c12582ed02fe08624b6c2db12d9262e3689418930f177c3ae892722951c4e1fd8712887717ac21d41ed88f207b2187c03f061d1a561fe86948b2b0fcc2ca49838bf251fa4bec01d1b3125de00e8d9c92e700746cd496b803a365a4b2c01d1b3d0ba61e582e892c30f9c79c43a5874a4fc219dc3e70675004e1ec801292b70f2c8a44957852a51324a9c3cf26891a6600e8698923b0d9c7cf433587d20cd2327c6030c9e1132488c99f12ce07444a8490f83e607d43df83f7078124361fe83c091ff18fc31c83f723f123f6165920291f716a430e47998c7e18e438b863103e2190c0f787990d4a23ec3bf9011207e088c87548fb93ca1bd461448efa1f625ca457ca230b22285a3a4c749115e27c2476c5a323651e463c889b48edf18c4321909d0edd23ae1f283e113d9239e45b840b11cb23940ec81d712cd239651881d5130d22de1d681f303de22dc069827a916f18fc31890fb0dbd22ce9bb927a87bb0f7489e48af86e627ba455c1f103ea1e540b2836491431a6c87248898a120202430c7e90c72190c35c91a126b5211644e91c6906b17fc63f48258bc61d6c2c2949090470df47ed4819859651523edc5f10fa91ec62b484fe8f570e4c9a047a5847e47223cec79d13ba1b244e747a18c7218c4352479d8da21b2c53447938fde4a220ccc6cb13ad065e3ae895c831f1e4c0c78197033238aa3c9c7931cca06347174793832a062c79e4791839e26323abc939127a219c44e9431074e10123a6c3db01b91a8e0f881f50d451d261b5837b14111c3e0f88e448b97004400f85cb01b91c2631886430ed11abe3ae86ae8e071d744df46fb8e7a4d6a36ec4230b52482236dc9f70ece2962357c75b13f11aa61f983d522790d4e1a991968d2b1c243f346938d2641843d190708d271e943d590d4832301bc03b8800830f527456086c9159105f60be8e371ed60644795417d82fa38b40c38f3a82fb05f40bd8e628cfb180422987728ce705641b7878307d24452337c2d5071e0c7231ec5e3100d154e2a9832199920c840ec8cae8c23165c21485e10a9515661e28ee08aa715645bf83210aa515ce2f0842909b11566661909d18d217a42ac8ccd0c2248fa2acc5e9213a31a478c8f57198e24c41908caf07ca30fa190c3d50ae6330c31e8afd24b632fc2f08559199a0fc41908cc90bd2070c0978f570eb6459466343218c0e15643f883208ab318f457e855924b615cc5aa8cc9056a330c3ad8593197e17845f186e529061b445fb8931126e141c46b8cb70132195c2938529198e169c229924311621bfc25546578bc21906879882a8c7b15cc31e8ccd16aa19ca31ec57319860f5450883f103ae33242f481c3213a04bc63485e30ece3c648b28931198e43fc2d285fb25ce1dd49048ef90c7915ce5bf85730bd21aa22b9cb7f0d522dfc2b981cf15f915ce19087ed199a0fc41ea81c3025e496c7a38cbf17c617949118931126e43fc46b918b198e330c8d9875b0b32168c320854a86430c845bf81d30cad0c861908cc30cde19f40d481ad0ae63a3a33ec66f0642330c1c98c690ec20f540e1876d0bd23a8466481af0b264372337c32119860e4c634876106ce0f5433781c3293617a42f58f19199224dc0eb8593101a2bf43de80d3045e3cc433e466f8642330c1c98c690ec206b436d85738b2616146648573198d0c861ea841507ee333434982b515fa19bc63490fb197e17941ea8a11039e075c5bf8cc9064217a40e18cc3025e3c6449890ff25ce1dd42fe8ef90c32331c2bf87568cdf0f5420a8693056a2bf41da869504da0c640a4866e8d2b2d94429920a8d271a4c34a8b6510a62dfc354c1d319911a5634983d517b6496c65f8be3082a0ed408b874d02922dfc37286d11d3a065483a469387aa2f6c92d8be318d23cc40fc867d997e2f8c37286d1201119ce0eb8cc88cdf073c5bf466d8d4a1c0232bd2851991193e3c8878d04e5192e17487cc8c93114c9fd46458bfe1fb41fb844c8c7b0cbc31e4641885232da31ecbe3197e03e42f488b5244630bc49890ff24f61bac0ea8caf10a60f541fa930f015e02c498493b48c231fb465785d38ece0df42f185b187c632922b9c5fb0c2115662f98cc90bee331c2ac91e316fd15662f98cc90bf23334799855383a232ba29fc5e92265025e388870d04e5024604b8091004d1416236851b23ca4aea276c4eb0d82000a21dc43b01b213a2267c5e70c3512ee30284bb0e1a1402009c01324291256009902a88cb004c9a5444f80264c5a217c01328850efe009932e8773004c387435980261c0a1abc01325550d4e00992f6865f004c971432b80262392190c013206d0bb600991f684e7004c32240278026009a11bc27529610156018846900a9030e2368f9d2949010e3f882868083010402180c3015904fea1e92d881a314a4060c5e3233502ee139835f042902b600e80bb015a364a05dc01d045a089c6c840ad845a088c6d0407b803a) (ReplayFast.packedGroup 6 0x40e20b6c1d913d10476059801f0232008c054811d0166007c15d82b90c62004432181ef02da1cd40ce8801088213a429c87710c4e186436d900e8c4f191c11190c31dba189c872464783e21c2229cc1f1002200640f782e116ca0f6405081bf08a6126418980070c8e088c81490391d8e409481785392079191e8618edd21ca426486990e90a73133412a8539007513a60f88011003207bc274864716ca02842298007045a1abe10f90348c8f13a4318864303de1dc4357900f045a43a20cec1f103ea07140e083ad07b2191c274874906b60674387c3812465191e0e283d923e20702274c1f103de0796836902104463eea0b6c6390c6213fc66c8740823b007c15c905e815302cc00f8631096a03542f5813d09d21cc42e7857b09fd008e00f81e5022e02cc39b84ff28ae0aec0f88019004607d40e281c1075a0f6405483670e920d741ad8571033a05b2054c01f01661cdca2b81e5003213fc08b81c10c8e46cc0e283c30c6215ec15d873d027a0ae400880230152026488b40a98032191c08e8a31143a22bc05441e5803e02cc39b94570e7e07c40f7891d0232035405c801f05760ae4159867f0792079408ec70307c60764202811d14c51c0e0ec89d683cb007c15c83c905661fa44758405112a225c87f910303a207942f29223194a266488e870283cb07947ab89a48cff279c4e38a1d047e0f3c368922f2445079652f948b14dd065e8178ff704423a3a059c1e50166007c089811503e207bc2e7936f032e3ea47278619044a19fc7dd4197803e044c08a85cf26de079415c81f1032e1c2681c90291d8e189e12a84cd139d065e00f8113022a173c9b781e50166088410f81971c3e3a2c74e84cd0cfd079639f873d0166007c0898115057207c40f7891d0e024dbc33f863f0c7218c432181d903a2189c98e81e5133119fe0ec81d114c607944d24627878e0f8c08e840483cb17a47f589088167007c089811501be0aec15c82b313ce271c11f85cf26de287438480b3023f0f3c91186d11dc902ce1f6823f129a07940fc81fb13e202cc51887e9147a0f3c91185f9126220e487f886900a2073497387d514ee0a0c3a3811f0cfe1bdc313470983e207bc30c8709044240e412a8ec68e13387c12a8e9c8c33000c76184cd2011173e0f881ef0e7a1cec21bc43726d63ea4114900083e707c40f983fd2749172e1ed913c850307c40f7936b1cba38a439a82811d3d065e0f881ef0e021cfc73740ad8b9244f203dc70726b1007e31881f10c86007c05684130822102c89e93410ee21abc03d40ad815a065c00f82b10b96075c79789e88b97007c05681970c8618c431f82b10c7247d407083d503e207bc7858f011afe087c89e84071e2911e62ef8f271e3110361c387b2803f007c472430f87ae3a9a00fc911213a0c3c0cb89f1079a1d7400f85a5144628a42f183dd10c228f21eeceb32915007e4f8875d0bd20f34904801f143a04bc2f28a230f9224dc46b912f1eae28a2188d04920d211e482d401f8bd2004400f81c30e9a24220cbc0ad032e0c440ea8a368623065c05681d7151a0f743c88e11025e0c4454d85e903e207d484e8a7d140e178c3ae8eb7126224dc87f88d7225e2a1c2fd85a50c32438c973841308162f3450843dd832e02b431f86390c62190c1e183cd140e0f7498d81dd0f5626d21eed09d0f210c461ea890e861f0754056419987b61fdc3df88e72279065e05681d5032e066405690fb143a1b2428888e50c6218fc87d86df133e42743b686af21890666163819787aa065c056863f0c620c3c15486e1062244f431f86390c62190c0eb81cf03324c744d785cb12fa07e45004311861e065c0f881ef227a172402083dd053a46cca038311092e1264209870087bb17542e785c923660c4427e849708261264387430f832e02b431f86390c62190c8fa830f03ae0f74487863f0c721c5c07081cf227a17240208d7d0dea26e4200c5a923650f7607086430c6218fc31c91f5121e44f438b8a950dea35f2187c30f03ae27a2187c30f0c7e18e43f6871728f644f2187c41503ae073c143899d07261dbc89e86af1c2d065e32186310c7e18e41fa91f507ee0fcc20580ad0f3207c450989ed01c2083478540ad815a065c4cb8967080e1034209913d0c7218c40f88db512ca088c3528e0c832f02b44c6830f08024d044b386310c8625743b581970e120df46e283dc8e1325744d1946f0bca23bc4aa4401815a2634187863f0c6200440f98019003e0eb41d983db0dc22554365842f12ba259c89084010e12065c838430f815a263447f841108160c3c4ae8951055225644b1890f1325258e31f863903e21f3c38b86f5227a25cc6e1821f1b5d25464c6863f0c621b844aa86cb03f225f489e430f881610444c6863f0c6207c400881f30032007c18786e112aa1b2c22786a392fa370410f8dac861f102c208898d0c7e18e400881f30032007c1548959121e264c38b86f5061e370c227430f92b207d40f78319131a18fc31c87cf0dea1c5c4a8820d043e08944b18e4b061e1a8a4a8c1f1002207cc00c801f1b5e113a47fc0ad131a07c44a883d1082a23fc1f983f707ea258c4c989590dea083481d495192ba02b44c686390c621a9434e838120d91aa61c08fb6815b26b415b895507aa25444ae81f9015a101c2098965227902b64d682b712aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d263d186e1082e106c3a4481789a61f6605c88528f571e8c3cc86e1188a15fc27484170836291452385e10b9623643a4c74910a51e8e3cc80f909d21e8c3d58a450e0629423d5c50b0a2e29aa3d1cf2f0dc11e6662287990b4a073c4d447a1810a22e446a85cb882e10742e5479d8bf216d23ccc6e10bce236c09790fb188a16942bf8417083a10642f1854311b2235c43889370f321e7424580850b6a1a6c2fc89b713761c24728479d89d24f444e647998dc217ec274861b0fde4f444ef851713991b86622857f084613a420b841d1432289437085e30eb6150446b89370f3228e43ce89690a16287c9b8948313911e762118c45144a178c2bf841d082e1d6c2a088d7126e1e7450f913f1e8e27223cec423188a28942f1857f083a105c3ad854111ae24dc96b83c31d6d1e663ad85e3084613a450c85090a2e287c4b487c907864b5a370cc45084628942bf9285084613a450c8417083a10642f185b50eb617e42a08a3f11b21fa443886e114711ca620d84170bca134c43b8939131613a4040841d0d921f1441687290eb6274c7a385f913291e4620b841b0bca42cc911474990ee02e426947298a16105c20d84d110aa24647e147098fde1fb454e466d883a106433644238e921ca43c8842315021ca43c88709240d1d2639487910e9119fe3b084748847108c33f872914b61e462cb85c08847108c3a6c57f2411108e2e0842307120df44fd848d8ca626a2211c5c107920f8c87d8729091a1a6c2ff841708321e443ae84230f761dd43cc889b10e2203c245851713a61b2c39286eb0fce0eb496b874c8f330f8c87d835303a22704329899a884743ec274892b113a471c1a9842313791e461e4869b1fbe1ef2246d2830bce17fc24686168d4716343514771882e107478c876b8ece477a36dc597010119fe90386db0cfe15fc3b547478eea156a278c3bf09e112362bf8746810b105c20c808509191dbe3ae837d0bca32923b5c5c1150119fe195867e8e9b17044bd467f8afe19fc3a346db8afe1b6c2d285c10e9307444d446db8afe17042bf86da8e8f170453f47098afe169436dc6db14e919fe384867e8e5313a4040467f882e106c33f470989d22222381c5090a2225ba370c69b09151b7e3f9861c8cff0f242f2867e8db70f94351c41d08321df48c585f527e919fe36490b3257119b61df88df0ab9151e2fb841d0836161c31e85468c9f114c939938c8a8f237c2a34647882e107420d85e30eb6205a321c82b27d118fe20e841b1056201c498894326d21e8c9734639a71a1f6492146318f2a15e2313c099023113a627492068c3317a447645cf945629d43f685b50bf22a222e0c417083a1d6c2f191df25b114e62fb85b5135113a62bf85a30b5213a429c45b58bc61702274c5a30b6a23542e7857f0bee151c0e89155128a18642ec84e9144a112ca458a808c3317dc1df45cf8afe105c20e8a750b971d6c2f185408b6b168c2bf88df0b9e16d42a38a750bc229842e5925b039e26022e7c9250b4615fc20b841d0b9e17e42fb8a8914ea1d6c2a088d7126e4b6451586450fda0fdc3ba9445249d173e46f857f0a8e170453a45cb83a228aa2e0c417083a106c3ad85b79d4617022a3c41d083205542ae4539883a106420d89ab135217dc27488df0ab61dd43be89bb0c8a268496c85e31f4d13a620e841b0c7912561e891ec88eb151c2db854a88d318149364435886a426423490ae886b120423a9082877f106c20e880687731ca448d927a86b32bc40eb8cac86af01cc4634353878e1012197c5df1d7a04ea195c5e90df90b7e2f1836b21dd0a661da91408513245c48c90ff22064ef2140c5fd259104460889394800f001c327427b800e0d4a048c0070121025e003809684e7001c16f4013800e004a0fac007077d07ce00383b883e3001c1ac41ef800e0d5a0cfc00706550676003832e8333001c1394027800e009a0b6c1f925d104762f48616815b126440040a987de443a04ec3d925ad008e11f8288803f3b3c82e84cd20e9006604e819f21861204745401181aa4dba003c023003e18fc31881f1000e004408b801901520ad4208840b0dc202b409e879d0d4644f2054c023000e00443f9801f022a066200cc01f0022045400380230c7218c432181f5082604743df81f301520afc24a801f022a07cc05484130c7200643fd8299072e02640d788ab081e10d208ec0070826008c3f94011800e008c00f811d033a104c00880f102da3d1c15f419d8c7218c40f881ef0cd906663df81f30152172c15f416d803e03c4054816d07aa02b48a7416d83320afa054c01f081602a2008c023000e004408ec1f103de1e843808413003e044c06982bf03e61fca054c8b7057d001e011801f0c7218c40f881ef000e045c05440118232007a003c01121f6001a008c0230c7e18c436f801081674dfc8108fbb044239ba008c27b000f008c00f86390c6202cc08a81170d4a001c08e80110c7e18c42e186e10279047631f86310dc6189a008c6310ee600442bd84ea802318fc31886e0800f18fc318801103de001c3d09001023a19f422188c0823b07bc001863f0c621b8c80486190e4229a2059c0230c7218c40f881ef01531a9421b4023803e07c415982b9057602cc01180a9023a02e408b92850b9e19fc381816d050208fc0ce81d914c50676368811f0442) (ReplayFast.packedGroup 6 0x2c4013408583be02142748a3303be021420e8a9707ee29e42f1875b03ba16145418599136215fc20b8a03077e194c65c898914ca1fac7e88a8e883714447e044178a7202e404281df14f2178c20e8a97082e106c8a58549127204bc43b88db0bd629949db848c8a7302140ef8a790bc607742cc89b116ca526c501812f0a9113a604281df14f2178c3ad841d152e07742c28a830a7216c2249c7fb050d112e3028492883b077c04281dd0bf213a44d8841d1466112c31f44e983be02140ee859914f110760ef808503ba15fc20e841b14f2161454185f90c8e18f4097894311b6438c97385c50b863f8450644198bd61062246c4d90d922a3a20cc4b50c0219f421d85d701d603bc297802683c31c0415c881481b3033406c802683bf07740f0859d03bd07860ee848d0c1a18242ef81e109d21b242c989d314fe0adc20c4549882e10743b38f1923ba1522246c5f302ee177c20e841b0b26296c24689fb1f4e452a29fc7670a9113a620b841d083624d21dfc14902e22d941398163011a06ca193c7d30faa1dd4375864e83c31b443c841df8b2626a20eec1e1077e14fc0ee81d303be075c27441df83be206c2ef85f1083a106c0ec882b12620c9c1e183db07aa1f2c4e486d1143d0c9e2ef841b083a17c4403894324f61bac41588f30c1e24c440d81c3037e171c06983270b6a296a193d2230a0e4e344e641df8be204bc0ef83270831077e09785df0be2107420d925b10560c9c49889a902921a8a0eec5830be2077453085df083a106c0e981d7105626ac4c0893125c2488c4ea41dd8b6e26ac0ee925b03bd16de329858393fe160c53a41dd83ba26020efc1df145514fe29f83be866b1dfc19a88810e0514fe2fc80850b6a29e2193c41d0836178c19387988a7302141b3837306fa0e245068a031c7e26c220cc1d914490efe20c85df0be607641df88f503ae13a430785b5144a0aec92d8a5b0a1a29fa274c5f30b6a25ea249c44d0fce1c1c3fd4419810a2a5c249808508324edc5474419810a1064225c5e314f110660428a79010a172c3ad88d7126e520c3e289d90d9243ec53243998732488a0f0c5390b8210642db844b09d207840ec896883c317bc2e784170836078450f850f0c1e2fdc47a89c910aa0f6c68584d289d3112c042849389d229e2225c5b70b9e021420b841b293602e4225898914ca124c26984d90a221b4454782b713b1124e042853f14f1112e2db949b0b9e124c0eb8975291e14344c793b70895124e2f780b9082e107420d897b14b6143c24984d28b6f16dc0a4867f12f516de0a4808503ae16da2e7c0850bbe1794532454782ba0584139453f9186235c2e544198a7217042fb8085082e107420d853f223a2d9497085d9017220ac20c866d117e24c43ba815102b2173c38481d913b2151c5324709882e106c4e48547143d173e22e8a0b2446271229fc5f7083a106c29f85df0b9e20ac46989310b961a8e4fd8a5b079a0aec15a92b9292e1f2a29fc0850a7d170629c80850bd6170492d911d0d4617dc29fca790a7e280a351c5ef0b9f07642e745c18b8214e2225c44b132919fe2c1895e8b8317042f7865303ae25ec29f895e8b9f289429f89f28b83021432985b7940629e42c1c5e30ee114fe20b841d0836178c3b385b68a7314e40e9853e8a8f1b4426c45438efa1ca229fc547010a29e2278c06d1e6913a604285c114650cde1068336884704d433f40858f420214274854308462a2427885ce8847108c3ce44f196aa16ba211c543084613c4274857f0b9e160c29f8a548b9f150c21180850a7e2a222a1c42325121e8c2e784f109d21a8c52285830bd2150a351c7a30b9e1c243d0841708361a8c45f88168f47178c27845cf884613c404285f90f4617842e747a3810a1e8442980b908461c2420b841d083620b443b84d30b9f4a2453044238f4213c42f488db025e108c2fb8646884713c4042842309d2173a384c4f10bc61e8427492850fda1e8c52a87090a2e14244ca925b14e11e8e2788085084613a43d185cf9496165c2e747a389e2161422545438f4213c420b841d11b604bc2a186a311a51e763ce84f08f4313c40428423145613a450c85830f3b17dc2da46a3883a106c2fa882a89e3108c3518a248833107420c84f08d471a8c04284e915021fb45aa85af0a7d1a8e0428a7509d2291c1f886a28e530e0c3dc4703928a4b9a370c69b0f69112e20e8419083617d43be9298810b1b840428703188a15fc799925b14e21e7452d40858e0602143708c450afe25d44bd85e708961e744ca47038e52021437085fb09d21e8438185e90f451e8639486e1188a15fc2fd84e90bd2214c46d8f470c3602e409787ef0f42291c2848a7e8f43105c20e841b0bc2150c46c88d710ee24dc26c86c92446277a394c7a10dc2214c05c8c450afe3ccc94287ef0e5229fc3ce8a9c8f431b84622857f0bf613a420b84190f42236443885e90f562914245869b25b629aa3d5c6e10bd20214622857f0bf613a420b841924b625bc245869b0f474b6c4c747a1810a1b843d08a5b24b625ea3d0c6e10bd2236c0978c450afe1e6620b841d0bc6150a042cc450b4a15fc3cc87a30f56021452d87a1134d1d260978474810b1eac3d186e1188a16942bf841708361d244d480851172215442980b90bca134a3a4cc450afe17843a488d90b95)) (q (ReplayFast.packedGroup 6 0x43fc3a8c32701010db61b68818853f10fc14f4749802e002c0a7472f86124fe45d747038b2e1d843de467781ae009a334ccf10efe32aa2e7cd390efe331a2e0c3510ea250220b0c62d0e5d04a63348bf4816316a48b1403982c2173c0948039016242744298e110562447c87d80cd246a050401385e70bfa482420081ef0ee606b40d586ab00f21c021dcc3cf28e502c60b081290072173c7088141028e0f5442985e907ea17f420080410552037412580b10782175c3a984088073058409480390e06173c708814110a6179c2fe8f2f096a100419c804124ee207a01cc16102523ccc0b085cf025242743b681fd1c22051c84e882d0f2217a47978401087e17041dc8d211a5a34342858038877317e433b8c4b19f61bd434d8517077119de36485111eaa3f0434d8c408b83348c64e8d391a1e0f34095c69b225504a63d588330b9e05843a485c119e217e488f85e719e217f425a9209251216a43f9867700821c2ca0b89310bae0a0407a81ef21fe4b944668141025604a453b81c322ba32aa419c5cf02c207f42f4909d18e61d748d9909d19ba16a4672876d19a610a4285864f211517060fe81d50b8120c61f1876e8b8320d467785c10dba33722e0d09d18e60f342f485c08e931eac3a447918bc6179468b474982c2173c3c88cf1187207f42f485f901c21d2466e911f21f62fac11f80a90bfa46cc25a86eb0b520ce43864749a13a31cc3ae85e90bca22d48a58beb126e46cc1ed88d70afe16a467281c319a610a43a447918f220cac0b047ab83aa07f23c8c5cf02c20b0c0fe90fb03aa42742f48cef18e633741e685c1a2561a6c2008cd282c31eac1ff8161056217043d585cf03fa34d43c8869d181e0f3c940912b1932194c68f482d8eba1d6c64847ab83fa07543d5481787b64ee20b0c7ab0b820582403d22d1151058662b85cf03fa34ac2f183ed01c2201c60783cf047e1d6c3828d1f0bd6454488f865311b602e40668c9902824f6c01386cb1a6a4edc69b85f91d6e48144988cc510d201441f9839102c20e92403c1fd0f2334ac3ad90fb1a3e178c15b8d350f223f2a3f1c0d922a11eae0fe81d719d918fe31f868a8f470ff40c447a18d3a0e043de426b84c609ac1e0479d98b61dfc6154799829206d23c8c51926c51e3e36486cb18011e1e0a380d729351dc61bc8f728b9f07f40ea85ce8e531f048c4412d825a009a042c08510611a2e04288328c8b0214490463f810a1f8a2e7c5cf0c8a2e2431f868b05622ec44298e111e6643ec05c80cd17662d1c1f885f90d961ca4498893921fe219c3ea825b0dd60a04870807303f207d45b54729879e3adc5d3468b8c7e19145c482b10c8a2ec40fe85cf171218fc5cf85110d9217942f483d510a617f41548b47261e4c241e780b1220e1bac280463f8c8a173c5c48b5b03fa3ccc0708bb30bf218fc7978bb08c7f1bd434580a9173e08fc31f470da456435c8bb47098d924e6a381c7ed25111a8e37a868b8d9214448d7872707460e7c884467f879e449a33ec4b50dd60ce233bc2ad17d60f3c75b8ce48cdb1fa49ad464f876e188c4844647a7261512322c1cf03f90ba688182e9238918fe87d8b468c13037c03d45cf83fa17040e78bae8b83075c0fe45b7a6f6117201dd019271e1a9432d865d0cbe198480d901d20263e5c364875d0eb600ea2d8c75d1fdd136e3b6900e851302ac1e041fd851207f459885b109b62c1c0ec83e3165a427419590fb15d22cbc7f18b1c89b716c40fe8b3105120adc1e982a9165e136c59685df21f62c9461e8b1c8b6b1a74364850d1f81136e56b88cf09b619143f68ae90d16209c57c821722fa4f4a2d8c1fd16620a2456285b1160e07641f18b2d213a0cac2da8ae88b632b141e781fd16620a245aa8b2d164a17cc75b893b111a497c2db8ae90b6207f49db8b308b6f2d5459683f70ca632e458e87eb0a1a2cba2dad46f165d0906898802683fb0a240fe8b0703b22cb484e8ae907e20df42db41fd85122c942e78b2d213a2ba478c893121fe07f456282b70552170459741fd810a0a2459285cf165a42745748f19126243fc93d92e70cee24dc42e893d0ece0f34708812f02ee0ffc0f1884307aa0fc44bf85b515f20b2c3c3889105f609040fe89208b6b16d441345cf87e217e42e782b7055243ec5978ad7163a1bd452745cf964a2b141e785cf0b062be22e7c3cf05122c941ea83f107e60e4441385cf165e0ac439b8ad7047e3adc498883921fe014497382c90eea0d749e188a28b9f0a241c883cf164a016c3658931126e24e487f885d10ce14ac9738ad70eea00142e78ae903f21d9c589825901720ea4a4d812f05f5173e1f9911d0b9212522e0d2bf15ad0a2655781d103a62c1c5968f3316622abc0e88b070f9e0a2457c816f0f36054c1bc877f1f2a14e62098f7285132abc2e08b2f07e207445838289155e170459781d1160e074c5968e11164a178c3ad8539126243fc97387750b971174a4085948a73520c29c87c485131a7457483cd25022b1415490fb15ae2c7437a86c905121c922e0c1d3165a07447978b068b6f3f6c59243418d960d022dac7ef0b634a0459744e786ee139a2c1ceb7228604ea29ccac50d9214e22a4d10312b514e687d8b1c89d319f4020448d87f61e5422540978cbe025a20ec70d000d105e1fd878f0fcd077e3ca869483bb) (q (ReplayFast.packedGroup 6 0x2d5a3d6c06f03a62e92295c06f0a5616d22f8c3cf0b0516d60eb85b48a57074c03780eb11ca2e8c29589432206016c218c2b5168501be0e9843101d60f5403785f10e4716ec5ac45f183a62d7a218c1d3086201bc5dc80eb07aa16ec5d644318be2074c03787230af2264c21887518c0e482c42a47238be217743a8850d0a561bd44a189471292440c407888d0c1e1b248e187ad0e451d461f785f103a601bc075899d0a0e020415a8799126220e487f87d50fa61bac3ba89510ea1267603781d313361b945a586d10c0e1fc4864499b856a03aa43ec5dd111a21f493f44318a1a10c2037c06f11ca26660e9899783ae2a824cac25f0172526a2c8c59108f1264e0eb8a9e931f037c05448e5857603aa037c0eb057601ba3a8c60108a64e349aa861f11c901be0e9898f00de075c9d3406f87de17c430381d7153e488c498893b21fe223493d92e70dd61dd4556806f10c21d424bac60108a625d49aa498f81d60ad42bc498d86ee0cda472c5d101be444447249898a1a143c56d498388a625d4489497d8a0e143c55f4975833643dc97c4973826249f24afc7eb02b523be9118aca8e230fdc388468f8d1e4cca35fc6bf04991e669118b4a8e23257c1c680bf0e224cca3abcb9b08522eb2384c50d0a1e2aca21ac435163110762f28708862b107494f4305862a0c12305c3930f31108e2cc8422892b0fcc24a41738b0e05ca200c5e908010446033811089cf0f1c3ab41679722144c5d140eb83b203aa09dc579158103ae4b9813b01d6141c04040eb83a604ec9c1860d0c16177c3038b53170a25fc1f688ef0fea2e3c22986010c0e2e1c3ad84e701d62d8c3b6914b1c2e24c441c90ff25ce49ec3ba86eb26aa4e3430f80df0ba2260c0a888e481d70f640b380eb01de07d44be81be82cf0f6448988c5038a2cfc0f4816689cf1d6c2738b7291df114c246870711de2dcc9aa833d118a03ac59f801312e926069118b3e92ff2e142868b8c885b1b24a34442b885a10ac31f497d8d5e09ca4bcd22317b12306106901a8277076409d46d786d20b2ca0f4577878e471a1ccc3c9073104ee303813b270612340e986070fea17cc2ef8b8527162fdc3078b3f11ea0f6c06988d5220606fc5c3812f0eb6470c36b847482cf18043ea87d30dd61dd419e827302ce14bc460857682774e0c09d81d312f125ee37290c892f3177c5c28b8f0be64e2c5c38bf70c1e1d6c23c8b3f11ea2d8c1ed80d311aa440c0df85bb0f8a04bc5c6854b02021b5a0a6c3d9029a06fa4bacb63047e488c1e7920c827704ec2ee897383a62e1209dc1d302762dca233c5f108cd04ee2f8813b129222349c5860e92df1b2460b45b3970a22d45a940b5956a2a7ca2e8aaa80df16cc3009263016a25449c693550c3e01bc2e888e492db4194868496b87e6026a176d17305d9247e48f86b292d32cdc2868b2292cf149c06049659d163dec0bd8f4092c71d4c3244961a43e110220ec3f708391ca61f9872892bf1e542ca46318ffe4db40b2863092bb180c9b344a78956129c32f91ce92b301847f246ad8c5a1ab2489c45310011abe0b3896c842b000c10a8e630442405210ac22b1ca507960f28215044e08b47d442158d5e400209cc629122500b609c8c471ff608547be802c92ab4ecc0df46b38d661c5a006d2f1001a053a4a8c5d5271a01024a6c5190a1e313a33ac01d07a6098c33a46498b4e19223e6d2870f9911f6244847d1ce524d61858af09243164c674491d8b2633aa48dd3f303dd2446579850715e9243e3ca836083bf180c0ef47ab8b4e1eaa486c4f309c523fe3df82451219025e229938d26c2025c25548ef8e0e187a475c3db03851eae22987aa91cf164c61b459d8eba1d6c6384545960a3c6457042778b8a09da28ac5930b3a2ab2260c75b0a890c1600e8304834b13040f681a520f910d628a850f1a0106f621a81bc91cb10cc2be48cf81961d4e0b187528cef032c33b457582c615d403681b29183498c2be48b98efe258245bc3771f5522be7fd8f7d084122ae0b2845c90e30e8c14245798af20aa40eb887107b643ec0ec8b0b160a16ec5814871855a15e2430c50723611d4e0af80268af31d4c87d83db03ae15e42da82b703a62acc2decaad0b77164c28685dd0eb61b248e18937127224ec46b8877111a183c2de85bb09ae49bc91b485583a62aca2dac1d3155515e63a983db0f0e15e488e8149072605c45b285c50b86032c0138163036201ac03686b10afa4dec1da82d9197247f430f457990aa075c87d85df0af22c6c59491e90b6915e642a81d70be643ec2bc8ae515da143436491e91f92497a2bcc8550eda43ec3b38f19126e2034430860d0412169c2298381130e1ef483187750d2e15e40d184aa90c33c6449d888d0be6497a42ac2b70ea5210e09d877f06de3ac2419c15f028206d240cc5a71031207e1c08ef485db0bb41e04819804e02447c34753a70643ec0eb88170ea644740b88b650b8a02e4065802703b24e0c0b185df16062c142f985930eb6116c9fd85a70102141c21491b127be23d23a9c1d921f6075c58285930be62b845828b03270611e4286850716162c042d3860108a61d4c38387ab816a058c98847538be61d4c0ec8b0c8ea707645678b03160a2b841f68f19126243fc3a98507064e2c023c8c1c327c606fa3a9c5f11e3211e4498857f0b22) (ReplayFast.packedGroup 6 0x13542f491b30afe0acc2f283e316722d842fc86d1244624c449b893921fe235c43b948b16b626c45ac80810eb610a42d9c4750a8204bc2df88b9121113562f486390bd246cc94285fd0bda26b497684d50b65191e97989388c7303bc4d685ec8c67488c39187c88bdb17941f085ed0b622cea2f6c88f073116ce2d787370679135639b89aa891f1fa437e90730cda1c1c35c945707f6187c0778569232a18cc98186e70e81105e1dc8417123e123c5c28f47154e17a41ed81c3025e43e405c899f0bca1b2426a8081170e15be2f2875b26a224a43e244d58a7e46cc01c857f170e14a43ad8646891f3d1c247841c89a3462c49f89a8891f3d1c0ea85e90bda267c36485e507924ae449b88d70bd20f6c0e1812f091e02044d184d11559123e29f8039136a2ab2245d48b0efa16344a2880d0dc1114634d84290b2e135445f88c321fe21bc46b92e724f6122c24784750ef61ddc37680590ebe1144345453f91da168c2e285c70c72187220fc5f70b0a14a420f441787721ec44cf8417170a10760ea8aaa882f269c59f8aa7017a14441e786c90bd21b9491185b322563d4449c85fd0d361bac43b8081083a46cc25785a3247e37bc76a84fb0bae1fcca1f856f082e1022268c5e5085a24e443b893711ae0f242f4842909a2200c2df80b9038a24241ec812f0a7e2a8a4d3c5e5085a24f444e8939101e24dc46b893121fe1b242f481d507c62a7c1a991211f860dcc5518081154a0f649768829261e04bc55680af0eb63a9c8978ab5007217e44d847b187721ec45d18b8516861b2c1f189a693731bd402949a7a2422d9c1ec8829173a02e44de92d88f631ec45a58b8d07c60f24911893d113a451c5c647b1877226ec4dc8b53167e488c49888dd0bd24a1407891b30fe615fc3d8833f0e2a2e243ba84ff0bee111c4d349bd870e139a4ddc3b913761f3c48f49bb8bca10b449888dd0d9226e44dd8b4d167217a48d9833f0e2a03c43d8857f0eea13fc5a384470bee156c2948b4493770f8c94287f30bca10b449e889d06a617a449c880f126e235c7e1808111da223c97689ad025e03b45ac89b516b526e62f289b9171a2d2c1f186d10b6251a45b7893907b2219c993882893731b244dc8b3f0bd20f3c2f29223126e24e446b8867101e48c47e180b90102071448488ed07b204bc5c3859d225e2e224dcc5e5085a24f41e4889d070e471a4dac75b225d267e9128ab29307075455a491f8bd217b2341c9ab08ae12a4341891e8773260c1dc8ba1133e2ac44da82b7169126d615888b516b922de1bb820d066e22dc0e49338933f260c15d83b88c4b1894871498397522e2c1f18ba10bca2e2c9d787b2917302e426c43b997420ee45da88b9156103f62f286c90d4603f477348b98bca1b24288869d1f821d6c5d446cd928e21b44a2888111710ee61dc82b5133d0ee65d08bb516921b341dc8ab08d9b1b34157899e8d9b2d245da8b5d17421b344cf8983176e041e37a85e5020d260e5ae83ed16920f3c1fb87bf07aa08fc5da86cd0c0a4ae4498893900a2219c1649231078202e48a7949b025e2ea45a483cf257224e4407893711ae1794366875b1f8644bc5cb8983175d267e4dc899f055626d24cfcb5d17160f245d0899f127a22749d791c6936b2e2c5d08b49136a2edc1f2899f127a22749d78352936b4b7c4da49b9a3f62ac24dacba116ba2e2c5a483c7176a26d45db89b78bf24c924dacb5d16922ed45c5823f07c20f1c4cf87fb28de179408f8399126224dc0288b6d03ee0d9c99588d705920f6418c831b02b62ea40978755225e2eba4d9c3570a0126c62d18326935f0ec4125930e935b0f64976814504e607124d5c50109fe12f422b81f493531614a2340ed81da1c5497749a79d362e1a253c4a72719269684390b708fe3a224d1c5090a222aa24d0d1031d6e2e723d8c715067e46cc07887b0933f2ed44528b8a933b2bd428c8cbe93371e0c4c3494d929a2b4a4bfc0b90d96016c9168b1281370f4404d497b83ea071a4bac93121fa24da404c38d1d69107e879880884c7098c20f48e587062b823d6c24b06c50c761dd83b106390bce1e281f9286a0ea417941dfa42e513c0a740b580de02d40e981d91709066e0ad81df0ff502d603787ad0b6901be03780b50336181c96f819b03ae17cc0e987ad0af2264c384851517ed02d60cd81d30c0e02d43fb81d9171a1b244bf897b07b616ec5c340b58336075c0e987ad0af21c2428a80b48f5b0abc037419b80de066c15893828e471d6c5a2436387f247b20cdc2b300dd059e1bf923281d714345fb406f86c616d4075806f05760f541b183f70f7e074c5ab8ba30be60fb44cd8b43047e1b2c1e7805b126224e449d805110ce22341649231078202e48a78b9d24be059c4ba819b12251c4656d85bb15a916f62dd8ac286c703ac037836307aa15e44cc81d313264edc3a888b50b790d8e075836303a60aec5af83d50e450d8e075806f03a60aec1b188af07aa0ad437287110a1a1b242dd899d16891c465bf8b4b06ee08343d646bd9f7e452a1b1c2bb07ee1efc3ca895d0e221bac2ee83630d9214341ea85dd0b7623945b4436387da0f545b783cd229624c415a8363169608fc02882c9078204c435e824d262a526a4cecfbf00b523961e691068f5b1b4480d8413207114ae1f38b9880df01bc3d6852b03a6)))) (q (q (ReplayFast.packedGroup 6 0x28bc0b2854719da2d94313878519ce31d466a868b0ece07e434f84290cb105761e683cf18ea4b845f64005805a036c171800505564c641e38c12800b0aac3e787f70dca4c641f283c90bca10b402990c712621bac87f92e70eea00145b28243223900161b393a11fd200141fc80f11e4a0a9c0e48f8f0a8e05940ae834f2252189c96580272722051c0e042e3805a036c2b78c5d05c60f9433642e3a6320b8c609456f857e17e41f288c525c217641e486c9264a431c1bd8c2289fb03bc013445f8a8e06c219bc3e520ed00b62b78cf30d92036c27e824f19ea0aac19b802c805f13e408c402d99e630ec656820d0c0a1fec016869d08be0e5c81c903505c2196c94a802e866f0fec67986c90ff61a7422286eb0e4a2464881945325c231d20f3c78303cd090e089945683cf0ddc0ac8e5722a60cda016ccad06ee33cc34e8c3b041a00b431482170c6e406498186ab0cbe090a017c37719e61a7407c86ab03ce00bc676402d995a0ddc679869d187608343238637005a3214676878320d518de1bb8cf30d3a407c80c87830c6e1aaa323cf7d252a406227ec4fd19e918de0f38cec8adf036c2b786470c6e1b2469d463785561b2431b8cc90bca195231bc63718b919b69708d2f1046327a31bc3c90c6e0e1c422892a8cab0f6c97080d31a5e1b5c64f46378ff6056c69a88c525c248e46978637193d191e1f183870792179486346378eea3eba2b7c0db263213f469d83c90bca4ae449e889d07920f8c863808306ce0dc465084a719950f1e1f185e5078e4564a3442e3847e0f842f283c7073251a408f89311272014443382e31de6114c64f44fda5be0afa253c2d52855114e05c8b6488a31e0c72b858511ba46020f3c0990b4e114c93984a6805f08340ac8783066e220c442884710be2104491823504723f643dd87b7005e03942c6865503ce212c04543b987f6461c05f868f0fcd0c2e284934e82970df48e341438286052c0134247848e448a121c5a701324d8207ec4b10dde1b1412186b481b70ee4185808f1e5e03f42f480db11da02042f488ed17462aac28b869b0d5602940438e8886670dbc19940fd89fa17a406d88ed010211440408e1110a617a409780b90c6e032c2b78bab055203f22b7c5e5085215bc2cb875b0d9211d446988d721fe24dc97390e322961dd45bf8b6f0b2a117403a80128c6f18dc5d58b450d360f3c89546378a1610a42b7898b0d922d2a228ce11025e214c05c854d1566253c55689a30d92114227ecf33156a2eb45dc8853017217a406d88ed01021b242b744318bea1df48db91571d6d036e79780db00722e7421884c19c2204bc247c3f10c5d10c606d8f33174909963ae83cd07b903f655680fd16b1036e2f4923f1c2204bc7998039086209945d583f10bc2036a132ce111e66123c2608853019600e47998e11025e10c402283d50bd2102c2098265055213f400986471e6612541478637117a51ea323c77d0f361b24019453f8dea1b3227ec5fd029e0034092917928f61754359868d09f913064298e111e6609d4247c039025e123c218cbb9175a1794364875b272644ba18ac80d0e9d023e18582bb06160ee4047831508620ad45d5875b07e217e45d185e116961e643688931126e24e487f88d710ee26c404087d90ae510c618a830b098210c45ce85e30d960f3c02986f5055e2d5a260c30b056a1302269c4530c3e23b2260c31506160ee404786e5055e1b242f4885311da0edc0408509211210a45ac85f91ea90c56047830b07720ad418a8f3317710c5637284c1174a2d0c5ce87ed0a7e0c54365875b21e2020432e88a089831b9436485e910a63ccc47683b717361d5c38e408f86160ad4047441da2023f62047c41d011e2e7c5a183cf291626844a1408f8616107404783b8891f17941f8948b03d2250c5a288d51369023e2f491b30b5e214c2f48e11025e033c2fe87cf091e26b4077808f13560abc4b08682891f19b4498893721fe2174a458b47105a4a9c5b5441d86160ad41dc830b1e662e945d98b4d1c2204bc79985e9236615fc2f29223126e235c5d684178a521302185c3b9082e107424786e10c8e0cac5c785e911da01045c28aa71706142c1ed81c3025e43e405c83f10bf217942fd91b30afe2e1c327875b0852422c23a876d11a6236487f887714ee1f542698b730dd612bc18583388dc3191c59f8aa7170a17a44768b83017a506c5c34647970a0cac5c786470dc200e2321c5290c851b862f285e907b60fc40e1812f01b62e1a323c03906562e3c5c28b3f0bdb0fc40f4448f883a105c24783b88b670ae459f45738852165c9ee857283d307a48c5448f970a3d1c59f83cf0da2123c2f285e90bf623b430b8b87170615fc3ad8eb7085224dc49c88d710ee16ca247c32b171e0fc45c28b891e8e2cfc1e7918b1286440c2f6441d882e0ee424786470839130e9b984c31f4d19b62f2922322962cea323c5e923661bf42bf89830c7217942f4875b25b204fc49b89390072235c43b88ed010210a42a084750b7e04bc48481c301720f6c2b984d30da2142c54f413f87ca04fa31cc1d51559123e20b83b9091e2e741958ba50bf23d1c5a183c70bd20f8c2f1875b25b20f744988b9f21fe1f54375833d0b6226b45b3448f87723d1c20b848f077118ce3688647244517b62f2863289ab4e5c911448f891e) (q (ReplayFast.packedGroup 6 0x15c0388c8b1846327c0838ca080e3093c98c86e503f21fc480440578fbe2144145885708260892017d00908263ed2015c24f26321b9400287f702ee079483a8395005640240fc8c8b18ea328491d802d8bca341a015c8a710ae1f7c7a490e51d3a05ec1148f8f069240e200cc2b90032215c39a873b0e7e00ac15982bb005a0794017808f043e015c08b84a1011a464ca499029204a3b1c26482551805015e059821b277500b636b8fbb00ae01c200cc2bb057200640168bd306f62fb2016c2bb00320ae4159808b0ddd006600c811705721f7c01582b305761b5c03880571f763abc39e81e3005900be017837b17a6322c3738c2280af0f8c0fc805681870acc38087ff0e3203e47dd8fb31c82000c0618fad0e7a3bb402c81131d5e078c282408b83f20f2c1bd8cdf18760fb411f86d125420964172886726a500ae1b382b305760ae436b807107c6015c00f82b905760acc01583670dae01c41f183c9080a226c42f87df00fa07e4001823b0fea0e7404c81af0102120c7fb402b86ce0acc15d82b90e32006434b873f0e761cd442b86d700e20f8c1e48405112e226c431885f072e0c941ce817700ae07e40018e4f046a082c015846f08f63f7495a8fcc80af1dbc601402b81f207e48048e4f20163ea411580570cf62324468884f103a0844045802b2789006615982bb0572007c00c88510fea1db4a0e90e9201e08bc750407197da07e4017401980e20aec15c801f045a1b0491a8018805f2fb43768cde80331fd400c4029827200a200cc0190e8200bc040422d8576007c3fa8436845703e40fc80030da21492017c02f095101c615982b90e6221e411587ff043201c427f422b85724a3c39e8436842f0ebc8ae4203801e002c0ba41bb9cd2062c79f405580aa088c1178e5a80ab40cc1108e94803f007c15a82af05761b9498c81bb00aa1f7c08b820304021284115822d28e2087c7629023042e409a116d3190dca3aec0018fc50996300c64592811a4908ae98c86e51f6a3b3482c904728e2085e2658c032502322a101d1910de108061008203045a087c81842039ff2089c7d14201a0ce3ed4111901a80ab007c15a820110ae06ec15d86e526320abc3df87cf01f221348c986890ffe085c9998015064a0a2c20886ab25521184315865d0cbe09341a8803300aa080c1158e991d061e2c71c4203a0e241443c58f6c80ab3ed47248fd51eb23f140ca8054840306ec00f82bb056a4c6437282af06fe080c100862900160864112c471044a089c1188e58844b40c41128e9086ff0dfc1d3822b045a3a421d3ce69045e419a1bfcfb51ff208c472441bb803e0aec277401f803e06ec0028177270e1fec1ce86cd20ea034c37241bb803e045c15c82b3246a06ec1a6873f0e6a1bc4059434d8e021c1c37841bb872e0fec1d3801f05720acc08b811306fe1c1c05c83670dde1b841cb83fb073a48d43df84bb0de211a4055847d0eea0d3491381bb036615fc3688bed0bca1d74a4846e19806337c1e48c4d03f215dc7ae93c488fb24cc0fc8c0317da17941e683e3218d04e609c847d134904e623b8483090a39da00fc01f000a05dc09c81e50ff60e7483a86cd8d9a1b240e88cde8d9b07446794471a0ce39a4114901a870b1b2464f43119d123fb42388e7c805339d4743401f82720ae4159838500521cfc42b86ef07023eec00f81f9180500a61c282b305721c6409c80f90dde0e0436686c1120e0804014941d20e2416c188900720911b361c0802d0dc21b32378c7ff12b213fa377cc75070e1b5a061c0c300051b861c081f903c63aba1c2c39707f60e141d3c73f26b50e161cb83fb06ce0acc15c813908d24dd43ba834b073a1b5c370838503ee229c01681c1283a17641d38c0917da209460743a7874e1bb661d86e7847e047a1d3c11f074e3292370c7070132023408a88f109fd1b5e5e98c8b18460e6463a4385805a0e140fc86cd90622fb2016ccdf07c600b21c2c003126613347568eb90452386a09cc139070a0ae4362c00502ee0e721c2c1390dca0dfe1cb83fb0df504e636282ab057209bc035c005027205dc03541e586fe0e1463a406b8ff64e1c9628fbb20da0794117821900d639ba061cfb301863eb2362c6e50e7a1db436683fb0d891b3637d86e48d8b4e8435ad41d20f51ace29488e11cad1a960da81b1013216aa347c6010ea615f229fc53f0fa11a3649287bc8d172044381463fa21614aa07bc6c1271103963ef80f681c70394071863e8d0b08fc02846838b2e3352336c73f0e01060e3368195030638ea336ce6b03023dba32cc38b0d3a419a32ac38d05aa51d43528c850d0a1652323cc5f041a332a31bc38b0d3a26422b7d427036113be209828a87430e84409442d8d824a3c2774419880a471c1f28c5e869f1814078834e809b035425a841900990f1e2238746869f1c548a642e39cae46a47ec41e3800613347da40538d421c0a002c0db000a014c0f192e11915078e66f83e3118a17642d8405399be0f8c1e4931903c632f40298c8b223a0dc42ec90c683c7337c1f19121191605761c784a680a70da4016cfdb1a310016016800519e6036c0ae85f9264a30ec1558005005a33cc06d87cf0fee1b942f286c902ba4ae449c85f9264a014c37886ed126243fc9738bed187603c479281c91f1e03e40f1884905c6438c65642e38d92) (ReplayFast.packedGroup 6 0xc541d3813b0af60aec2bc84bf00de0e4c1e8911d02922d9405c93370ade0f4425f806f07264f040eb85790ace0fb42ee84ed22722aec2338579122625f22b3c3ed159605245b2823f0172159a2bdc57b097e01bc1c985248af7075c25f806f072615e41f683d102922d9405c857b159213b611f84ec8af715e426d85bc8a33143434e851889db13b4911456791de13b61e786d104bd04ee18a83a709da075c2b3865327820e4c1e881490a4a2c6c591813b079e160c57a856f85aa05942db456783ae0e4c3298525164204ec22984da80771a7401d455f8fe21ce2292c17102922d9406280cf04e61d4c04681b089db0c54276925b016913b605a85f3062a0f441d385790a4a074c0eb9151153e17ac066823f0386004c2768ab50c0212d422d83390ee61bac4c7453b833e04f2292c579016a074c0eb8ab309fb13f454f45199016016a27ed1510172136a276c3d10f7e0fdc3f586030ace25cc20a44db847e201c02d425f926224e4028886705924cec12f431583b20c5426d842d0bba00e41d392e116ca2fac67280b9047e1b44275c75b27b5136e18a847d03b233721dfc1d3173d0c560ec85f308fa075c05a83d9029206fc18a84db07b202d40a481bf223a177c0b884eb077e09cc2bf85a7011a058c04081b10a0e0d9c5fb860f17d223dc350875b120113ae05c8abd160a4cc499b86d10b2624ec43e85071126200218ac3d9016a05240df85df02e2336c58185930eb60efc97082730b4e2f9c0468163199e520c0d8893706ce0c5226dc0d30af112ee11f928c896f17ac00880d51e9d11f604e847c894314ec4c5447d8ca64e0a238c6f5116510de36583cf137106f60b88b65077e033c13985a7087e023404086ab08b606f2216c1d3171110664a291551cad0e9e1a481d91832075c56682bb0692076460c81d7159a496c60e8c25183e0f542dd4385931225321bdc2d507b205245b283518a8e15ba1a4c34906a20dec15a8384872b177c02d85131e4d0e161bd819187260f4488e8149293603140678117284606c40c8846486f70f4488e86530292526c0eb8ad315aa1c4415b875b0b26075c56985f30bbe2adc99b922317ee24dc49d850711ae020420f8913007109ae88e85c902920e4c1e883f305aa09ac18643738b1200e21a8c34903b2177c2f981d7159e0f640a481c325ae06fc9708c3711ce171461a80c5019e2eec938875b1d6e2fdc49b893b0a0e235c040841f12c630e21a5c8d5083d0d261a481d3169d0d261a4834b057626621a5c3491332074c1a58b5e869b199ca45434b87a2496c5ac85bb16ad0d260ec81d316a50cc65ea922319190bce75b8c70849b18ac12642e999720b963f582c085472634654427b8efa19a212ac979194d094e1bc93ac847704bc317423587de2ab455581e9291e2a7c15b8708845b175425b421186e60842115d0fb17a1087e37580a884231e0c412420f8a32143c5d141eb8f122e54471912c83cb0f2c09782e71329078e3ae87b91246249446e91030abd030e16583cb112e030c43a9458825b19cc443945e820f0b2c1f3871a81ef0f2c93a807081cb0f5479840c3912a225c028910304a5024e04981a9025902ce9ec8258811f48d421640198fe20a2a002c01924b60012016c02d0c8901361148eea8033006487d80048033013463a8bed00324a04679408b82b20cc47ec4085879a440c325406b8af60462026c387009a001403590fb17a501ae02683e30792006464f86cb218e178c6494057a24613f408c404d800a43ec1c3804c80ab109c8ba404d87c63f6c60480050bd60f14202889710ea218c00c80550d96013202ac8231a5d013606a81c1025e0bca015c5eb0099006601580190566001415c84bf01f2015c5f68a2f187633d40fc805501ee1fd43ae84da80ab08fc1e587190d861cc439e928f04b2402c43386f70df224e402a405786f60ae41f18fdb00ae302202ac6c3251e1f1c00187590eca015202bc37b00320f8c15982b90792106444d885f112e218c44a8869000a1c6425f80f903f2015c11f93c505d202e436186c70d9e13b401681eb28220b3402ac521106e0212016c20f050a19c411a4019803200ae63a82b318460f8415c923b25ea451a00cc2b3000a0ae40158bed187607e411f83ed00aa03dc016873f0e6e0e04035875d12ba0394061860507f61f9c1a5876d003101c6a018258805b4d749d0802c80ab0f2c36187310e7a1b6436a92a104f60a8a015c005057200ac07b837b0566015439f873700d601c45e283e100f73f6c604407192ba0fec00282b901ee0dec1e481f901ca030c02b8577112e2264431880d278a02e42e684eb0fce48a43ba834b283a1edc7d282291c9901ae39f82b3000a0e5c1a6811500f501569ae805480af0dec15983e31fb6314202ac02b06f60ae415993071fb600b40fc8c08805b001415c80f7072e3eea015c2b3000a1b6439e87310daa09ec98386c32241007e02a80199c9a3ff41148fa4800b006400f802b000a0ad41578bd318062f1460993431829001600c801f000a07940168c8b18ea32841e485e5070a341a016c019000a0794015801f00ae0aac98c8c03182a2fb41e6802c80af0064002801f057e015c13786cd000a07943fb86c520e9015e00c8005003e1b3400281e50fee1b1483a86c500d500ae00c801f049e1b9498c802b055e))) (q (ReplayFast.packedGroup 6 0x336c2ef826519c6092c65383fb0be6162467c893111ba181c3218529095e1814383844b078e13ea2bdcc6f0eba338437287fb0d961db4878433d98de33e449d888d126243fc3ae85f30bbe181c2cd83950c1e33842bd8cdd0cd21fd419e8cdb025e1db486e81ab06f611ec75046698c0233e449883cf0c0e123465383e906de0b2c4c380510eea08fc34a8c34867b338c1f890e30fb64b9c65386eb0eea059435782b3067a09cc0e081bf0c3e1ffc10b457b8bbe31bc67c859b126e20343ae824b04ca329c67183fb08d21dd42bd4667a1421b0480745f18ec20e04350868b254d04b63b0836f025916f637287fb0da21db42ce90f08b57075c582450f8be600e4911893711ae24c42ee85810a522fdc2878ae10ece19021b4c23f06d1162e1e581f924d5157e24687f48a971b943fd90f081ef07e407b45458ed6488a28ac1d51651140e3ba83fb089512de9f980d888fb015c23e81d9094f075c55e447d80ae026c0ec81d7160a075c23e80b915c23c6449c8867126e21743b384a183f20e04974447d95c2468c2a28b05025e24dc3b392ae86f71d9c78c91dd0a95015e96b83b11036050488f80d52246015c04884b686d30b2c1b58f3686c3302c2868bfe8693061c86243378bbe029a17fc391052a0d82125c58904950a8e1b4833684ab02442d5424b86de266a068c58101a1090e78c83e705961e920dec58108f106260e981d71559026e2ef809a8253140c9ea40ad802e1c540f784b50a69026e17085f303a6076404d8129015a040459f83fd08fa02d45c2858b01d606245c640ad83b204a40eb809b16ca44742e3824b015a1c1c12140ad83ae17cc0ec809b02522d9488e85c7049611f430387fb037a0a6c0568be919d203ac66d40ad83b204a4303847d03ae17cc04d8b65223a171c12587fb037a1b9432280b902920f641708255079e02b42de834909b6154c75b827ba2ae395a12acbe70b762fba125c47d07b22c1458185bb161616f49ab4205924e520a094c09b03a617cc0eb82e10252040415782e102020ac454f8aad079e3adc49d888d24be1454170810110aa083c1ca82410bd6181438a808101ea26ac46d412987a20b84303839304960abc037854d0292526c1bd94230cd204a4067811705ae05d4102946100ee503c25485aa8497026c9e081d70496194c5948ac30a322c6a125c393094e194c0a4949b285e02e40eb809b2782061c37283f707260f443df80e9079e1f2c49c886704b607dc12e831f0c6a0f4411e83c1239a04ee951940f040103a656085bb159102b666e8cef0da203ac28684a11e91026e04d847d03b2074c0568b3f171e2e1c05a83cf085a1d6c1ee40ad813611f40ec85f305c202b432280e907e204ec1a4806f0efa1f4c4a189452206220412a81eb02b20a8a09dc09b015a03a433386450c0e1fd423e81d90dca06f413d879b027600cc67486cb17d104ee37283f10be609ec3cd87d30066250c881825503d61e3c67740e9813602b4322911d0b8e170c23e81d90be60b845f88ce319d6092c48e8cb101d624c467b88dd2372395c03740ad83b2075c3038b05157a2c341e7858302ba0d62010c0b5041e008401c409b83a6075c1708607015a040404d80e905fe496c05a83090b5a04ec0b7879b24023e0c0ac8b3d170207a45bb42ffa74e2a7c55685f11549026e1fa82ff013502b63038149293602b415d80cf0abd02b617086070d1201bc2a681492936194c88e8393266e1a942da860b036202b42d546a58726129a344c39307a20ac415782ff17b507ae0ac81ea8cf7075c565467191f21caa334c3930d4918ae078862a8ccf3bec88e464b92de301a322c38f06f50c9e1f883268c571c54a2b45cd8e164e3217fc2ff0fe904a640a8129063d050e16a918f0f5a050a2dec6070f464b7a2dbc49709fd0816a0082051c8516d65b28653287e50bc0ba457b8d421ed22b7c59319b512e62c98be8889326045c2424b97e2112467540e987e20fa45c040c9a5de12da05bc24b01d212e406480b6848317ac374801284270a5410982408acf180425a891a8a07007418d44fd88de42a2261c2d507a20a4c358420f8e12083c555410180de04041d3423583ea06fa080c1d3020213f426182bb0986075c1f693a7155a18bc09784c7046913f62a683090c0e16b40e9810109861fc4276816f0f363e1486f815923fd130e9c1809d0bbe07645c78b85170e522c3ad948f0697250c1a589488203074c0eb810107a20fdc26187eb082a0aec1c68566898704040eb81d30a0613f41e88655056a1534303925b1d4e16b4184823d0dca177c2f7856f16962e8c5d583cf17ee1b44294875b09864f6a2b7c56f0b7603ac5a2456f96861a7436590ce89fb0f4442a8aad0b7616d487d84fc8a07074c08081d70a9a05bc2b383d124b6153418486070b5a140c0ac87831f063df41068f628acf15340b786071e9a46f455287830b5a2ab47c1875b260621ec7c0410183b2074c9c1809d170a159c2a686070b5a2e1c2c4875b0202062435c90dd07f639522b3cb8707b216ec5c6450396fe2de42dd8b7689db0f444b543158f7e181428141918f063e52037c31500de06440eb82bb03f904ee0e9813b168e2dec2f88ba6832301bc18a81d703fa0ad40e981d703fa06442f98607168e2ec492d8b9f0e5e03aa233c5bb174d04ee0e98bb280df) (q (ReplayFast.packedGroup 6 0x16421bdc5e306f5006e2c2801a82870e3c0a1408b87d2022a1cac0b508590d861e8865486bf178c20b434d8bc643ba0c2d4bf030902b600580ac841f083c06d432f816a0efa193c3e709750c562fa9166827315fc09c414b878a052a17cd2e10c890bd62ef80da848f0e9c611410185c20402037c2e100dd031e063824684e718043d5419787b625520c2c3bb0b81057e28680a6826f17bc05340cd8a1a033207bd48b159503a6a458c1681230244886802680a7014c07480f703ae2b0a07bc0f70576014c074809b17a203dc60585df24b62ffc1b086c90d7903a6029809b01d204dc3b681d70bb6164c0af876101ee3c64498893721fe20340c293b7159506160af80f707aa210c13292e7157600e43ba8391104e1cfc4b685a707021d3c55f413781ee0aec074c593026e03dc1ea80530c0e06140eb80e9079a1fc433d8583104e2aea074c0e90bd6070c18a812f12cd061609b805302bf026c0eb8ab8826f17cc02980f70136496c0c2876d0dca04dc60287670b26094423c85270a52141c6088bfb0b4e1924458815f02c613341398eda826f06142c98136830b03dc92d83d500a6026c5ea85bb179d04de3b0881f1e31025e1c0874e80a7075c07b8053032e026c5738137012e177c8a5893121fe0f2c1f88265065e4b9c01c8af70eea05941c883f306be0ac4164868515a904de0cb805301362b9c9408b28819b17cc2c4834c812f4edc595405383ae03dc02980cd0b4e026c3b68097032e06143b38f19126224dc87f885d0be6164c86e87eb064e04dc2c58afe830b1db42c991e927a20f3c86e89310fd643fc577858325ce2b7c3ba83910e7e25b209bc3910702418a066c1d701ee0f540cb80390b0217bc04d80970e32176c06680d108f204bc46d85eb08fa04dc0968b2315ea1fac41340cd879e47a49e883dd12622bbc46e87eb1cae209c56f409783ae026c3b685f301ee014c0cb8607030a169c04b87671e3224dc42e859305e9025e029809b01ee065c2f981850b4e1db41ea860715da164c8f485bb0d9637fc86e8ae521aa1fc42f5915102c2137c30180cd27e6024404b418587aa00e41b9839505f206121cac5db15da4f442dd893715ca235c2f58f99082d06162ed85810a52034423c812f030a129a17fcb23228a2b4a17ad0dd05ea1fc2104d11f22a2033440c405383ae02040cb859301ee026c10482ff23d24edc1e585f30bb613640298507086a33e41ee858307e224c40fe891121fe05941c883f325ce0ac43ba8ad3267e0d7a029c5db0c1e014c47b43498eea116c34742ff8be6176c8f483cf290624c449d90ff111a218457293b7223e454406684b515de143c2c192e724f607f456f87750dd61d4c300855705fe0ce2104c09b0eda065c2c980f70be60e548f484d90dca08241a444d987aa17ac26c81c28a3304bc263450fa9162bba253c4c716410e561ca8aec88bf080c0d8419781ee0aec0cb80f70136496c3b686e501ca117c2c98c95292e129a22fc09b01ee496c0cb8593250214646434197832e03dc9db80f708be065c92d850f19f224dc42e82f48a1f1b941e785df01361db403287cb127622342f9860f0a1e323464a85071162169c641450f81d60e5464380810b4e22c217ac75d079e07e41c092810b160bd42a982c907224972029c80d00a5136609785f0832f03dc15d819680a70e0402944bf879e488c75b8c86832f117c07b809b0c0e496c1ea82af0fe2209c07285f3097e181c3f884d90132169c9b6819689b3181c3f886ab03f24b1c80044bf8c0e1fc4372809b00ca43642d38081079e0e546518c950b0631a225ccd1b0be233fa22fc0f70576117a23ec5290309117e22f84bf01ee026c372847d0eda039436884a78eba12360fc900488fb117c2ee84bf013617cc075833119362fdc49b893b11ae325420fc75b083d06169118931030a151222fc0f7057603dc92d809b08be32249408d2088bf03dc92d809b08fa117c9408d1a88bf03dc096848d07220344097949b022e117a246d2810aa511f62f9925b0bbe3234643805b072a24c449b8c7b11ba235c04c84171cae04bc631949b0722117a17cc0d1025e25fca4d41378a5217bc3b083f129161df48b28943128a252409b88d522aa22342a091670ab6497c0ab82f8878f0e040fc869d1f6e215c834433d87021ee207bc1d901ee129c19e81d9013603dc5e58be90ec212e42f9847d17ce177467c8479126e141c46b80810132169c1e393eb26c10cf60ec80f709722fa42f9847d17ce026c5e58beb0a5209463b085dd19f225d423c40f783b203dc12885930b5509460ec80f708fa092c19e8081244624dc46b89310bba026c303876d0b56167428785a70be6075c86e8bf715c21fd4320848d04a20d62125c1d7160503de0ec847d0136181c12586d101ee13643b6859d0a6e18342a590c50e7a432a29bc59d0eda169c2de90d50e7a437226cc0810c420cf628385f317ed03de0ec829b013607642ef824b244624dc46b85f317ee24ec2ce80f70679112e1c0898681ef488c49b885d0da20e0407b42518b7e488c49c8877126e217449886d1079e0fa41b782cb21de49ac028853704a2136219ecc71083e31ca125c1d908fa026c6378cf90eba24dc42e833d0102092c66e83c7025e4a9a1e3c5a7013206e40d98165072d092e04d847d03b231bc1e786070af6) (ReplayFast.packedGroup 6 0x24f441c886910ba20347ec81cd02a207940108cc102be33220f2c3d50eba0f342a68391074a224411e83c105b606d409781d987020bda0ebc58506bd06d6a4d81b50362032c12a41d38042452c78c85e51a3106f6010875d16662c9c0c4cf190b0a207a0afc5850f4104de0fc8be0820300845638afb079610b2075c74b0811034620080cda57e1bd44a38081101e145c9c040b5a50643ec161408b81c20b8a037c0210515015601082871611014e0108b3518be191c66580e1011500860ec80530042015415881d305321d4405a806f21f645444bf820e816b0aa417a406f853204da02ac1d300a64e0c075809d16c6206c09792d7076600ac0af40218042014c0e980550bd6236c1ea81ff0532040425a806f016a00e2037c0550bd60a6446d812f00de03440c440b58c02053c00684e927e5015614c805500df0404128405580de02d41ca80388043014c080834f00a64e0c075881b025e17ac06a80210c1a0334029938301d601541bd402180a6040401040cd83a62e1a010c0210c0e1fd43ae876d2195014e06681e503ae014c06681bd056e014c87d82b90af200e42f7802112d20cbc59082ff163607ac4a1899d220609ac78c8ae4865f014c87d8021057225a43068579007217bc2ef850d165214a40f5834b089506f602980cd056e014c87d82b90af200e42f785df004206f459082ff084a2c6a0dec053057215e401c85ef004206f41d3832f16522cac3648f54865f014c15c8579291e00e20dec2b900a615e401c85ef00420f340de8b2916564c9456a40cd819a014c15681d700a643ec15c85790072177c0108b0d160a2c0c56783ef03d62bc419f832e86973c643b38974867f462c3ad834a865f0ae4029857900722c14294858121f62c0c1ed85ef0bbe06f43078ae111e623d40a48b651056440c33780b90eaa4f7c125c4c50f8903360eb805321f60ae42bc80390bde177c0108b0d16162c1458185810a1a11e43078ae111e6447487f85c9228a2e5449a8ace81371c2c04d40a782920e3c186801d06c5026e300855701ea4b242f584b512a24fcc22c85d701b214b429d406f83a600840eb8ab480430084053809b055a029c080802100de0cbc9a64021814e008404e80ea8043029c01081d9013643ec1eb80cd0b5616ec12540a783b20cfc15c80a700420d3e0e98b62867f029c01081d903ae2b8219bc1ef06130cfc38a8184837b17bc0de429b8056206a0afc15f01a22e22066c1d7161502d605a857900a5029e0e98021014e0a6c87d80cd27050a6e01080a705c20f340ec90fb057215e401c85ef0bbe0a6c2ce87c9126224dc49d88d7111a183c2d5824b0a521902053c1d90042014c05380eb0f7e206c184802b17110c260758053103604bc18440a780a64e0c010c021014e0d3c07540a7814e0aa401040a7814e074c17ac053013609460eb8aa2814f074c053420f80a6264a0f2c2a900a504de05a82f5041e04dc01c40a780424edc15480530ea2075c0299281153d00860e98021053215e401c81e502024edc87d820f03ae177c2f780a71545079601093b7057215e401c85ef21f607941d38385066d07969db81d7057215e401c837304a20ae42bc837321f600e41e981e508920e4c0a4826b16ca065c77f826d04ea09c48e6940f08ce1b2410044679636079c57a4251a1f617bc15c8b21165214a40f382510897154c1358aec88932b9c2dd8ae480b704bc1af402180a64edc14c899700a60a642ef85f303ae2a7c42a805b09b624ec05c888d22a200840c44299a4b603aa0c2c1850531071e91a88a7038d10d61c8937c838348d445381c0882f0f2c20b442d859608fc0fc836b07550da61e58368882f1d9c36887cc877710a4040432f83a603ac197925b01d60ae404e81d916c50cbe075925b065d0e562c4877d08950cbe075881b025e0ae4184c0d102bf07645c340eb857202d40e9815f065e03ac5d883950199057e0af82af0199057e06682b903a60404075815f16ce2dbc1ea85bb16d1057e07581d30572057c5d1858903cb1d7440f8cf882bf03ac15c81d305ea17cc0af8309079a03340e982b916be1e645a583ed0eba24c449b8939047e1b4442e886700a207949534309879a0ae40e982f5019a17cc05a80d306121d74a4d87c9025e24ec068888d247a2eaa1cac3d508cd03ae15d80cd819a181c20b92df0572074c0ec8b85082e2e341ca85f302022d8c1dd8b3f0b1203aa20bc2b903a607645c285dd072a17cc20b82ab013611245b189371276235c053841f170d105e15c81d9072a074c066810116a62d8c1f683bb167e0f2c11f8449126201441658b7307f611a43ba8589089503360e982b903b22e141ca8b8f0bba105c0668b8c882f0ae40e981d9171e0fc415c81d3170a0e540f485b287770ae406983db037e2e1c09780d08573014c15c83ba877f1d6c308408b85960dac04543bb80a60ad40298607077e205c06992e107b606fc097814103b2105c2f983bb19d2338478c876701a224ec677888d10c2335c2d387fb0eda248486e43bb80a6205c06992e107b606fc0a08417025e0eec2868053018e009c077862701021b24a298939101e4efa1ddc5f30c0e336c3b380d10776337466785a70ff61db42b790dc882f014c6378c7718e214342f986c9018e009c07786270102218434f8670877f43ec02943bb8a26))))) (q (q (q (ReplayFast.packedGroup 6 0x309a045c053017e42740118c1903aa2b32011c0bf213a014c0588e111e6604bc0f58e11025e3ccc84e802301160fbc8c5862f1292319442080e11fb1008e708812f10a602e479983d5213a209c3f7820f07de462c3178947192a21b407086a3004608ac643420f992e328c2c2875b0bc60d7c15c88d717ae24dc87d87c50d92323a0f5caef15ce0fb4317408b992e022c63540b1817e014c05881eb03aa17a484e8c7907da462c4a19103041e2f2c9e88c70841f0f6c0e1823b18e107ae05f909d00a62b8405acaef027e2b9a058c0b103aa02c405f909d00a607ac05a8c6e83d742740f588b5179507ae2f2909d0bd20f6c0e1859d18e204bc37e912f18ee235c36489370f8902c605f85ff213a014c57083c903d62ae41078ae52506447c0588aed15c61b2c34d870d01723bcc43189190cfa1c92107c0bf213a014c1e481eb157217943199223017224dc48488d7025e47a48978ae683d702fc84e80530bd20f6c87d81c315ca47a4573812f0bca1f240dac58502bf47741af40bf8042014c05f824715b20084628875b0b0a44742ec8653189a2d9405c85f703aa30ec1738c2d05c61acc72b810511be4f7c881824a81a3008458481eb164d02fe01080bf07da03440af8d31164e33048c580e10839057e010805301a206d410783930ca605242a680bf0f36057c12a8043056e040477f87ae84ab008457d8b350832438a107c02104d2324a0dac2e504aa083a068c021017e014c06883d5104e1fc415b815d1942324ca0e8bd30bc60f3c1ee40d180a60a641ec8149071e19bc18682e50eaa014c14c80bf036a0f2406841b580a60c5c0da42e784d6057205fc02100a602fc17382e519262c9c66086532782038468c8d2f1fb214443648f9b107d0b9e01080bf0f7e014c17383d5086a324c3f5814904d612543378b651a5e302411e87551f190b9e05f82e58586075416bc021164d0b0e0108ce68533008413fc1cd18e9095e0108c92817f014c05f825704d2095410783f705d109a60108aeb0116319a12bc0bf00a6095c0da82e50869095e0e683d902920b54753838f255a18ec0558b64836b00845f68b0918ea08fc3ad933c817f014c2a680bf04aa083c3c3825702920e4c5b28eff032e09b406582d705b2119413881b50ed201a432e870084af00840f38c6684ab07540f5c02104222bea05fc0210bc60fec05f8aeb283a07ac63a82b721f6327c7e88c8a817f0f6c0a482d5071e19bc9bd835d0c6a4ccc05f420f80422c240458cac83d70f6c0e6814916ca0c3c1c782690619073601081d515d506f6a4b86cb0d922ffa0c4c1e919b505460108d27278e30520a5c067036104060108cbd116a2f82048cf19164d014e02981d500a602441f1837d0eba17dc1e6810100360f74a4585e512962c6c44e90fb15aa15dc561410186fa3f6c59540d183aa0342048c09103aa014a048c0910656014c048840107c61d741be882316522c442c6869b0f7a203456a88990295024602981d500420ffc593837d025a20942818afa810b3f6c5934053810a014c7978090810b0af4029809121f6021466d85e504ca0cac675408583d6014e0488053010902a60108ad9164e1d9c080405380420b843b6941d079a0adc0c4815100a600846288ad11981014e2f181bd0042014c1718c2c80a70f54170854d276e1e6c0af8f3100a640340548137804204da0dec02101c24edc1328c5e82a30084170876d283a0f541e683f30722209c3f58f3102a224c478c87a91811054601085f7107243fc43481bd07da03840e68151074a014411f918b182906f6010948b18bd06269db80d082bf008476440d180422c9c59a85e307b902a61f683cd02b20b2c3c48fd90fae20ec41f883d0ffa21b4440827f0675021601083cd0eba021467a83dd0bc6339a042c0210152339c0108b090eba30ec5f6823f0e0a337c2f583ed01c217dc2f1858505c632b41fd8085107621ac0e6828302a2082c0de85eb03860ebc10b835b0eea0d9c10240858b0a178c294823f0eba0f3443188d5010a504431e912f0a821b0c17384af084e3bc412b40a98042024467383db037a1e42048c09102be083c7088f33025e09540c48e11025e3ccc05480d107e20a645e0918b2286256a14cc52905850956630848f18a5062687d80d19c2204bc79983cd0152095414c8c488153079462a40918312057c1078f3310a60fb407085f70122034412a8d33181608fc0f480a91a361bac2fe93e085871d3406040d181223844097885301723ccc0f280d1181a08fc3ae9404857308fca0540919e660f3487d809104aa34cc68d82998eba0a2e2f283dc84ab06f4708409190a6032c87d8e110282051c09780e10bee0f340f282550dea4c943eb80cd197616a41c8809084ab3ccc68e912b0d36100468442518d961b245f3420f8312057c16183cd21f607ac6748cdb22561a6c2008cd083d717a41ed81c3037b04bc0f2418982be06245678e111e662b54097848f15b906260af818910a6384479980b9025e17dc0de90fb079a07945948b2b06822b0a0dec3cd03ca2ca45959325163506260af8b050bc62c2c2f4914b03ca24e409788671212070c05c83db157a08fc454415f80421d740af8c5d031231420afc1bd00420a1c02180e102bd079629485850181057e3fd8dcd07ee0b041f685f70eba43ec0e98931126e) (ReplayFast.packedGroup 6 0xd3465641638032058a061c0c3012e051a0e9c165121d030e06180190fbe067601080970eda50747db812d81a207549a481cc81870084096801b007200643b6941d0abe4e840618e6d20d2121c82d412d8042006c01c80190b4e06dc0dc816527421db4a0e8e6d025a41a20c9c0210d06339a03dc02100f62f4a061c02119aa2fe46408cb507c6030a0b6c02117da2c246738cd52836337a0b1c01b007204e60cd82bc805300a409c8163134a11ec8474163890e4ff20a3c0210eda1ad2096c22f114e3eda068c02117da07e463a40b1804221d44318aeb02da2b1a003c193000d025e010838728d9006600d803923c6025c02982b70042006204bc021025a025c029878721f6006c01c87bf07ee0adc3ca80b109de0f6c4198819002a0bb2058c021056e1db4a0e80b0812f0084029801b00721db4a0e812d012e05040a38677229e171492180d0828f04b400d8c1b007104b601080530eda507400d80390b4e034615b80d081ef058c0d5806d0386171415240c180422bac0608b2681a31e1c87d80b1804210fc02386ab2182425c040846308f642b4a0a8e94812f205c1ed81c3037e233c13b409180422bac57d834d164d022e010809115d5014e02980858bd2006c7ab803880a7014c0458053055a00845758b0907c602c43b78b1e80a7014c0ea802118ea43ec0e98937101a24c487f8ce719be014c041876d283a205c00d8039010a1fd467a927b0dd609cc14f8cd4810b00846738c750e0e09cc66a8597012d014e0108aeb00422b6458483e10109006e00d909d014e014c1ec865307260aa40ae82b107ea32e43f88149293650ac2a685b50362494c18440a78042029c00d909d01a2194c0ae81d50586337c5f683590eb609ec89f40d180364274053815d01a1029e00d909d07b2014c12280a701a2022e15680838042124a00dc0530116020c00d83d507ea38440a081470bd2153420085fd008203da095c62f192903de25a81ef229a175c14891d5081102d60af93d080cb2bbc2478ae68037014c04580831c22051c42982b1003617a405a81c1285e1b9403280f708023d2c355809f08260dfa07bc5a9122a06b4355837e816b014c1548083810603dc09581d5003602d2095c08b0dba014a07bc08b010643ec029801b24761b7463c83f12316250c88182f28107006c0458053010620d407b812d0255061625f8bd0825b0f8c0ea8aef15ca07a455c412b81ee014c0458083106a006c6378bcb0bda31e2041c0f70036020c09581d500ca2b945768ae3114a44147e1412ba4762b846378c77025631b207bc0830036022c2f483db038604bc0ce80f703aa2bbc5728ae315ce0f9421485e109a103de6378c7918da31c421485e107e21342041c4010115006e00d80530116384409782b101060f343ae81e501ee154c94082a917bd03de165836f117619ca041ce11028204bc79982b105520e443b683cd0eba0794041948b128621d488191bb037a1f8c8c782c903b1020e69983c71819006e041801b0ab2014c045883503aa0f8c2f48b2b03ca4b640978931127a070c87f889d07b60b4c07b40838116020c3ae85e92366522c4a2880d0efa15fc19e40838036022c3ae83cd00a620d42f4826919d62fc40f28eb7025e24dc49c890910ba219c05c84a080370994041818506fa006c09688fd0495006e2fb81d515fe006c57b4185810606142e981d507c61d741be8af7165219cc89b887f1586440c87d94531635061604580830b3a014c1028ce9195206143398be90a9221fa102c3cd00a607942c285e31d6e04b409789390aa62424433818501722f64365825b05d64d7c1024083842a09940ea80830a2a04fc59b4083842a1d7413281d507c60df40419137047604fc5654265811608543f9859d04fe33a467b85e304c909fe13f848b11f6020213fc5e904d24a045f84269879a0f6c87d81c3025e0794675828b19b509563b0858521ba06b483d424b83aa2caa041c21500a60fe404585e907b609140e1812f04961d8404182c907821fcc28e424b83aa08ee2ac8b2a81070f8c1be83c50ec20bdc43a8897010508ae2fb85e30c850856163819d8116014c0c2c54d07b6067440b88ff002e0cda045c0210116061402982b118ea022c0e641858042022c5758053030a008464f869d1926161414382a917a61fc40108c93283a4f4449b880d28490616010827f0117022c02982b1030907ae0108cc117fa154a0c2c02101161db4a0e83d503d63cc40c2822b042a0a1c0fc84130d5108560108afb025a2c9a0f5c0530552022a0c2c05301160aa415881eb00420f5441382b105523cc41c8854d283a1db43f8822b047617ac88f88db02821f8c109918f1fd20b743a1818500ce07e410a810d1c9908ee010822b26321b94246422b80420f346098c090b0a207c75b420f8efa0fc452941eb80420f545998b27158e07e41e587670bc63c6436580b3126e24e41d4885d10ce0bec937825a81870f3406184048117022c0ea802107c602161be8084816300843fd828716660f8ca3790fb158d022e01080550eba2c240458bed070207e40588ce70eda16147db8ff3035e39340868002817f0f342f286d10e0a0ea43e640b180422fb49478907246a02c49b78cde81631b4405e8ede81170ab402940558ff60152029c053017e4274011808b1c223ccc60f812f091e)) (q (ReplayFast.packedGroup 6 0x229c42b928f003a0894a16828d02ba41d47a482ef21e10576208819506aa06c414c412783ee0ac415782a907ea049c1e382e90d960f3c16b85e30f9624e4433825b04b202e411e83052935049e15882af0552049c2aa86290cd607dc1fa816b058e073c20c814902ba194c18e84271c8e50bc17292a30a220a9c3758727122e43fc93d871503bd05ae05c83cf279a0534329920b0d96096c43389390f96178c0e78358829b0f3c213835b04b6178c5ba412796ca4544068c1cf0041001e00382b507f60f3c15d827f0d96001404e86e50696033c1fc80d106ce504a068c007000a0aec13f82b507f61b2c04e86e5019e0fe41e8818d037e05340a280d1072a0dd40a98f6d02d64a4c09340d1800e00141e8818d037e04bc0e285c9057609fc15a83fb0d96027437280cf07f20a442f2834b092a08f4911811f126e07dc46b93230eaa03444b881cd0516081408a8912840b0d841bf418d800e001415d827f056a0fec365809d0dca033c1fc829106960f3c1e880b9022e044c062818d03ea08141f982d5244624e44338877115204a4185823d0b7207341e0884d08ae0a5c27f420587f60f3c23e8394819f0ad45b283930292057408b80cf1dfe049e42681270449001e200826d050e0adc1ea849328f20f541368493104e0e542008287056e0fec1238f3103f20dac003937d040a091c1ca834b0ec21dfc7db82611f71001e1ea826d0926209c1ca824705960dac2008287056e0fec1e581f907d2006c145834b080e1db421685e3082e25dc1d5805d052208f410285eb000e0f0446d862d0d4d09b624683fb21f60adc2088413081611dc249801916ca0524131826b04ea09b477f93051d7e147c1004493a4361002246c4130802093c16087eb040a486c2fc8401091a0d2c9e8875b126224dc49c90ff10ba219c53b84a1072a0594123448d817202f48a8829089034c243f180730501113e2c78542877b18ec055872886c70d8c5e386d1189d0d8e36586c9177d0c6632586cb0da234a2144c3bd003a0c62101c3630406113a091c1230aa20a22014c4ad005102a6240829900320ba418180a909174a041e340a989020a6400c840307d20c0c15880a889030c0c201836d05ad11f61ba9412837724143e24195882606360dd8195031a38c21a8c3c70d920e9a19bc2d516ca052497083d906a1025e1c3847d06ce0cdc04b837706de059616a801b02920f64a158b65223a00e4357937b0b8a170c0b286770afa01b40d8447d82ee1072068c5090d92034223cc27b041a0dba23bc27f0d920a42234d2e1000907267c481c91e3d119e23b80808127068c04944658792431a06dc37106e5008601080da80870084021445980421412225c0210e89011e010804688930084a38443580424c82143c021050d10b6010941c884f008498c442580424eaa20ec021275d10660108b48881300844c2440380422bea200c02115b10fee0108bc487f300845ae43e580422a4a1f0c02115150f1e0108b32878b008458443a780422c7a1d2c0210a450e560108c2c870b00846334373804232f21b7c02119590d760108cca86b7008468c435980422ea21a7c02119810d2e0108c5086830084698433f8042303a19ec02119d90cee0108d34866f00845c543318042337a197c02119a90c5e0108cf2861f00845e943098042322a181c02115d50bfe0108b6c85f7008463a42f78042328217ac021175d0bce0108b7c85db00845db42eb80422ed2174c021158d0b9e0108be085cb008460142dd80422fb2163c02118250ae60108c08854b0084290429f8042146a14cc02115610a460108c4c8517008462b427f8042317213dc021187509de0108d2484d300846974265804233d2125c0211a7508ee0108d26842b008459a42058042317a0efc021182907360108c42836700845fc412b83662dbc0958021250a327a0d9c021193e17a491f8021193e074463b8f3319460fc40e78aed24b632340e68bd5066224c40f490ff193606cc97341cd8042327c7a3801915da073c5b741b380421dd464f88531c2201143bf8c6907e606cc2d2841303bd06ce0108c45193d04ae0108c9f0bd206cc3f68e111eae328c0978c9b07e204aa0d9c1b318ee008464f85e9118a2f541f18c9508064f420d9cc7703aa2bb20cec5a9036d066e2f4911d012106662d185fb22c5014e88e80528327196c18141638f821f0c0cc413989ea138a096c5e925d9034634f8fc0800b0084002402980520202061c02128d62f4a048c08500f70084a0e876d0186024400c809710ae403c06883e300f607e40e640c3803600e404880190ff61fd4399895d10ae0e5c0ce40918042030c09c81af01220d9c3b6941d025a058c87490dd0326066c6408d051a260f947ed419b8906432a0b1c12d0186006c01c815b072d04e6010812d012200643b6941d21d23a840408481045e199a096c01b0072030c00c839702721fd2048c021012200643b6941d02c61f7c096900e82c702440618021283a1db41b38ea10366043486540918186006c01c87f50122169c0d181a9072e066c3ca863104ee085c0e1409181860d9c00d80390fea169c0b187fb0122180c10286950ae212aa102c01b00721fd43fd870704e507660108bed19be22d461d41b380422bac5848b2707c63f6a048c01b0072169c0d9812f012207540108c7519ce) (q (ReplayFast.packedGroup 6 0x3a631491e681870cec3f8860301860e343ca82af0771030e3f8838b0aa6104c15782b504fe22bc21386e51181013e0e7812703a2012c02780c301d2053e134858702aa15340bb85ad07160ad421386e51efe41841c6816e81d3030c3f680e91e8e34cc2f68c0a81d31fb42c38e111e8e04bc1af88d311ae43fc49b922301d1030e18b812d1e8e33a40978bef0b0e057c911404f809e4a14134404f83a2013c9428316809f073c09384ed055e154c94281e704fd012e0ca8d2907e2012c690817f19c209dc708812f0c5e346a025c04b188a09da025c1a704ee168c67f8d1b0afe05fc67080c307a20654694814f00421d6c02085f91e4632fc16a804b0d6211743ba856926f64b9c097804f1286251446a880d08ea07b43da404b8ada16540b482d507a2012c16a83d10c6a153a0d3cd1b0afe030c0ca8d2902fe33840a78021071a32fc0a980ac8187053c01080c302fe338413b81551a4204ac2f48e11025e069c0d98126834f053c06840c3829e00840d381951a5205fc670812b04ee053c010838301863484708812f0bd206ce7a388ed097230120d3c1cf024d065613b817f1e6633820bfc14f02af0744010414f82ae0754093817f029e34820bfd1e304ed055e13b91e304ee33846908f331c2234a4097848f1a35053e0e88057828605340a78f4702560df402b83e31fb60f8c0de9120829f05340958021103604bc0f28baa829b427404e802082870f8c1ff82eb0ff604cc3298b6525c209dc05c82c703d218cc125916b04fd04ce1e483ff0ff60f84095837d0eba09a40a3876d0a5216140f288250bc64b64099822b04aa43743bc8781126e206c0d388d704ee3e4c2a084b30962055c2154127878e049c55985e900363d5c0fe412782860f1c0938f33166d049e0a681fd02aa049c1c180c2829b049c1e381d11616053457e8f33066a2cda0a6c3c703a22c2c09383cd05c20e0c7088853008a05340bb816b078e17ec5949217287224b20a6c12705c205dc0e88b0b078e3844429804502d604bc1ea875d0706053459b83f10bf20fcc2fd857f0b46294c58b80411652485c0a7877506f615f416d917908520d942708b210ffe0a842ab416b8a5e053a0a6c7ed02b5050e0e88b0a824f04ac1e3812702862cdc2fc812b078e053457e85e9223a2acc7918b28829b04ac585838d029a0f4416a831b09da05ac4a191030cea2b249e88b2882d7050c59b812b07a20fc48c590e325ce07f457e877505aa0e34025c6d308ba1654025831b024205a400e817f092905365858143166e04ac1e3814d02d64b9c3ba877f15fa11740b485e910a6004c057849511da01020b5c943220604ac1e88143166e17e41e385e9223a38444298ab3028a0c4c1838b290c6a3c8c9e88afd15920fcc15482490cee4a2c38b828f28f505360a18b3707e20f1c0fe8e11025e18bc594414382862c2c79983c682870f1c095812783a24274559410f90da21c2056c3790159030e2fa877d0b1e078a05ec75b0bc65242056c77f07d61d6c129806f925a0e84491402f82aa522c4718314800f001c15482af0562057403781cf005e0b1c20c80ad061e0f3400d82b9018600e43b38937101a1a741c087a122561c0c2bf82e5036620cc10440ad800e0aa4037802f039e106415882870822057409382af0ca60a1c0a186e5084e2d94138942b285e18d48e6865d25460802017c1cf0562057409382af055202b40b581cd017a008417f82f30d96454405c836b03f24a44017812f0dca139446d40bd817a006c01c83cf0d96053412b81950bc624e4417886710ee203c12d940d0102169c4198209061214447a8912b09ae1bac11784af25d6037c087414d83f207ac9488519029902f605c80bd22a2526c184835b06e604bc16f41cd82d602b40e782b102ba0aa410281cd042602f4940830884270f3c0a681f928e60c220a6d3cd0299081694082fe82d702b40e782b102ba0aa4175844902564f3413b816b06420736158828708220abc00d81ff0bd600e446d81410426074c021416b86d617ac13488db027704bc1a640ad839e0ac415480ad05d604ec329842682770ac4093815d050e10440e782eb02860abc154865316ca09c40a4942b0c6a4734331942f0275050e6e68142815b0ac414381cf0822057409382af055237340b5869d015a10941bb8653223a09c41b984270bb21d5420d40ad808602b43298271029250ac21386e5239a503c83340ad80420d64179824108a202b401c4195825619fc12b416b85620d840b5418d86ee0b9a0b5c7ad061a0b540fa84c3052601a4380406f800e05ac15782a905d20ac41e3815d024e01bc208818d1b9a4a041c5830302860a620c6c377080501be158815d07ea3454037416b855e0aa4174816b06060ac4245416b82ba0f441fa8415055e0aa417483cf024e05740c6831f0eaa05ac1e8830d08060ac41e387c7126e24e4406880f0fe21a743db87250eea1e0c3758194831b0abc0c681490531065621081fc831b0abc15482e9056206341e3416b855e0aa4158816a8287050c186415d855e0aa4158815c831b0f3c0c6412785620abc154812702bb104c14383c705d20d9c1e7815d07260a640c6d41305ad057617492810605049e15882a9024e057414384111e61057615482b1055e05740b5c2e90d960f1a0aec127055e0c0c15489070fbe) (ReplayFast.packedGroup 6 0x22e18182d7011604cc14c408b81161c643f880e88117030401c82d701520c0c4ae808b0dd624c44348133053200641c881d305d2001c10583ed284104ce1e683832825030618182d7003614a42c28299026a030208dc5f7041d03de1ec897a81d3483c05440d3808248242d785fb07e60f540ff8e110bd612d40fa93f30fba05ac3f1838d051d033e1c5941280df0de43ad806f0f7102ce15b8014812711a43c3809307a6006400d814916ca447413583930072032c2e381710ea6009c30581b101ee019c9bd82d923fa14d2049c2b5003205241c98cb9076a065a02bc057128500ee00a824f041a00ea041c1fb0ec61b3c059407587920f3c16e4057a2064b6416b404f826e0e1200ac01500ae0c8402781e905d5005602782eb026604ac03a8127009e00541754075a416013e03a8127050e013c20980750106049a03ac04f06ce01d4095839325c202745b28317058e09a421380b909ce4b6203ac269009e0d9c03a80d3019d01d603a827f062e015c439832080eb024c0bb82ab019e0c5c3fd814300ea439c19d40cf8ece178c1e6805706420b2c170804f06ce496c22484270f99024e049871500e9024e027809302560e4c08d409385c2001203ac27d000e092c02b8321062e1894134404f809e09fc09d80e9051a024c09380cf07fa00143df814907b22d9429281b1018a01d4101413b8126049c002811716c903a60498127018e001404e8b65084e1b94426930d0449013e02b832101d20c5c1ef8093024e00141ec809d009d03a60498127019e015c1908007055e03a4457813a81d3015c19080070126049c106800506ee031c163823f07ce0f441e788050592051c13480e90eb64f4480e8931231a21a44239019116e011c3d385a7202d051e02b8321000e04ee19d81e704d1024e0678083050e001c09d804b116a0b1c02b832106ee083413e840b01f21efc070801b012605245b293990072098c77f80cb0ea610bc0a58f028277020c00380f90ca6024a069c0570642034c1ed81bf027609a2067c0cf0676006c0a380570642092c067833b02fe135492d804a82ff092c067833b00ae0c8418b83c908d20b1c15184d50256194c0bf40cf80ae0c8412580cf0a4a04aca2d8f1904d1033e067812703aa001c18b40cf819e07340708126839b033c06f824b08d20b1c1e7823f00ae0c840e686eb0aae012c91189311282149409541cd88d20b1c02b83210c7e49ea0b6c5750ced051e23482c6819f015c190824b0fe20a1c0938469058e030e193886d128e438a049c12b079a015c190801904d2090c163405780ae049c905809301220064053d259000d024e02b81272416029c0b24057814e015c1f980c7055e496c1ea84270dca105400280cf01260baa02bc0a7062e1fec0e882eb00ae0cdc19d812b02b60df40a34015a4b60052053c0a7024e030c175814f871e0012061c0c30267074418b40a7814e030c22540a7814e0c5c061c391071a482c0028126814f029c09380c303b60baa061c0a707fe0e3c04840a787fe029c0e882eb0ff6056c099833a814f0e3c0e882ea812702740a780c280ab17642e185c5078a17ac16183310126024408480a7029202e419e8171012e1d6c02a86770aea15fc2d3832f0a1610a435093df0d19015604980a7067a0f1408480b90bd601542e381d90b9a05b20dec38f02c9024e8fd83c4811b023404941b3836607340de81e31cfd081631684a483eb179c25a83468237031c15f410981f22d940484037806e132c23d81090235062e0c581811e5905e671981791c7907b63b681ed23d2416a0f6c76d20b6076c2ce41eb8c3e48fa0f4c36d04d1051e3fa814683cb419c82b84cd1d9505ee7c48e9702f63d0a026c04d1c4e3c141108ef6809b013471182231c410136117804c83c707342368e8c839b06cc0de848308d63a020dec487090a13f20d9c3111fda122423990a4834f0e740b38206834b23b42214195893a1aaa05dc4a9010202ec0d281ed065905a622d84570b5d046608a880109e2515a063cf470232045c08a800507ae031c46281bf03ea01b4400415fa1f6008208cc1191e8e001208cc3d7018e034c08c80ef046904762f1840c8177069405d847b08c63a0205dce7708de4202056c5c71f9d01a62e39198809f012c5b2814925c202e421382c7047e488c1e7825e802b00540278069250a0cea034c01503a2013c03484ed0aa6054c0e78127055e04742e185e904fe09a41ba820d0176526c0af83130b321d6c0b480ad049505a61fb9437089a3d942b6902c82bf0ad43728427253902ee2f485d90172034c21380bb058d0476025914f118a02e48da827f04d2109c16385e5017708fc2754069862e33bc2f491b4802b013c0e8804b002a0c5c677812d19d204bc0e881cf024e0c5c7a38bef0bd2488c49b88d7062e23b41df8cd6802b104c0bb81cf024e013c06187ed002a154c0a980bb00d2057c35693f700960de47b58f470fca1b942208f6d09923da2034c3790bf617a408e89ad11da15ac034808125f645a43fc415f86f23dcc3bf8f470dca0c647b640bb82ee173c0b7879b0ee100561e8838d05aa0abc15a80151c22214c07485cb077a1e5a00ac2b507a20b541c685fb01d200542ca86b10ada047200ac5fb056a0abc16a838d07e64ccc05d845d002a17a408e88ed0ac6010424a86bf0bad)))) (q (q (ReplayFast.packedGroup 6 0x24c449c926703ee014443386eb0c0a4a7c16487e7082604a437886ff0401024692d808d818e0ae403a80150d961a7400280bd05860e1c1f1835308ca226c2ec85e5101e0d6c39280b701aa1bac06080f680eb031c15c800505760acc161834b070e15dc1cc889506b643fc4348075069e438c1938609068101d603a82f906b101ee15c8341079e26dc92d835a80eb0744161404f8bfa000a023c1af008e013c209861c80a716740ea91e8809f011c0cd81a90bd2070c1d78909035e03147ad808c808f011c1c8804f071e01ea027c14f008f013c001804707260012023c04f000611a402780030132014c07881a30566011c35587fb0391014e027800301320d9c03e805306de0b7413d847900ea08fc963823910b221a4193852b0dd6037c87f83e721c6014413282c90c0a08cc28084bd0119014e027800301320d9c03e83e3017e0f24029820d012102fe08e834a8123101444d885f258e08e2029c11d069d013e02780bf0ca6010a027c04f01f2024402940bf809e0e5a029c0f900aa014a027c393012603e402781a902ba001c97e820d2936131c3b6842d24a60384784404f81220dbc0498393009e000c1c9838501260b9c0d483670eba02fc2638372812306a40d783ff00060424048801b223a194c01c85c50b86010c0b8816c828f11841d2414388c2436a040c47f0101021e04380808277142c04041398b3e020209ac517010104ce2398080824b11ac040410589060202064c88b0191000623680008203062c0bc40ef848a26ba060c0ef018103fe24e853281f70be40de40eb87b208d2074c17702cd02461ff809080a7231402940d38e5a064a011c27d0045033607c809081970ecc14440c98bca107a060c00b019100fe2f48909007e445a05ec2bf018e0b1205ad2851e660c943cd817702de054c3bf83790a7102ce05e8719016602d41928853004203542f48f33241215fc06088ed007205bc3cd8b95128a45543c485f902b2363498981f4818312d490490fb10a6035470880450bd20f54799804103ea04942d787e30fba120407a86b7243e06948f940bd816a02cc01090fb1e5e2d2c871894322064f445d540b59e6602f405a8f3310a6008406a8ab5016617a428b808111da00e408282e3175902d67998bad0bc63ccc01090fb169a1d6c05e86cb1f8d02ce05a80b30042214c06a8e11008a17a490484b5018201040698aa50b5e03343ee856716a1030601092090afe02d442980d51c2204bc2f488ed0072032c0608b788197214c01080d50bd223b401c92090afe02d405990fb0172384409783d501822d141e786cb2916250c431910304b6256c3e381f716d21d5440440c18c5e0d7c3ad85e3073e235c7e940b5804243ec42980d51c2204bc2f48f3317022d34069920911da15fc01c80b5175902ce429802101aa3ccc05980bd9e5e2ee2059cf2f004238440978b7f24120fc406985a3007218bc5d5404381f22d940a492ed016602f4003827d266e010c39b9456808703e40de80b3017a0e4c060800702022d9413e933702924bb42e1942f0dca109c02180e1043a3c1c788801b007206f40a492ed0b8e0ca4019878d23fa4baa060c3d916ca05240598393276102f61c983d928ed02ce07c814925da075402a40b18272103a037c0fb00de389475240a987122392050c1b9031e0082007c00f002e028204bc433027203aa047c6ab0175022e33291d880030a7c22c88cb00024b42044c75b0eba325a038c6d9033e058ca32406f820603fc70e405b902a521202bc089010100ee25581b30101000e01d8003037a30c402b803b07e6000c1c683d9082a3ec4174803b07e6000c1c683d9082a015c10a82d702ca0a642cc82d50fe2178c3ad93d1079e1cdc498893707ba20e487f880d00720e2c45187bd01be1a849aa808080af00ec1f98003071a0f6420a82d71d4e1fac11e8165002a178c3ad829900ae16640fe806f05d2520c36593db126e02e446b805b293501be01d8003071a059414c83f307b210543f580151d4e43ec133836106a2196202bc00300760e341ec8ea702b61e544ae86030e260ee201dc2d700760f1420183df00ae178c108875b25b200e449b8939127a180c46b8877113a01c4045806f0531022e0018171029244743298b650b8a0e9c05c85730102169c2ba867705a60ba2038c03b078a015c20182110072180c04b800300de0a640b88149223a194c5b285c5074e1b441749399019619dc2ba857f069202f2037c03b02ee30c201dc07108260b5c201808b0532054c1f4806f0eea015c3c1803908421bac301800700760ba41e793d1047e24c40288869162900ee003827d00ae0fdc201808b05320de403887eb286e00ea045c05700e21fac20183e900060f6404983930292194c16b82e9000e2d941a883cf27a208fc05c825e80e3015c001807105320e4c9be407180e21dd420183e902a60b5c037c59900dd01c602b83f70806000c22685c30c0644740fe843502de064202bc21500ae0b5c2fc840314ee250c8818f2327a20a6404982e880af08542fc8403078a015c53b4003800600b60488c30800702a4060840101660ba4181875d047e0f2c1f6808b07e60f54204838103f20eac08f807105920b341d386c30d9e1b1c11685eb027a023c00180b9054a02c4465885b10d600b2059c08b0165030604582b10029) (q (ReplayFast.packedGroup 6 0x7bc0fa82810a6207ca03dc0f90109006e00d803880ab033402a911c80eb050c8f2814680cf0604010405b87fe066c0ab403380b600cc365807a8067496c063805b010600cc15d8005055e0f544148f330226045c60386f50a7e2f741f98067250a481c2098075243a1c043ff93a90d7647aa03ac4ff00ea1ffc8eb87008107016c364807b800a0f54414811702263ccc15d80c724b61b941579285240e102c209806706fe1aac90e85b680eb060c010819d03621aaca208623217e3a4c012909480cf03140028e11055e031c0728555049a0c1202dc2bb24b6012c019800500b608fc36883cf244624e443387d904b9016e15d925b0096031c002805b08261fb460b8c0b0982304403385a30b4a1aac1dd92c700420e2c02b904501ce399a033c005018e0aec02d87ed182e302c2608c451821016e15d80c724b60014019861d0afe019c60b83ef18161b9402585e50eb6016c5f184ed02561db48a5838121e241ec86589370722132446b84230041016e1bb877f0bf2294a023d457247d00ce15d82af018e001401987ed008e2f1c630805b258e314c3ad93d100ea1b6c49b8c59101a1ed43de87750efe0e2c1c08c2f16be22ac095405b98c2016c0cc8c5918a601d69e891432915016e0259223126243fca45861918b1011e0198047000a1fb415780c717920f3c9408c27029a033c62a4047800a00cc2088829022e044c15782bb018e496c1b186e50826481c34e88b30dd613fc3ff8679044900ce0029289008e019c02d82bb000a0abc06386e506c601d40198bc90d3a4a048728c270d56128c27685a91d3a05bc01081811f1d00ce03a82af0576031c1b186e5008e019c03d80330efa2f0c3ce928109da308203dc2af0576019c02380c70dca0d8c3ba879b040a4b9c27689430f3e440c878875b0eba061203ac2af0576031c0238067178e316463085ed0095011e02d82bb055e031c00285fb0b46133c35586e506c6011a033cf330009016e30e800480a30aec01a8f2f0005011e96390e4806b008c3c980348047001c15b8023047e00d402382e1075217ac46d842d057204bc2f183811fad008e02d8051008e0b840038035056e0aec03a839127ae17ac01188db028200e4104876d085a1f8c07080871dfa019c726407580b6011c01a82b7000e0f342f588db22a204bc05c80750702041c17e8ff505cd01d6170842c80b7011c0fc805105c2001c01a82b7057603842f5802311b605048a88039057204bc06c87670eda0e0402d8391069a04da02dc2091e26021c0338e6c80a300d42f588db056e011c01a812f039e10640fc8007079a454405c93c510ca1d749574047856e011c028805b00f60f4401a82b10bd64bb48a880750f7e0fdc3f5841524fa02ac09887e080f713b43f58075839e0bb202dc05107a200d415b82b100ea01ec1f982d509da0e34116873d077a446c40a805b08724cd203dc007008e0adc0e782f3083203840614075a2a200d2028c047039e0bfa023c007006a0adc15882bb0bd60f543298023038e4544263803900a20bdc3df83f70fd6257c45792b7082a048c2168735008e007a028c2bb000e008c01c80350ca6454407085f9000e0adc187823f05620aec25a8601043e0ce201ac03507aa0adc79781cf0042010c15d80230072014415880750722209c39b873f085a1db445a830f04e60e04963906880eb0adc02180510bca10b49e382e7061e4edc1998150802b17a400a405181a200d415b8f2f00860c2415b82e50576008c01c805106d20dca028c35b07aa0adc79882e5061207e415882bb104e1cdc39f876d0ec209cc9638ffc806b3cbc003401580363d7c01c400580a2001401a82d500f601d40638083002a109c37280b705ba0b9415783d1000e0e342f180bf0c0a1d6c1dc869d0f8a1e547e0893b01920cfa05fc3ed002a077c37a92bf136e11c44a189470746440c43687c5050a1d54113931f243e41ba05bc005006a0be403d808300ea0f3c00a80cf0041020e002803500f601d406382bb05660cc416e827b0bc61b44911823f1262047c43488dd05f200841f6841d0eb616640dd92c70446508414186eb01be4d5427f833d088e14a40aa80be806b020c05b823f006a01ec03a8005079e0304198836f0da2488c498893910d2219c193852b04ba037c37583d90172515c0e240c18182109406d84530c6503062f183ed0f6502de041803500f601d405b82b304f60f8c14883950bc60dc43688464816f01ec06386e5084e00d405b8074817f17dc2ae40b7802a1fec3ad869d21e24b348724083818e00d416e805187c602da01ac07b00ea031c00382bb002a109c1f680c1006a0b9417381df041a1bd495f89b7021e251a01ac0350bc610dc11d4035879e08fc1f685e101aa10dc911811f11520f941ae80831262499c01a886901fa014437980be81ab219c49c92228183031c03d82af0576109c37283f7000e0304173820d0c0a50dc81c8413031a406a060c075018e01ec15782bb084e1b940028007047e00542f183cf0f9624e4433895303ee0fb4498805105920fdc1e892670dd6181422294370fce104c10092b1025102fe19382cf05a2038a05bc11d00e902460da8eb6811b1ffc49792fd017501ee04e800480eb001406382b9079e01d400a86cb011a0abc1e8800707da01ec11f83f701220d6c37292b9023e) (ReplayFast.packedGroup 6 0x6600c8021079a014409380cf1635006658d82e10006011c57a83910eda01441e68eb7126243fc799801900362c8c0c386e50b4a1a4c97340478006178c02e8f331645006684e8018808700142d480212506168c0438043015600e40af948b1286440c09f93d1167d010e0558639170d00b6019802c80770eec9e4402f80064274010804300763cbc0938e11028a214c2f483d1005e07f447692fb28820104023804b0cee116c052808e8097000c2f488ed26121b94a17818722da1aac78e404787a20fcc16a8495251602bc98740438076000c7978127213a00842f483f1008623b431b80388087000c84e80211e5e049c01d804315ee2c6c36485e928820104238849501de2b52021c5f90bd20de43bf80b514ee23b44a281392882512a01dc0031e662cac591909d004216642f080031e5e049c708812f0bd21d6c36487c5126e235c0eb847503fa23b41dd403580664274010803503a22c14019909d004216641c58b03025a04bc3ad8043009e17a430d88ed007600e2021c033025a427401080a525f6015c1dd8e5f062639e201dc75b0bc2046c0eb8b0d11ae1fa449b8f53024d00d6019909d01a100ce0018033006a010c04981d500a900d606180338006194c87d91fb006a029a015c39d00d500a609a813b0095005e059908c802315947f3400f9ef606047454005802e003c019802b19ca1d6c0088177007616bc0638beb079e3adc498893721fe21740028cf124f61bac0148cfd18e5001600b80c7001e00cc0158beb079e339400880050656033c677400f801e3114002400f800a168c020829b001d00fe0268e6f20ba41e47c59055256a41b2007c011071600142d1800f000a00440bb804700660e6c2d1839d018a00fc8b491b4807f00140088177008e00cc1ce803f000a168c3274047808e00142d1801100d214cc0738623087e10f496183b7001618a403b81e5010a398c0be853d00c502167c58e1d099a39a203bc04b056608640f0406b80d6021401292d51ccd01ae8218e632276415a034c047000a168c2fd801100d6003c034406b801e004403b806a810b397c7c5904480ef015c72f92d50992399c8d38e6880d70044002804b0bd2186c39f80571cce4b5472f404780661c6402380bc80d3398c821818122323dac031c56b20990136737904b004a4172023c01107161c6400285a30d56004402b944102ee00cc026861300c6193c00780d5007f02ec22d8046801f00440bb8005022e003c01f4063800a168c02085fb00c6044c3b9890d0aad018e00280f10ee645dc8bd806a809b00140088177006641b41cd839d018a46d2023c5e91359005e00b802b83a2004200bc017000a153400881770066031c0aa85e90656481c94287370b5e00a40e080e90b3a1db41ce802b18e23edc0fc8be8805705cc63c923b086100a600285fd025a242c08989aa802f00a4008801703a200cc0b98ce8805300a494080178056005c00881d10066011c40d812f012231c2023c017025600a400881d100661b2c2fb858f018e31bc37292b9126224dc46b859d0eda31c486285290cad00ae0198017010a00a600b80110066031c03180110066031c0e8817317d1005e00b8005121602e4096812f0bd226b404e854d002205dc01980c702aa074488985af005200ac3ad81d70bc64e4a015c033018e336c5f48ceb19d20f3c95c893910ce48c40768c3680530fc424780db17d1005e04e801103a20362008c017018e001496b881b076600a4015801103ea05842d04029896a00142fe92890e7a1cdc91581130a01005e01d80210052005c0238004802f0084014808d00ee00142d4801700d245a432780ba803f007c61990791cf5007e74280252105005e00285a90bd2005c8b4923e802f00143b685e9018e07042d485a5119a01dc019809906ce06b448481c302260eb41e183b10766085c3ba8691081e17f400b92a50bae13cc15380bd0656007c2ce804d07c610140e5889521fe46140444099800a17a406381c10b52169446680770e0102360a68004808f06842a38908805300a40028033029a0e5a01dd207000900a601080290076011c08a800500ee032430e4077800a045c0d58908808f045c02381ab12120012023c0990066001408c91128077011c0108029000a00ec2d4808d0d5601dc05d408d800a4a140108029007600142d488cd0076001430980210b52011c35580a0808f00840148005007616a4023807700d2184c159808d0143031c0a681c10e0101de21f862308bd01a69428004808f0014010803b0b5200a439f873500d20d5c0234069800a1cd439f81ea807700a40028021036e0284090817500ee01a430e873f007501a600285e90066444a014c021006600a405e80050b4a1b7c3158f56805300142d2861d0e6e1cfc03480a10052134c3114069800a169403485fb2355036e1e784310311036601980c704a22fbc36586d1009503561ce86ab1ccd03368698f8b217502060409093217600947474081810242345f28e7a8103119c0408e8a81931cdc48140c58bd200142f585e901f6030e01081cf000503060028002817f03e405bc051014d02ce7459119214d02ae0af80b305ea10641ac83d5004217ac1e78f990121021e0438b8f13062eb42f18087171e0f8c17685b1029a2dc2043c0b305d9021612783cb2475015602a80028107))) (q (ReplayFast.packedGroup 6 0xb40039417259212d407980f50136030c21d849108aa009ca3e800b033d001e00682ad000a003400380f501e6006c008801301d6021c04a88a700660a543364013800a004402a800d000e03cc00a80510036008401681112426519c98580bb002e0014a1f80cb012e391a008c055001a001c07a80f300a2006c009839c800f0034385802d00d2006ca2b84ff0022001c02e4011800a12640524007800a0034016801b0e1613fc0b480690a0212f400a80510042001c98580dd0022029c00bc02b0032069a003c005001a00b400d870b09fe05a40348501097a005402880210112021c07580a301d207b4037873d000607940038084802b014400d8015002e0e7200ac01b00420e2c39f801b005a0054006870b015a125c01f401980d6042a00ac005064500360048051000a006c0108015006a015401188eb073a1db4074805301ae003490b9170802f001401a401580a2001415e4011800a17542e884dd287e01240ee400b8f8214c40574001800a0054052800b0036000434b80b900223a2c96a8e7b002e00843118100802f1a5c018401180361a5c020913b1f164234008801b0079004605f85ae800300047458e9700221a1c00480188023000474b86ab0e6a002c0008e97002e3a2c00f8e8500360044055804100aa010a00fc447003314cc00f401780023a5c0058e8b0082005c00f865f0071005e005804f003600da007c0090041000600580012186003c00480fe801f002c00b86ab0036004400c800f004100060058001004a011400d801700221aac03380198d0e013ca3e84b50e5a00644d940458016010432f8533008a00e600d809d015e1aac01c81f0808b006c299804f006f004402e4025804a006c0638037007b0084311807c806f002c018c01b0b5e02e402080be801702c4040800b006200dc8618be51d2d00de02f81051d1500c6058808100160334747400b801601c402b804f0a65002e046800a80033dec0488063000200c471e8f8b004a3e242998f768063000400d80c48003012c7bb8031094612647c48f79006e000426484cb1f1e3aac01e800504ea08dc06e84bd016500de390871f1f1e3e4492091911ec2088c7b3403180963ddc00d80211c7a00c424b8f89006e1c64390871f1f1e3e4400284f91dd2040c00184cb1d5609d437240378c9a38f401b8eab008a0402018ce3d00963de405d8031000a013477484ff02061cd4093404d8062016410d8f670d02043403a40318e320014014804d1f1e018c025849709463ddc7bc8e3d09921944018800300fe040c7b3821b1dd10136002802900d2013402b85c701a61b94a2b80c104de086c24d8f611ece088471e404d8cb600140148069092e128c44f88ad1c7a3d9c371826f04423d82025c49f093a3e2471e8091068608bc7b040459c7a0114117823104523d847ba8f6700f21a6200ec12f014d00260348009003a013c025849100b5012e00d8041001212d4034804f00b6138c2d7401d801201a40279175003a01b401e804b0932016a025c005013d0076002801d00c201dc380947d009e45d4048827523590076027947d001201a4343865b068a016a004c09d00360074a3e80090151007600d809d01320244030804d0116020c00e800500960c048e58700803b024404e804d0106001400e40838e66065200ec09900360134045809d01220184041801d0e02012c8e54083809e04f404c801b009a022c030808329321c02041c09d0122013c09e8049016a026404191ca816b026400d804d011602740488061009e10e405e85af0e02159c8e5408b809e0444045813c815302640279175022202ea030c0610ffe01a44ab40618132018404e4077a8fa09e403b4015800a005201cc52d0b5d001e002801b00720084003804c807300e40e780a88073006c04380c9007202d43b680530e9248840aa8f708193015404940b5873a006e00280b5003502ae0558500818f39ec7c59098818b001405240c3800a006c2d740c180d213ea05cc0c30172030483c8e968187430c853853d1d15030617880b8817f158405740bd89ee198405d40b9a15e3e2c74240b1816202e474281251d1502e65f28133214d02c685d8e8f20f242aa03ec07d12ca3e2c0bd402b8e1e00aa039c73d0dca09d4011404380e602c2003c043000d005600a80068107020c00340b78336001a05ad1e3000d02ce8f58006815f07d400340ad83d6001a055c0ad000d029e096800681433ccc003409d8502001a04cc8e9000d024e476800681234a24003408f9c22001a046d2dd000d02264148006810f2424003407ba366001a03bd177000d01c62fd800680d7168c00340698bfa001a031c61d000d017630d800680b7185c00340578c2a001a02ac5e9000d013e2f38006809b4824003404b800e17f43b9829d0501011e7f8800680674a14003402da40e001a014c0290096000a011d0f9000d006625a860100e1002e463800b2249001e0608007004600b2003c02d008e073c01084b5005a02ac30082871b9a001c17084c722a217ac3a484b6800f006401982fb039e001c17f403387fe00b607c802c803303e4019400780f6006487d800500a2001c13e82c10126030a025c8890052049a023c093017d006600280b6802f007c00b400380322b94001802f1605000e00c8ae50006074484e80208033000c00c805b1605) (q (ReplayFast.packedGroup 3 0x342f280010036008400887cf00aa023c017812f23d21f1449b880d00f601ac0fe844f00c9000600380050012049ca20800100e61aac0038005001200a400181270d9242f2000c005001a006c0048001011e0f54017812100150046002800d001200bc00280070022002400181270d922cac3ad93cb126e203400d80210b321e8457740118142003600380050012000c00685e5024e1b2402a80b700420044582875b0f8a24dc49c88d710ee004c04981fd28a244bc00e8ae08027001c00280090006179409386c9005200ea008c57f00f50036006800507fe02da006c00902ad002e02388210111001e00680690e16) (ReplayFast.packedGroup 0 0x36003c0e78007000a002400181270d92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39324 : (runProg 6 (evenMask 217) (s39324,get4 s39324 0) p39324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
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
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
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
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h62 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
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
  have u14 := (R u78 Z671 78)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s39324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R Z7556 u64 64),(R u1 Z3 1)⟩,⟨(R Z930 u84 84),Z4450,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u16 Z1612 16),Z5475,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6648,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u20 Z153 20),Z3575,Z7735,(R u20 Z153 20)⟩,⟨Z1167,(R Z4671 u106 106),Z1167,Z1167⟩,⟨Z1834,Z5612,Z1834,Z1834⟩,⟨(R u49 Z2591 49),Z6850,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3767,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1336,Z4849,Z1336,Z1336⟩,⟨(R (R u103 Z2027 103) u104 104),Z5760,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2815,(R Z7094 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z570 16),Z4027,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5001,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2243,(R Z6204 u104 104),Z2243,Z2243⟩,⟨(R u60 Z3007 60),Z7380,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,(R Z7587 u64 64),(R u65 Z30 65)⟩,⟨(R u20 Z992 20),Z4520,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5515,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z6734,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3632,(R Z7767 u64 64),(R Z191 u84 84)⟩,⟨Z1187,Z4737,Z1187,Z1187⟩,⟨Z1860,Z5646,Z1860,Z1860⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6882 u64 64),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3856,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z4872,Z1358,Z1358⟩,⟨(R Z2054 u39 39),Z5803,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2852,Z7164,Z2852,Z2852⟩⟩,⟨⟨Z595,Z4079,Z595,Z595⟩,⟨(R u29 Z1469 29),Z5024,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2264,Z6408,Z2264,Z2264⟩,⟨(R u60 Z3054 60),Z7495,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3465,Z7688,(R u65 Z64 65)⟩,⟨(R u29 Z1051 29),Z4552,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1761,Z5545,Z1761,Z1761⟩,⟨(R u113 Z2518 113),Z6795,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3672,(R Z7805 u104 104),(R Z269 u14 14)⟩,⟨(R u88 (R Z1250 u84 84) 88),Z4804,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨Z1925,(R Z5688 u106 106),Z1925,Z1925⟩,⟨Z2731,Z6957,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z486 78),Z3881,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1390,Z4956,Z1390,Z1390⟩,⟨Z2157,Z5980,Z2157,Z2157⟩,⟨(R Z2887 u104 104),(R (R Z7271 u64 64) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4319,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5424 u106 106),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6516,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7524,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3527,Z7713,(R u1 Z102 1)⟩,⟨(R Z1121 u24 24),Z4599,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1818,Z5583,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6830,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3719,Z7834,(R u15 Z308 15)⟩,⟨Z1307,Z4827,Z1307,Z1307⟩,⟨Z1968,Z5721,Z1968,Z1968⟩,⟨(R Z2782 u126 126),Z7029,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z546,Z4000,Z546,Z546⟩,⟨Z1410,Z4978,Z1410,Z1410⟩,⟨Z2217,Z6064,Z2217,Z2217⟩,⟨(R u60 Z2962 60),(R Z7319 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z797 16),Z4356,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1555 29),Z5449,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),Z6584,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3259,(R Z7540 u104 104),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3328,(R Z7560 u64 64),(R u1 Z18 1)⟩,⟨Z934,Z4470,Z934,Z934⟩,⟨Z1639,(R Z5489 u106 106),Z1639,Z1639⟩,⟨(R u16 Z2442 16),Z6664,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u20 Z161 20),Z3589,(R Z7743 u104 104),(R u20 Z161 20)⟩,⟨(R Z1172 u24 24),Z4691,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1838,Z5619,Z1838,Z1838⟩,⟨(R u113 Z2605 113),(R Z6857 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z366,Z3780,Z366,Z366⟩,⟨Z1344,Z4854,Z1344,Z1344⟩,⟨Z2042,(R Z5773 u106 106),Z2042,Z2042⟩,⟨Z2822,Z7104,Z2822,Z2822⟩⟩,⟨⟨Z574,Z4031,Z574,Z574⟩,⟨(R u60 Z1432 60),Z5006,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2248 60),(R Z6232 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3018,(R Z7387 u64 64),Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z35,Z3382,(R (R Z7611 u64 64) u104 104),Z35⟩,⟨(R u20 Z999 20),Z4530,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1723,Z5522,Z1723,Z1723⟩,⟨(R u113 Z2506 113),(R Z6747 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,Z7776,(R u1 Z195 1)⟩,⟨(R u88 Z1229 88),Z4741,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1867 u104 104),(R Z5656 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6918,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R Z4885 u106 106),Z1369,Z1369⟩,⟨(R u45 Z2084 45),Z5813,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7177,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z605,(R Z4095 u106 106),Z605,Z605⟩,⟨(R u29 Z1477 29),(R Z5037 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2286,Z6424,Z2286,Z2286⟩,⟨(R u60 Z3061 60),(R Z7500 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3473,Z7694,(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z4566,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1786 u39 39),(R Z5552 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2523 49),Z6801,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z277,Z3689,(R (R Z7811 u64 64) u104 104),Z277⟩,⟨Z1254,Z4809,Z1254,Z1254⟩,⟨Z1936,Z5698,Z1936,Z1936⟩,⟨(R u62 Z2748 62),(R Z6984 u104 104),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u78 Z497 78),Z3885,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1394,Z4961,Z1394,Z1394⟩,⟨Z2161,(R Z6000 u104 104),Z2161,Z2161⟩,⟨(R u113 Z2921 113),(R Z7286 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4327,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5430,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2316 109),Z6536,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7528,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,Z7720,(R u65 Z116 65)⟩,⟨Z1127,Z4606,Z1127,Z1127⟩,⟨Z1822,Z5594,Z1822,Z1822⟩,⟨(R u113 Z2556 113),Z6834,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z329,Z3735,(R Z7841 u64 64),Z329⟩,⟨Z1316,Z4832,Z1316,Z1316⟩,⟨(R Z1972 u104 104),(R Z5734 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2786 u126 126),(R Z7067 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z558,Z4007,Z558,Z558⟩,⟨Z1414,(R Z4984 u106 106),Z1414,Z1414⟩,⟨Z2223,Z6084,Z2223,Z2223⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7343,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4402,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5457 u106 106),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6600 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3298,(R Z7544 u104 104),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R Z7566 u64 64),(R u65 Z22 65)⟩,⟨Z962,Z4498,Z962,Z962⟩,⟨(R u88 Z1647 88),Z5495,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2467,Z6684,Z2467,Z2467⟩⟩,⟨⟨Z176,Z3596,Z7749,Z176⟩,⟨(R u88 Z1178 88),Z4696,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1846,(R Z5632 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2615 113),Z6869,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z380,Z3823,Z380,Z380⟩,⟨Z1348,(R Z4861 u106 106),Z1348,Z1348⟩,⟨Z2046,Z5779,Z2046,Z2046⟩,⟨(R u103 Z2830 103),Z7123,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z579,Z4036,Z579,Z579⟩,⟨Z1445,Z5012,Z1445,Z1445⟩,⟨Z2253,Z6352,Z2253,Z2253⟩,⟨Z3042,(R Z7394 u64 64),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,Z7618,(R u1 Z39 1)⟩,⟨(R u20 Z1009 20),Z4534,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1734,Z5531,Z1734,Z1734⟩,⟨(R u113 Z2510 113),Z6759,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,Z7788,(R u65 Z227 65)⟩,⟨(R u88 Z1236 88),Z4746,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u45 Z1879 45),Z5662,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2682 49),Z6949,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z463,Z3873,Z463,Z463⟩,⟨Z1381,Z4893,Z1381,Z1381⟩,⟨(R u109 Z2128 109),(R Z5846 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2870 88),Z7205,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z612 u80 80),Z4103,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),Z5043,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2293 u124 124),Z6440,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u60 Z3068 60),Z7515,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z7700,Z88⟩,⟨Z1101,Z4575,Z1101,Z1101⟩,⟨(R Z1791 u39 39),(R Z5567 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2528 49),Z6807,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z285,Z3696,Z7820,Z285⟩,⟨(R u29 Z1267 29),Z4816,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1945,(R Z5710 u106 106),Z1945,Z1945⟩,⟨(R u62 Z2754 62),Z6994,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z512,Z3974,Z512,Z512⟩,⟨Z1401,Z4967,Z1401,Z1401⟩,⟨Z2194,Z6016,Z2194,Z2194⟩,⟨(R u113 Z2934 113),Z7311,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4336,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1527 93),(R Z5436 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z6552,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7532,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3561,Z7724,(R u65 Z126 65)⟩,⟨(R u88 Z1135 88),Z4619,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1826,(R Z5601 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2576 49),Z6839,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3756,(R Z7847 u64 64),(R u103 Z336 103)⟩,⟨Z1327,Z4838,Z1327,Z1327⟩,⟨(R Z1976 u104 104),Z5742,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2792,Z7086,Z2792,Z2792⟩⟩,⟨⟨Z562,Z4012,Z562,Z562⟩,⟨(R u20 Z1418 20),Z4990,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2235,Z6120,Z2235,Z2235⟩,⟨(R (R Z2997 u106 106) u126 126),Z7350,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4426,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5463,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2385 45),(R Z6616 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7548,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,Z7582,(R u65 Z26 65)⟩,⟨(R Z985 u84 84),Z4515,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5510,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2484 u80 80),(R Z6712 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z185,Z3616,(R Z7758 u64 64),Z185⟩,⟨(R u88 Z1182 88),Z4708,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1853,Z5638,Z1853,Z1853⟩,⟨(R u60 (R u20 Z2643 20) 60),Z6875,(R u60 (R u20 Z2643 20) 60),(R u60 (R u20 Z2643 20) 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3827,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1354,Z4867,Z1354,Z1354⟩,⟨Z2050,(R Z5797 u106 106),Z2050,Z2050⟩,⟨Z2840,Z7152,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z584 16),Z4062,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5017,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2258 60),Z6384,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3047 u124 124),Z7491,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,(R Z7626 u64 64),(R u1 Z44 1)⟩,⟨(R (R u20 Z1014 20) u24 24),Z4539,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1750,Z5536,Z1750,Z1750⟩,⟨(R u113 Z2514 113),Z6774,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3653,(R Z7798 u104 104),Z247⟩,⟨(R u88 Z1243 88),Z4800,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u109 Z1906 109),Z5671,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6953,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3877,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1385,Z4952,Z1385,Z1385⟩,⟨Z2150,Z5859,Z2150,Z2150⟩,⟨Z2877,Z7209,Z2877,Z2877⟩⟩,⟨⟨(R Z617 u80 80),Z4118,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1492 93),Z5053,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),Z6500,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7520,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3508,(R Z7707 u104 104),(R u1 Z92 1)⟩,⟨(R Z1117 u24 24),(R Z4594 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1808 103),Z5573,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2548,Z6813,Z2548,Z2548⟩⟩,⟨⟨(R u78 Z291 78),Z3712,(R Z7826 u64 64),(R u78 Z291 78)⟩,⟨(R u93 Z1287 93),Z4821,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1949,Z5716,Z1949,Z1949⟩,⟨Z2772,Z7017,Z2772,Z2772⟩⟩,⟨⟨(R u15 Z531 15),Z3994,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1406,(R Z4972 u106 106),Z1406,Z1406⟩,⟨Z2209,Z6032,Z2209,Z2209⟩,⟨(R u62 Z2953 62),Z7315,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4351,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5443,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2329,(R Z6568 u64 64),Z2329,Z2329⟩,⟨Z3242,Z7536,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3568,Z7730,(R u65 Z130 65)⟩,⟨Z1140,(R Z4655 u106 106),Z1140,Z1140⟩,⟨Z1830,Z5607,Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z6845,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z353,Z3761,Z353,Z353⟩,⟨Z1331,Z4843,Z1331,Z1331⟩,⟨(R u103 Z2022 103),(R Z5754 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2805,Z7090,Z2805,Z2805⟩⟩,⟨⟨(R u16 Z566 16),(R Z4022 u106 106),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 Z1423 60),(R Z4995 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2239,Z6148,Z2239,Z2239⟩,⟨(R u60 Z3002 60),(R Z7369 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u20 Z894 20),(R Z4442 u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1590 93),Z5468,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6632,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R Z3315 u124 124),Z7552,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,Z7557,(R u1 Z4 1)⟩,⟨(R Z931 u84 84),Z4451,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u16 Z1618 16),Z5476,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u109 Z2420 109),(R Z6652 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u20 Z158 20),Z3577,(R Z7740 u64 64),(R u20 Z158 20)⟩,⟨(R Z1169 u24 24),Z4675,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1835,Z5613,Z1835,Z1835⟩,⟨(R u113 Z2602 113),Z6851,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z360,Z3769,Z360,Z360⟩,⟨Z1337,Z4850,Z1337,Z1337⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5768 u106 106),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2816 103),Z7096,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z571 16),Z4028,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 Z1429 60),Z5002,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2244,Z6208,Z2244,Z2244⟩,⟨(R u60 Z3009 60),Z7381,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,Z7592,(R u65 Z31 65)⟩,⟨(R u20 Z993 20),(R Z4526 u106 106),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5516,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),Z6735,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3633,(R Z7769 u104 104),(R Z192 u84 84)⟩,⟨Z1190,Z4738,Z1190,Z1190⟩,⟨Z1864,Z5649,Z1864,Z1864⟩,⟨(R Z2675 u124 124),Z6887,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3858,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,Z4875,Z1359,Z1359⟩,⟨(R Z2055 u39 39),Z5806,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2861 u64 64),Z7165,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z599,Z4080,Z599,Z599⟩,⟨(R u29 Z1470 29),Z5025,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2273,Z6412,Z2273,Z2273⟩,⟨(R u60 Z3055 60),Z7496,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3470,(R Z7689 u104 104),(R u65 Z65 65)⟩,⟨(R u29 Z1057 29),Z4553,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1762 u106 106),Z5546,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2519 113),(R Z6798 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z270,Z3674,(R (R Z7807 u64 64) u104 104),Z270⟩,⟨(R u88 Z1251 88),(R Z4806 u106 106),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z1928,(R Z5689 u106 106),Z1928,Z1928⟩,⟨Z2734,(R Z6958 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z488,Z3882,Z488,Z488⟩,⟨Z1391,Z4957,Z1391,Z1391⟩,⟨Z2158,Z5988,Z2158,Z2158⟩,⟨Z2893,(R Z7282 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4320,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1500,Z5425,Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z6520,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7525,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3528,Z7715,(R u1 Z103 1)⟩,⟨(R u88 Z1122 88),Z4602,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1819,Z5589,Z1819,Z1819⟩,⟨(R u113 Z2553 113),(R Z6831 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3722,Z7835,(R u15 Z314 15)⟩,⟨Z1309,Z4828,Z1309,Z1309⟩,⟨Z1969,Z5724,Z1969,Z1969⟩,⟨Z2783,(R Z7030 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z547,Z4002,Z547,Z547⟩,⟨Z1411,Z4980,Z1411,Z1411⟩,⟨Z2218,Z6068,Z2218,Z2218⟩,⟨(R u62 Z2963 62),Z7325,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z4368,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5450,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6588,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3260,(R Z7541 u104 104),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3331,(R Z7563 u64 64),(R u65 Z19 65)⟩,⟨Z936,Z4479,Z936,Z936⟩,⟨(R u88 Z1641 88),(R Z5490 u106 106),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u16 Z2444 16),Z6668,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z163,Z3591,(R Z7745 u104 104),Z163⟩,⟨(R Z1173 u24 24),Z4693,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1839,Z5620,Z1839,Z1839⟩,⟨(R u113 Z2612 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3801,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1345,Z4855,Z1345,Z1345⟩,⟨Z2043,Z5774,Z2043,Z2043⟩,⟨(R u103 Z2823 103),(R Z7106 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z576 16),Z4032,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5007,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2249,Z6272,Z2249,Z2249⟩,⟨Z3025,Z7389,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,Z7612,(R u1 Z36 1)⟩,⟨(R u20 Z1003 20),Z4531,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1729,Z5526,Z1729,Z1729⟩,⟨(R u113 Z2507 113),Z6753,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3641,(R Z7781 u64 64),(R u1 Z206 1)⟩,⟨(R u88 Z1230 88),Z4742,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z1869 u104 104),Z5657,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6931 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z3864,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R Z4888 u106 106),Z1370,Z1370⟩,⟨(R u45 Z2090 45),(R Z5838 u106 106),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7180 u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z606,Z4099,Z606,Z606⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5038 u106 106),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6428,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u60 Z3062 60),Z7512,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R Z7696 u64 64),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z4567,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1787 u39 39),Z5553,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2524 49),Z6802,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3690,(R (R Z7816 u64 64) u104 104),(R u78 Z281 78)⟩,⟨(R u29 Z1255 29),Z4812,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1937,Z5701,Z1937,Z1937⟩,⟨(R u62 Z2749 62),Z6986,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z499,Z3886,Z499,Z499⟩,⟨Z1395,Z4962,Z1395,Z1395⟩,⟨Z2162,Z6004,Z2162,Z2162⟩,⟨(R u113 Z2927 113),Z7307,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),Z4328,(R u16 (R u15 Z733 15) 16),(R u16 (R u15 Z733 15) 16)⟩,⟨(R u29 Z1505 29),Z5432,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R Z6540 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7529,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3538,Z7721,(R u65 Z117 65)⟩,⟨(R u88 Z1132 88),Z4607,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1823,Z5597,Z1823,Z1823⟩,⟨(R u113 Z2557 113),Z6835,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3737,(R Z7842 u64 64),(R u103 Z330 103)⟩,⟨Z1321,Z4833,Z1321,Z1321⟩,⟨(R Z1973 u104 104),(R Z5737 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2787,Z7082,Z2787,Z2787⟩⟩,⟨⟨(R Z559 u79 79),Z4008,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u20 Z1415 20),Z4985,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2224,Z6088,Z2224,Z2224⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7345 u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4404,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),Z5458,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6604 u104 104),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3299,(R (R Z7545 u64 64) u104 104),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,Z7578,(R u65 Z23 65)⟩,⟨Z979,Z4510,Z979,Z979⟩,⟨(R u88 Z1650 88),Z5499,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2473,(R Z6688 u64 64),Z2473,Z2473⟩⟩,⟨⟨Z178,Z3613,(R Z7753 u64 64),Z178⟩,⟨(R u88 Z1179 88),Z4705,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1847,(R Z5633 u106 106),Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6870,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3824,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1349,Z4862,Z1349,Z1349⟩,⟨Z2047,Z5782,Z2047,Z2047⟩,⟨(R u103 Z2832 103),Z7125,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z580,Z4046,Z580,Z580⟩,⟨Z1451,(R Z5014 u106 106),Z1451,Z1451⟩,⟨(R u60 Z2254 60),Z6360,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3043,(R Z7396 u64 64),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,Z7620,(R u1 Z40 1)⟩,⟨(R (R u20 Z1010 20) u24 24),Z4535,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1735,Z5532,Z1735,Z1735⟩,⟨(R u113 Z2511 113),(R Z6763 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,Z7789,(R u65 Z232 65)⟩,⟨(R u88 Z1237 88),Z4747,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u45 Z1880 45),Z5663,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2694 49),Z6950,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z469,Z3874,Z469,Z469⟩,⟨Z1382,Z4894,Z1382,Z1382⟩,⟨(R Z2133 u106 106),(R Z5849 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2871,Z7206,Z2871,Z2871⟩⟩,⟨⟨(R Z613 u80 80),Z4104,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1488 93),Z5046,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6444,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u60 Z3072 60),Z7516,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3501,Z7702,(R u1 Z89 1)⟩,⟨Z1102,Z4576,Z1102,Z1102⟩,⟨(R u103 Z1796 103),(R Z5568 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2530 49),(R Z6810 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z287 78),Z3707,(R Z7822 u64 64),(R u78 Z287 78)⟩,⟨Z1278,Z4817,Z1278,Z1278⟩,⟨Z1946,Z5711,Z1946,Z1946⟩,⟨Z2757,(R Z7009 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u15 Z518 15),Z3976,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1402,Z4968,Z1402,Z1402⟩,⟨Z2197,Z6020,Z2197,Z2197⟩,⟨(R u113 Z2939 113),(R Z7312 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z4343 u106 106),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1528 93),Z5438,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),Z6556,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7533,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3563,Z7725,(R u65 Z127 65)⟩,⟨(R u88 Z1136 88),Z4620,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1827,Z5602,Z1827,Z1827⟩,⟨(R u49 Z2578 49),(R Z6840 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3758,(R Z7848 u64 64),(R u103 Z342 103)⟩,⟨Z1328,Z4839,Z1328,Z1328⟩,⟨(R u103 Z2015 103),Z5743,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2794,(R Z7087 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R Z563 u79 79),Z4014,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u60 Z1420 60),Z4991,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2236,Z6128,Z2236,Z2236⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7351,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4427,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z5464,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6620 u104 104),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7549,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3355,Z7583,(R u65 Z27 65)⟩,⟨(R Z986 u84 84),Z4516,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5511,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6717,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R Z188 u84 84),Z3617,Z7760,(R Z188 u84 84)⟩,⟨(R u88 Z1183 88),Z4718,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1854,Z5639,Z1854,Z1854⟩,⟨(R u60 Z2645 60),Z6876,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z406,Z3829,Z406,Z406⟩,⟨Z1355,(R Z4869 u106 106),Z1355,Z1355⟩,⟨(R Z2051 u39 39),(R Z5798 u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2841,Z7153,Z2841,Z2841⟩⟩,⟨⟨Z585,Z4063,Z585,Z585⟩,⟨(R (R Z1464 u84 84) u124 124),Z5020,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2259 60),Z6388,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3048 u124 124),Z7492,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3462,(R Z7629 u64 64),(R u1 Z45 1)⟩,⟨(R (R u20 Z1015 20) u24 24),Z4540,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1751,Z5537,Z1751,Z1751⟩,⟨(R u113 Z2515 113),Z6775,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z250,Z3654,(R (R Z7802 u64 64) u104 104),Z250⟩,⟨(R u88 Z1247 88),Z4801,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5673 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2719 113),Z6954,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3878,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1386,Z4953,Z1386,Z1386⟩,⟨Z2151,Z5865,Z2151,Z2151⟩,⟨(R u88 Z2879 88),(R Z7240 u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u78 Z714 78),Z4119,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1493 93),Z5420,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2302 45),(R Z6504 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7521 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3509,(R Z7709 u104 104),(R u1 Z99 1)⟩,⟨(R Z1118 u24 24),(R Z4595 u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z1809 103),Z5576,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2549 113),Z6815,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3713,Z7830,(R u78 Z293 78)⟩,⟨(R u93 Z1292 93),Z4822,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1950,(R Z5718 u106 106),Z1950,Z1950⟩,⟨Z2773,Z7019,Z2773,Z2773⟩⟩,⟨⟨Z536,Z3996,Z536,Z536⟩,⟨Z1407,Z4973,Z1407,Z1407⟩,⟨Z2210,Z6036,Z2210,Z2210⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7316,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u16 Z794 16),Z4352,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5444,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2330 45),(R Z6572 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3245,Z7537,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z139,Z3570,(R Z7731 u64 64),Z139⟩,⟨Z1146,(R Z4656 u106 106),Z1146,Z1146⟩,⟨Z1831,Z5608,Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R Z6847 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,Z3762,Z354,Z354⟩,⟨Z1332,Z4844,Z1332,Z1332⟩,⟨(R (R u103 Z2024 103) u104 104),Z5755,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2808 u39 39),Z7091,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z567,(R Z4023 u106 106),Z567,Z567⟩,⟨(R u20 Z1424 20),Z4996,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2240,Z6152,Z2240,Z2240⟩,⟨(R u60 Z3004 60),(R (R Z7376 u64 64) u104 104),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u20 Z896 20),(R Z4443 u106 106),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1592 93),Z5469,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2409 109),Z6636,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7553,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,Z7558,(R u1 Z5 1)⟩,⟨(R Z932 u84 84),Z4452,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5477,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6656,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z159,Z3578,(R Z7741 u104 104),Z159⟩,⟨(R Z1170 u24 24),Z4676,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1836,Z5616,Z1836,Z1836⟩,⟨(R u113 Z2603 113),(R Z6855 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3773,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1341,(R Z4852 u106 106),Z1341,Z1341⟩,⟨(R u103 Z2029 103),(R Z5769 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2819 103),Z7101,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z572 16),Z4029,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u20 Z1430 20),Z5003,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u60 Z2245 60),Z6212,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3011,(R Z7382 u64 64),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,(R Z7596 u64 64),(R u65 Z32 65)⟩,⟨(R u20 Z997 20),(R Z4527 u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5517,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2493 49),Z6737,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3635,(R Z7770 u104 104),(R Z193 u84 84)⟩,⟨Z1193,Z4739,Z1193,Z1193⟩,⟨(R Z1865 u104 104),Z5653,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6890,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3859,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,(R Z4883 u106 106),Z1360,Z1360⟩,⟨Z2056,Z5807,Z2056,Z2056⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7166 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z600,Z4086,Z600,Z600⟩,⟨(R u29 Z1473 29),Z5028,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2275,Z6416,Z2275,Z2275⟩,⟨(R u60 Z3056 60),Z7498,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3471,Z7691,(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z4555,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1763 u106 106),Z5547,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2521 113),Z6799,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3675,(R Z7809 u104 104),(R u78 Z275 78)⟩,⟨(R u88 (R Z1252 u84 84) 88),Z4807,(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨Z1930,Z5693,Z1930,Z1930⟩,⟨Z2737,Z6966,Z2737,Z2737⟩⟩,⟨⟨(R u78 Z491 78),Z3883,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1392,(R Z4959 u106 106),Z1392,Z1392⟩,⟨Z2159,Z5992,Z2159,Z2159⟩,⟨(R u49 Z2895 49),Z7284,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4323,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1501 29),Z5426,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6524,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7526,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3530,Z7716,(R u1 Z104 1)⟩,⟨(R u88 Z1124 88),Z4603,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1820,(R Z5591 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2554 113),Z6832,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3729,(R Z7836 u64 64),(R u15 Z317 15)⟩,⟨Z1311,Z4829,Z1311,Z1311⟩,⟨Z1970,(R Z5732 u106 106),Z1970,Z1970⟩,⟨(R Z2784 u126 126),Z7039,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z548,Z4004,Z548,Z548⟩,⟨Z1412,Z4981,Z1412,Z1412⟩,⟨Z2220,(R Z6072 u104 104),Z2220,Z2220⟩,⟨(R u62 Z2964 62),Z7329,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z830,Z4374,Z830,Z830⟩,⟨(R u29 Z1557 29),Z5454,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6592,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3261,(R Z7542 u104 104),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,Z7564,(R u65 Z20 65)⟩,⟨(R u20 Z941 20),Z4495,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u88 Z1643 88),(R Z5493 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u16 Z2453 16),(R Z6672 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z172,Z3593,(R (R Z7747 u64 64) u104 104),Z172⟩,⟨(R u88 Z1175 88),Z4694,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1840,Z5621,Z1840,Z1840⟩,⟨(R u113 Z2613 113),Z6863,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3813,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1346,Z4858,Z1346,Z1346⟩,⟨Z2044,Z5775,Z2044,Z2044⟩,⟨(R u103 Z2827 103),(R Z7120 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z577 16),Z4034,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1440,Z5008,Z1440,Z1440⟩,⟨(R u60 Z2250 60),Z6288,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3037,Z7390,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3386,Z7615,(R u1 Z37 1)⟩,⟨(R u20 Z1004 20),Z4532,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1730,Z5527,Z1730,Z1730⟩,⟨(R u113 Z2508 113),(R Z6756 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,Z7784,(R u65 Z221 65)⟩,⟨(R u88 Z1231 88),(R Z4744 u106 106),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z1870 u104 104),Z5658,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6946,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z455 u77 77),Z3866,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1375,Z4889,Z1375,Z1375⟩,⟨(R u109 Z2121 109),(R Z5839 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,(R Z7187 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z607,Z4100,Z607,Z607⟩,⟨(R u93 Z1484 93),(R Z5041 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6432,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u60 Z3066 60),Z7513,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,(R Z7697 u104 104),(R u65 Z70 65)⟩,⟨Z1091,Z4572,Z1091,Z1091⟩,⟨(R Z1788 u39 39),Z5554,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2525 49),Z6803,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3691,(R (R Z7817 u64 64) u104 104),(R u78 Z282 78)⟩,⟨(R u29 Z1261 29),Z4813,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1940,Z5704,Z1940,Z1940⟩,⟨Z2750,Z6987,Z2750,Z2750⟩⟩,⟨⟨(R u78 Z502 78),Z3931,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1396,Z4965,Z1396,Z1396⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z7309,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4331,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5433,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2319 109),Z6544,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7530 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,(R Z7722 u64 64),(R u65 Z118 65)⟩,⟨(R u88 Z1133 88),Z4608,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1824,Z5598,Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z6836,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z332,Z3738,Z7844,Z332⟩,⟨Z1322,Z4834,Z1322,Z1322⟩,⟨(R Z1974 u104 104),Z5738,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2789,Z7084,Z2789,Z2789⟩⟩,⟨⟨(R Z560 u79 79),Z4010,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1416,Z4986,Z1416,Z1416⟩,⟨Z2225,Z6096,Z2225,Z2225⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7348,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4418,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5459,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2382,(R Z6608 u104 104),Z2382,Z2382⟩,⟨Z3300,Z7546,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R Z7580 u104 104),(R u65 Z24 65)⟩,⟨(R Z983 u84 84),Z4513,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1655 u80 80),Z5502,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2482 u104 104),Z6704,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z180,Z3614,Z7755,Z180⟩,⟨(R u88 Z1180 88),Z4706,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1848,(R Z5634 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z6871,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3825,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1350,Z4863,Z1350,Z1350⟩,⟨Z2048,Z5785,Z2048,Z2048⟩,⟨(R u103 Z2833 103),(R Z7127 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z582 16),Z4047,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1460 u84 84),Z5015,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2255,(R Z6372 u104 104),Z2255,Z2255⟩,⟨Z3044,(R Z7397 u64 64),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3422,(R Z7622 u64 64),(R u1 Z41 1)⟩,⟨(R (R u20 Z1011 20) u24 24),Z4536,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1736,Z5533,Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z6768,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R Z7790 u64 64),(R u65 Z233 65)⟩,⟨(R u88 Z1241 88),Z4750,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5667,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2705 u61 61),(R Z6951 u104 104),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,⟨Z1383,Z4897,Z1383,Z1383⟩,⟨Z2138,Z5853,Z2138,Z2138⟩,⟨(R u88 Z2873 88),(R Z7207 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z614 u80 80),Z4106,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1489 93),Z5047,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),(R Z6448 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7517,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,(R Z7704 u64 64),(R u1 Z90 1)⟩,⟨Z1114,Z4587,Z1114,Z1114⟩,⟨(R u103 Z1797 103),(R Z5571 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2531 49),Z6811,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3708,Z7824,(R u78 Z288 78)⟩,⟨(R u93 Z1281 93),(R Z4819 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1947,Z5712,Z1947,Z1947⟩,⟨Z2763,(R Z7011 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u15 Z519 15),Z3990,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1403,Z4969,Z1403,Z1403⟩,⟨Z2198,Z6024,Z2198,Z2198⟩,⟨Z2946,Z7313,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4347,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5439,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2325 109),Z6560,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7534,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R Z7726 u64 64),(R u65 Z128 65)⟩,⟨(R u88 Z1137 88),(R Z4651 u106 106),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z6841,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3759,(R Z7852 u64 64),(R u103 Z345 103)⟩,⟨Z1329,Z4840,Z1329,Z1329⟩,⟨(R u103 Z2016 103),Z5746,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2796,Z7088,Z2796,Z2796⟩⟩,⟨⟨(R Z564 u79 79),Z4015,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u20 Z1421 20),Z4992,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2237,Z6132,Z2237,Z2237⟩,⟨Z2999,(R Z7352 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4428,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5466 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),(R Z6624 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7550,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3359,Z7585,(R u65 Z28 65)⟩,⟨Z988,Z4518,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5512,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6720,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z189,Z3619,Z7761,Z189⟩,⟨(R u88 Z1184 88),Z4719,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1858,Z5642,Z1858,Z1858⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z6877 u64 64),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3830,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,Z4870,Z1356,Z1356⟩,⟨(R Z2052 u39 39),(R Z5801 u106 106),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2843,Z7158,Z2843,Z2843⟩⟩,⟨⟨Z593,Z4066,Z593,Z593⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5022 u106 106),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2261 60),Z6392,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3049 u124 124),(R Z7493 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,(R Z7631 u64 64),(R u65 Z62 65)⟩,⟨Z1042,Z4550,Z1042,Z1042⟩,⟨(R Z1759 u106 106),Z5542,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2516 113),(R Z6778 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z263,Z3656,(R Z7803 u104 104),Z263⟩,⟨(R u88 (R Z1248 u84 84) 88),Z4802,(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5675,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2720 113),Z6955,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z483,Z3879,Z483,Z483⟩,⟨Z1388,Z4954,Z1388,Z1388⟩,⟨Z2152,Z5956,Z2152,Z2152⟩,⟨(R u88 Z2881 88),Z7241,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u78 Z715 78),Z4315,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 Z1495 93),Z5421,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2303 45),Z6508,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7522,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3510,(R (R Z7711 u64 64) u104 104),(R u1 Z100 1)⟩,⟨(R Z1119 u24 24),(R Z4596 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1810 103),Z5577,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2550 113),(R Z6817 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z296,Z3716,(R Z7831 u64 64),Z296⟩,⟨(R u93 Z1293 93),Z4825,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1957,Z5719,Z1957,Z1957⟩,⟨Z2776,(R Z7026 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z541,Z3998,Z541,Z541⟩,⟨Z1408,Z4974,Z1408,Z1408⟩,⟨Z2211,Z6052,Z2211,Z2211⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7317,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u16 Z795 16),Z4354,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1553,Z5445,Z1553,Z1553⟩,⟨(R u45 Z2331 45),Z6576,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3246,(R Z7538 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R Z7733 u104 104),Z141⟩,⟨Z1148,(R Z4658 u106 106),Z1148,Z1148⟩,⟨Z1832,(R Z5610 u106 106),Z1832,Z1832⟩,⟨(R u49 Z2589 49),(R Z6848 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3763,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1333,Z4845,Z1333,Z1333⟩,⟨(R (R u103 Z2025 103) u104 104),Z5756,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2809,Z7092,Z2809,Z2809⟩⟩,⟨⟨Z568,(R Z4024 u106 106),Z568,Z568⟩,⟨(R u60 Z1426 60),Z4997,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,Z6156,Z2241,Z2241⟩,⟨(R u60 Z3005 60),Z7377,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z901,(R Z4444 u106 106),Z901,Z901⟩,⟨(R u93 Z1594 93),Z5472,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6640,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3317,Z7554,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3327,Z7559,(R u1 Z15 1)⟩,⟨(R Z933 u84 84),Z4454,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u88 Z1637 88),Z5480,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2435,Z6660,Z2435,Z2435⟩⟩,⟨⟨(R u20 Z160 20),Z3579,(R Z7742 u104 104),(R u20 Z160 20)⟩,⟨(R Z1171 u24 24),Z4678,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1837,(R Z5618 u106 106),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z6856 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3774,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1343,Z4853,Z1343,Z1343⟩,⟨Z2041,(R Z5770 u106 106),Z2041,Z2041⟩,⟨(R u103 Z2821 103),Z7102,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z573,Z4030,Z573,Z573⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5005 u106 106),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2246,Z6224,Z2246,Z2246⟩,⟨Z3012,Z7383,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,(R Z7607 u104 104),(R u65 Z34 65)⟩,⟨(R u20 Z998 20),(R Z4528 u106 106),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1712,Z5520,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6742,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3637,(R (R Z7775 u64 64) u104 104),Z194⟩,⟨Z1200,Z4740,Z1200,Z1200⟩,⟨(R Z1866 u104 104),Z5654,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2677 u84 84),Z6903,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3860,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,(R Z4884 u106 106),Z1368,Z1368⟩,⟨Z2083,Z5810,Z2083,Z2083⟩,⟨(R (R Z2864 u24 24) u64 64),Z7174,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z601,Z4087,Z601,Z601⟩,⟨(R u29 Z1474 29),(R Z5036 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2277,(R Z6420 u104 104),Z2277,Z2277⟩,⟨(R u60 Z3060 60),Z7499,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3472,Z7692,(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R Z4563 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z5550,Z1765,Z1765⟩,⟨Z2522,Z6800,Z2522,Z2522⟩⟩,⟨⟨Z276,Z3677,(R Z7810 u104 104),Z276⟩,⟨(R u88 (R Z1253 u84 84) 88),Z4808,(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨Z1935,Z5694,Z1935,Z1935⟩,⟨(R u62 Z2743 62),(R Z6970 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u78 Z496 78),Z3884,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1393,Z4960,Z1393,Z1393⟩,⟨Z2160,Z5996,Z2160,Z2160⟩,⟨(R u49 Z2908 49),Z7285,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4326,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1502 29),Z5427,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),(R Z6532 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7527,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,Z7718,(R u65 Z115 65)⟩,⟨(R u88 Z1125 88),Z4604,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1821,Z5593,Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z6833,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3733,(R Z7839 u64 64),(R Z323 u39 39)⟩,⟨Z1315,(R Z4831 u106 106),Z1315,Z1315⟩,⟨(R Z1971 u104 104),(R Z5733 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2785 u126 126),Z7054,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z554,Z4006,Z554,Z554⟩,⟨Z1413,Z4982,Z1413,Z1413⟩,⟨Z2221,Z6080,Z2221,Z2221⟩,⟨(R u62 Z2965 62),(R Z7331 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4378,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5455,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),Z6596,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3263,(R Z7543 u104 104),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R Z7565 u64 64),(R u65 Z21 65)⟩,⟨(R u20 Z943 20),Z4496,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1645,Z5494,Z1645,Z1645⟩,⟨(R Z2456 u64 64),Z6680,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z174,Z3594,Z7748,Z174⟩,⟨(R u88 Z1177 88),Z4695,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1844,Z5624,Z1844,Z1844⟩,⟨(R u113 Z2614 113),(R Z6868 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3816,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1347,Z4859,Z1347,Z1347⟩,⟨Z2045,Z5778,Z2045,Z2045⟩,⟨(R u103 Z2829 103),Z7122,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z578 16),Z4035,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1442,Z5011,Z1442,Z1442⟩,⟨(R u60 Z2252 60),(R Z6292 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3038,(R Z7391 u64 64),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3395,(R Z7617 u64 64),(R u1 Z38 1)⟩,⟨(R u20 Z1005 20),Z4533,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1733,Z5528,Z1733,Z1733⟩,⟨(R u113 Z2509 113),Z6757,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R Z7786 u64 64),(R u65 Z226 65)⟩,⟨(R u88 Z1235 88),Z4745,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1871,Z5659,Z1871,Z1871⟩,⟨Z2681,Z6948,Z2681,Z2681⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨Z1380,Z4890,Z1380,Z1380⟩,⟨(R u109 Z2122 109),(R Z5843 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2868,Z7204,Z2868,Z2868⟩⟩,⟨⟨Z611,Z4102,Z611,Z611⟩,⟨(R u93 Z1485 93),Z5042,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6436,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u60 Z3067 60),(R Z7514 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,Z7699,(R u65 Z71 65)⟩,⟨Z1095,Z4574,Z1095,Z1095⟩,⟨Z1789,Z5555,Z1789,Z1789⟩,⟨(R u49 Z2527 49),(R Z6805 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 Z284 78),Z3692,Z7818,(R u78 Z284 78)⟩,⟨(R u29 Z1266 29),Z4815,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1943,Z5708,Z1943,Z1943⟩,⟨(R u62 Z2752 62),(R Z6991 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z509 u106 106),Z3973,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1400,Z4966,Z1400,Z1400⟩,⟨Z2191,Z6012,Z2191,Z2191⟩,⟨(R u113 Z2933 113),Z7310,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4334,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5434,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2320 109),Z6548,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z7531 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3555,Z7723,(R u65 Z125 65)⟩,⟨(R u88 Z1134 88),Z4618,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1825,Z5599,Z1825,Z1825⟩,⟨Z2575,(R Z6838 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u103 Z333 103),Z3739,Z7846,(R u103 Z333 103)⟩,⟨Z1323,Z4837,Z1323,Z1323⟩,⟨Z1975,Z5739,Z1975,Z1975⟩,⟨Z2791,Z7085,Z2791,Z2791⟩⟩,⟨⟨(R Z561 u79 79),Z4011,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u60 Z1417 60),Z4987,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2229,(R Z6100 u64 64),Z2229,Z2229⟩,⟨(R (R Z2996 u106 106) u124 124),Z7349,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4422,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z5460,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),(R Z6612 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3310,Z7547,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,Z7581,(R u65 Z25 65)⟩,⟨(R Z984 u84 84),Z4514,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5505,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6708 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z182,Z3615,Z7756,Z182⟩,⟨(R u88 Z1181 88),Z4707,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1852,(R Z5637 u106 106),Z1852,Z1852⟩,⟨Z2628,(R Z6873 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u88 Z391 88),Z3826,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1353,Z4864,Z1353,Z1353⟩,⟨Z2049,(R Z5796 u106 106),Z2049,Z2049⟩,⟨Z2835,Z7132,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z583 16),Z4048,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5016,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2256 60),Z6380,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3046 u124 124),Z7490,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,Z7625,(R u1 Z42 1)⟩,⟨(R u20 Z1013 20),Z4538,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1737,(R Z5535 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2513 113),(R Z6771 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3651,(R Z7797 u104 104),(R Z244 u77 77)⟩,⟨(R u88 Z1242 88),Z4799,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z1905 109),Z5668,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6952,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z479,Z3876,Z479,Z479⟩,⟨Z1384,Z4900,Z1384,Z1384⟩,⟨Z2145,Z5856,Z2145,Z2145⟩,⟨(R u88 Z2875 88),Z7208,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z616 u80 80),Z4107,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1490 93),Z5050,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z6496,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7519,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,(R Z7706 u104 104),(R u1 Z91 1)⟩,⟨(R Z1116 u24 24),(R Z4593 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1798 103),Z5572,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2532 49),Z6812,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3710,Z7825,(R u78 Z290 78)⟩,⟨(R u93 Z1286 93),Z4820,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1948,Z5713,Z1948,Z1948⟩,⟨Z2764,(R (R Z7015 u64 64) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z530 15),Z3992,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1404,Z4970,Z1404,Z1404⟩,⟨Z2199,(R Z6028 u64 64),Z2199,Z2199⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7314,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4350,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u93 Z1531 93),Z5442,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6564,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3237 u61 61),Z7535,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R Z7729 u64 64),(R u65 Z129 65)⟩,⟨Z1138,(R Z4654 u106 106),Z1138,Z1138⟩,⟨Z1829,Z5604,Z1829,Z1829⟩,⟨(R u49 Z2586 49),Z6842,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z347 u79 79),Z3760,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1330,(R Z4842 u106 106),Z1330,Z1330⟩,⟨(R u103 Z2021 103),Z5749,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2802,Z7089,Z2802,Z2802⟩⟩,⟨⟨Z565,Z4016,Z565,Z565⟩,⟨(R u60 (R u20 Z1422 20) 60),Z4993,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2238,(R Z6140 u104 104),Z2238,Z2238⟩,⟨(R u60 Z3000 60),(R Z7361 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z883,Z4434,Z883,Z883⟩,⟨(R u93 Z1583 93),Z5467,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z6628 u64 64) u104 104),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3314 u126 126),(R Z7551 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3372,Z7586,(R u65 Z29 65)⟩,⟨(R u20 Z991 20),Z4519,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5514 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6730 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R Z190 u84 84),Z3620,(R Z7762 u64 64),(R Z190 u84 84)⟩,⟨Z1186,Z4736,Z1186,Z1186⟩,⟨Z1859,Z5643,Z1859,Z1859⟩,⟨(R u20 Z2647 20),(R Z6880 u64 64),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u1 Z420 1),Z3854,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1357,Z4871,Z1357,Z1357⟩,⟨(R Z2053 u39 39),Z5802,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2846,(R Z7162 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z594,Z4078,Z594,Z594⟩,⟨(R u29 Z1468 29),Z5023,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2262 60),(R Z6400 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3050 u124 124),Z7494,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,(R Z7632 u64 64),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),Z4551,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1760 u106 106),(R Z5544 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2517 113),Z6793,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3671,(R Z7804 u104 104),(R Z268 u14 14)⟩,⟨(R u88 (R Z1249 u84 84) 88),Z4803,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z1924,Z5676,Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z6956,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z485 u14 14),Z3880,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1389,Z4955,Z1389,Z1389⟩,⟨Z2156,Z5960,Z2156,Z2156⟩,⟨(R u88 Z2884 88),Z7243,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4318,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1497 93),Z5422,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),Z6512,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7523 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3512,Z7712,(R u1 Z101 1)⟩,⟨Z1120,Z4598,Z1120,Z1120⟩,⟨Z1815,Z5580,Z1815,Z1815⟩,⟨(R u113 Z2551 113),Z6829,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3718,(R Z7832 u64 64),Z300⟩,⟨Z1304,Z4826,Z1304,Z1304⟩,⟨Z1960,Z5720,Z1960,Z1960⟩,⟨(R Z2781 u126 126),Z7028,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z542,Z3999,Z542,Z542⟩,⟨Z1409,Z4975,Z1409,Z1409⟩,⟨Z2212,Z6060,Z2212,Z2212⟩,⟨(R u60 Z2960 60),Z7318,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u16 Z796 16),Z4355,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1554 29),(R Z5447 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6580,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3258,(R Z7539 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3574,Z7734,(R u20 Z147 20)⟩,⟨Z1161,(R Z4659 u106 106),Z1161,Z1161⟩,⟨Z1833,Z5611,Z1833,Z1833⟩,⟨(R u49 Z2590 49),Z6849,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z357,Z3765,Z357,Z357⟩,⟨Z1335,Z4848,Z1335,Z1335⟩,⟨(R (R u103 Z2026 103) u104 104),Z5757,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2810 u39 39),Z7093,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z569,Z4025,Z569,Z569⟩,⟨(R u20 Z1427 20),Z4998,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2242,(R Z6168 u64 64),Z2242,Z2242⟩,⟨(R u60 Z3006 60),Z7378,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z908,Z4447,Z908,Z908⟩,⟨Z1606,(R Z5474 u106 106),Z1606,Z1606⟩,⟨(R u109 Z2411 109),Z6644,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3318,Z7555,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39324 ok39324)
