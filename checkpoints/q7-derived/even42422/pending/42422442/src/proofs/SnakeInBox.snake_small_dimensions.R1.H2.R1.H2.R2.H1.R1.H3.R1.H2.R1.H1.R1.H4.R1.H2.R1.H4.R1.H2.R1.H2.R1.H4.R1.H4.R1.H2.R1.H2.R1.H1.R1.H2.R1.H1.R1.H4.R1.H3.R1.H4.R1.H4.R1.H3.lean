import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1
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
private def s31190 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 1044936279761125512) (lf 7379517370382741323804) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 100344827939109294114947140) (lf 9298077857433082495048) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167084) (lf 9002902897670079692812) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1122439) (lf 1135014318951071772) (lf 1122439) (lf 1122439)) (node (lf 1482805) (lf 8264961087021922041886) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1130494775330652172) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576181) (lf 7674728322658879438870) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801187861) (lf 900827139937992756) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548443) (lf 7896125292435443646508) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 1130538758749208632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303352131776) (lf 1153030369411907652) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 103914386137229) (lf 963886874261880899) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630403) (lf 8265042163909842763828) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 8707502788712033533960) (lf 15638241445) (lf 15638241445)) (lf 3359035))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856059404) (lf 8855337961075482624028) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8117504253868195217548) (lf 8855446073854818779212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080995317913796782) (lf 7674521152677973508110) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5167620109) (lf 954852741804097566) (lf 5167620109) (lf 5167620109)) (node (lf 9002857884217955877012) (lf 7822338308443889827870) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416725) (lf 140754333843470) (lf 16443416725) (lf 16443416725)) (node (lf 7986667575) (lf 8560226089090658467876) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 878307492667850806) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 7896017207143898185774) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 1130517868967493702) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 8560226107782356140102) (lf 3326217) (lf 3326217))) (node (node (lf 4362330141) (lf 1080987063388209219) (lf 4362330141) (lf 4362330141)) (node (lf 98531217821732469624815622) (lf 9298239976024551850036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 7231952413996934955016) (lf 16040927463) (lf 16040927463)) (lf 3260743))) (node (node (node (lf 11074084997) (lf 711654507528044572) (lf 11074084997) (lf 11074084997)) (node (lf 11142112669538808283150) (lf 9298239962830412316700) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5436448841) (lf 698136016694919176) (lf 5436448841) (lf 5436448841)) (node (lf 16175194349) (lf 9002947934765865107470) (lf 16175194349) (lf 16175194349))) (node (node (lf 2080497675) (lf 810742501865848876) (lf 2080497675) (lf 2080497675)) (node (lf 9076653869361651925158) (lf 6715398563727063498796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430036119) (lf 1130538756467507222) (lf 14430036119) (lf 14430036119)) (node (lf 2072827) (lf 9002947947960004640806) (lf 2072827) (lf 2072827))) (node (node (lf 14429642887) (lf 963875884313002048) (lf 14429642887) (lf 14429642887)) (node (lf 16980091053) (lf 7896107279136445759534) (lf 16980091053) (lf 16980091053)) (node (lf 17248821457) (lf 1130537660848177232) (lf 17248821457) (lf 17248821457)) (node (lf 3522847) (lf 8707908152260916215888) (lf 3522847) (lf 3522847))) (node (node (lf 1466531) (lf 8264852999531353325596) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 9298077847537477845046) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 9076689871766028861448) (lf 15638257865) (lf 15638257865)) (lf 3539279))) (node (node (node (lf 2617434119) (lf 918823944650850332) (lf 2617434119) (lf 2617434119)) (node (lf 1581231) (lf 7895990176750040891422) (lf 1581231) (lf 1581231)) (node (lf 6510223433) (lf 936833943771676680) (lf 6510223433) (lf 6510223433)) (node (lf 9445818464107210014928) (lf 7674737328758622568468) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 122889) (lf 819750794189783086) (lf 122889) (lf 122889)) (node (lf 1515703) (lf 7896026213243641315372) (lf 1515703) (lf 1515703)) (node (lf 761883) (lf 1130512369261789222) (lf 761883) (lf 761883)) (node (lf 9445872513899808129212) (lf 9076734934150581715000) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1220745) (lf 1080973869248479299) (lf 1220745) (lf 1220745)) (node (lf 12819292335) (lf 9298239972726016966702) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 140754334613612) (lf 1925283) (lf 1925283)) (node (lf 3440941) (lf 1153052362060709992) (lf 3440941) (lf 3440941))) (node (node (lf 12282290311) (lf 7084333436405832597532) (lf 12282290311) (lf 12282290311)) (node (lf 128106595131529) (lf 7822338327135587500096) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 1153052355618258952) (lf 68727060930605) (lf 68727060930605)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 8855256896282189807644) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 8265105225299742343240) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007367613317292) (lf 8707800028486463782924) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1646729) (lf 878297595452440606) (lf 1646729) (lf 1646729)) (node (lf 64325255864357) (lf 7527136360068471586846) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 1062934733606715404) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980628) (lf 9002947939163911618582) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12147925139) (lf 954870335466537012) (lf 12147925139) (lf 12147925139)) (node (lf 1564827) (lf 8855392013067104190508) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 936856485035114564) (lf 8389402717) (lf 8389402717)) (node (lf 3293443) (lf 9002947964452679057476) (lf 3293443) (lf 3293443))) (node (node (lf 990895282651873420) (lf 1080980466318344259) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 46734412161093) (lf 8265060178308352278580) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1152999579059339272) (lf 16443547845) (lf 16443547845)) (lf 3522875))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 8265060165114212745244) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 9298122900026426048596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 1153012773601722382) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112710479093899) (lf 963857187447791646) (lf 112710479093899) (lf 112710479093899)) (node (lf 34638441930791) (lf 9298077834343338311710) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426781003847) (lf 1130517865612050452) (lf 65426781003847) (lf 65426781003847)) (node (lf 1112522164304265398) (lf 9076734923155465437220) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10256632915856606773254) (lf 1008913531129298998) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389107765) (lf 7084369475098456277038) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 1130533262130511942) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 9076734941847163109446) (lf 3195157) (lf 3195157))) (node (node (lf 6510092319) (lf 1135030264486920288) (lf 6510092319) (lf 6510092319)) (node (lf 8486466154191170060422) (lf 7896071254737473241142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 1153022668803866632) (lf 16577847527) (lf 16577847527)) (lf 3408201))) (node (node (node (lf 13221601413) (lf 878296495806578716) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 7379472335485979164702) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510223433) (lf 698140414741495816) (lf 6510223433) (lf 6510223433)) (node (lf 141303419363537) (lf 9003083042754686468110) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3154370575) (lf 918841537910636588) (lf 3154370575) (lf 3154370575)) (node (lf 9076653868811560468630) (lf 8264925065921484406828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255893) (lf 1130512369127571492) (lf 15101255893) (lf 15101255893)) (node (lf 1711436585663037532) (lf 1153056755678101542) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 100615985488007) (lf 1008911876090257472) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592303) (lf 7822338317239982850094) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 1062977065811017832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 1153049061915164752) (lf 3195173) (lf 3195173))) (node (node (lf 10773348927598900822020) (lf 6641602571436743295004) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512069) (lf 8265105215404137693238) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461640) (lf 8781587002582412951560) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473749))) (node (node (node (lf 10134560903) (lf 954848888547205148) (lf 10134560903) (lf 10134560903)) (node (lf 1974445) (lf 6715425577628246376478) (lf 1974445) (lf 1974445)) (node (lf 132505178579145) (lf 1062934733338279944) (lf 132505178579145) (lf 132505178579145)) (node (lf 13651122103080490516530) (lf 9002947938064399990804) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 5435924489) (lf 954858784151855150) (lf 5435924489) (lf 5435924489)) (node (lf 516157) (lf 7527136367765052981292) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 1130534359494672422) (lf 1810635) (lf 1810635)) (node (lf 210014640652350) (lf 1153051259327840312) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 237595) (lf 954875284275494988) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 7896026217641687826484) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 140754334629998) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 9076870070726705397868) (lf 3359023) (lf 3359023))) (node (node (lf 1368229) (lf 7895990175650529263644) (lf 1368229) (lf 1368229)) (node (lf 8560226109437932765320) (lf 9298077853035035983936) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110016824868412175078228012) (lf 9076464693983683182604) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 7822284264148849655836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 9298239987019668127816) (lf 130305886871693) (lf 130305886871693)) (node (lf 925807) (lf 1153035863212032012) (lf 925807) (lf 925807))) (node (node (lf 11476770955) (lf 819741998096760862) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 8855301933377975222302) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544200348022960848916) (lf 1130504671069667342) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9298262528114529304756) (lf 9076897045045469675542) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10537312389) (lf 1008905279020490804) (lf 10537312389) (lf 10537312389)) (node (lf 2056371) (lf 9298122878036193493036) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 1062957274601717828) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 9003056050843736145988) (lf 3449251) (lf 3449251))) (node (node (lf 10551816850382935736334) (lf 1008923970718318659) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 117111747289221) (lf 8265096207105371308084) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 8707538817509052563464) (lf 7449944167) (lf 7449944167)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 15906218149) (lf 8265096193911231774748) (lf 15906218149) (lf 15906218149)) (node (lf 7449698375) (lf 8855446079352376918102) (lf 7449698375) (lf 7449698375)) (node (lf 62129856913489) (lf 8707745986390446866446) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552966797) (lf 1008913529518686238) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 9298113863140357341214) (lf 34638307581975) (lf 34638307581975)) (node (lf 1540278906820018198) (lf 140747891441684) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 7986913337) (lf 1153056755543883812) (lf 7986913337) (lf 7986913337))) (node (node (lf 10256777044239291965446) (lf 900825489529700416) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559221) (lf 8855256906177794457646) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 140750777180230) (lf 14967038111) (lf 14967038111)) (node (lf 3277079) (lf 9076843028238220197958) (lf 3277079) (lf 3277079))) (node (node (lf 794689) (lf 6346391615862070296604) (lf 794689) (lf 794689)) (node (lf 57729259987013) (lf 7822320307239519846454) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 8707745983091911983112) (lf 16577781927) (lf 16577781927)) (lf 3440973))) (node (node (node (lf 1105927) (lf 819744752848519196) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 8855211861385427648542) (lf 16040452263) (lf 16040452263)) (node (lf 794705) (lf 747682759421771784) (lf 794705) (lf 794705)) (node (lf 132507057856721) (lf 1153055654555844622) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86871016292486) (lf 1008900880973979692) (lf 86871016292486) (lf 86871016292486)) (node (lf 4362543159) (lf 7379508371979579588652) (lf 4362543159) (lf 4362543159)) (node (lf 1761481) (lf 1062939682415673380) (lf 1761481) (lf 1761481)) (node (lf 14020088509751603462204) (lf 1153029269094957112) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 7896026205551422750854) (lf 1135012667535679552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309023) (lf 8265096203806836424750) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 140754334580840) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 9003083079038570184784) (lf 3326245) (lf 3326245))) (node (node (lf 8412526040113556504708) (lf 7527046286976412385308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035271) (lf 9298167919530025418806) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 8707908112678497615880) (lf 15906726091) (lf 15906726091)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 1008895937198424092) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 7822230222052832739358) (lf 1466419) (lf 1466419)) (node (lf 131955422757064) (lf 1098963530357309448) (lf 131955422757064) (lf 131955422757064)) (node (lf 16577880275) (lf 1153052356423565332) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 1008913530592428078) (lf 1204243) (lf 1204243)) (node (lf 516147) (lf 8855301941074556616748) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1130511270958104632) (lf 1827019) (lf 1827019)) (node (lf 141304224686305) (lf 9076897063737167347768) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1302683) (lf 1008918479804039244) (lf 1302683) (lf 1302683)) (node (lf 17248559293) (lf 7379562419573154644020) (lf 17248559293) (lf 17248559293)) (node (lf 7047258149) (lf 140753864188020) (lf 7047258149) (lf 7047258149)) (node (lf 3375413) (lf 1153056760375722092) (lf 3375413) (lf 3375413))) (node (node (lf 1908903) (lf 6715425576528734748700) (lf 1908903) (lf 1908903)) (node (lf 13758980235) (lf 9298113881832055013440) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 8560117989505461846028) (lf 139104396091621) (lf 139104396091621)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 9298023790048298139676) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 9298113888429124780108) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960495) (lf 9076870017950147264524) (lf 7449960495) (lf 7449960495))) (node (node (lf 7453250302387237781643) (lf 900809546275553310) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 7896107270340352737310) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509764628) (lf 1062934733740933134) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 974935) (lf 7674728330355460833316) (lf 974935) (lf 974935))) (node (node (lf 14295408773) (lf 1135006073083625524) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150015983770) (lf 6715425586424339398702) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 1130538759554515012) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 1153051260133146692) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459926) (lf 1135024764781297750) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670170696942895236) (lf 8855401024664405458996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 7305658325498614562824) (lf 7449927719) (lf 7449927719)) (lf 3293509))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 8855401011470265925660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504262754050588686) (lf 137997836312584) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1657386792662138960) (lf 1153030365788028942) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 918828892453707914) (lf 1134996726899245086) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802102669479) (lf 8855446048566051340318) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134423) (lf 1130512368188047382) (lf 14430134423) (lf 14430134423)) (node (lf 1693418338862825528) (lf 7674737338654227218470) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10671546503) (lf 918841539252813888) (lf 10671546503) (lf 10671546503)) (node (lf 12685058221) (lf 7896071250339426730030) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 1130533262801600592) (lf 15101321425) (lf 15101321425)) (node (lf 3359007) (lf 1153052359779008582) (lf 3359007) (lf 3359007))) (node (node (lf 352291) (lf 7379409283991684235292) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 9298059833138968330294) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161895) (lf 7674737322161552801800) (lf 7584161895) (lf 7584161895)) (lf 3359055))) (node (node (node (lf 4764803079) (lf 878307490923020316) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 7084333437505344225310) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 882790748243132424) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419314385) (lf 7305793440084505690132) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 783713206178758790) (lf 1080971124496269356) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416639157) (lf 8855247897879028072492) (lf 12416639157) (lf 12416639157)) (node (lf 1843401) (lf 1130538757407031332) (lf 1843401) (lf 1843401)) (node (lf 141304224653533) (lf 8560226100085774745656) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12416376969) (lf 963880277192015939) (lf 12416376969) (lf 12416376969)) (node (lf 516127) (lf 8855401021365870575662) (lf 516127) (lf 516127)) (node (lf 1892547) (lf 1130537662727225452) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 1153055658985029712) (lf 3309863) (lf 3309863))) (node (node (lf 10847144912192639614982) (lf 8855211860285916020764) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027399365) (lf 7896107289032050409536) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 9003074032256896827400) (lf 1941613) (lf 1941613)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 1080949679992627228) (lf 13356032135) (lf 13356032135)) (node (lf 16308936883) (lf 9297969747952281223198) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 140747891343368) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 7674584207470803320854) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013707411) (lf 819754099167117364) (lf 12013707411) (lf 12013707411)) (node (lf 11584834534455200006170) (lf 8265042159511796252716) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056403) (lf 1062950677531951160) (lf 2056403) (lf 2056403)) (node (lf 141304157569248) (lf 8560181070686570725444) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1946329101) (lf 1135019267223158860) (lf 1946329101) (lf 1946329101)) (node (lf 581699) (lf 8265006135112823734324) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 6789032397843495747592) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 1153056760912593012) (lf 3424567) (lf 3424567))) (node (node (lf 1908901) (lf 8264952078723155656732) (lf 1908901) (lf 1908901)) (node (lf 59928551710789) (lf 8855446067257749012544) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 9002893890470824935436) (lf 139104127590605) (lf 139104127590605)) (lf 3178857))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 3154485291) (lf 7527091322972686172188) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 8265096218100487585864) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855504637150434525356) (lf 9076689873965052117004) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13490004103) (lf 774708756708950046) (lf 13490004103) (lf 13490004103)) (node (lf 31339638579237) (lf 8855256897381701435422) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 1130504670935449612) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461525) (lf 8560172038198548529174) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182836931262867980292) (lf 918833290969448500) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2056381) (lf 8265060173910305767468) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 140754334187576) (lf 1810525) (lf 1810525)) (node (lf 1157563658807279808) (lf 8560226106682844512324) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 846763051944411276) (lf 1008922871206674499) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1663171) (lf 8855337974269622157364) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 8781289765007005958152) (lf 16443613413) (lf 16443613413)) (lf 3391803))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 11068532865973856010252) (lf 9298059818845317169180) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707800064226900869260) (lf 9298167931624653324364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080995317913796782) (lf 7674584203072756809742) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5167751181) (lf 954849988058832926) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424645268) (lf 7896125284738862252062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 1130494775867523092) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259798) (lf 8707800041680603316260) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47830836371475) (lf 954863182198366262) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389140541) (lf 8264952088618760306734) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 1044943975603830854) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 8707800060372300988486) (lf 3457297) (lf 3457297))) (node (node (lf 6509813789) (lf 1080987068958376032) (lf 6509813789) (lf 6509813789)) (node (lf 1035945575462789314) (lf 7379562420672666271798) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 7305739390291907379208) (lf 16577798375) (lf 16577798375)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 878288799225069596) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852390) (lf 6420241643651337650206) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510223437) (lf 1130481580922486792) (lf 6510223437) (lf 6510223437)) (node (lf 141303419363561) (lf 9076734911060837531662) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3154370575) (lf 864785697394393132) (lf 3154370575) (lf 3154370575)) (node (lf 9076653869361651925142) (lf 7379481350381815316524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577650839) (lf 140754333909014) (lf 16577650839) (lf 16577650839)) (node (lf 2056435) (lf 9076734924254977064998) (lf 2056435) (lf 2056435))) (node (node (lf 14429905047) (lf 963875879145463872) (lf 14429905047) (lf 14429905047)) (node (lf 16980091037) (lf 8265042160611307880494) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564942032) (lf 1130538760359821392) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211553) (lf 8781695128555888640080) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 8855148809891132719132) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077023300) (lf 8265096208204882935862) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16175145189) (lf 1153030365385375752) (lf 16175145189) (lf 16175145189)) (lf 3375445))) (node (node (node (lf 4764917767) (lf 918820090991370268) (lf 4764917767) (lf 4764917767)) (node (lf 1974447) (lf 8264925058224903012382) (lf 1974447) (lf 1974447)) (node (lf 7583965257) (lf 1130517864806744072) (lf 7583965257) (lf 7583965257)) (node (lf 1990771) (lf 8560181044298291658772) (lf 1990771) (lf 1990771))) (node (node (lf 5435940873) (lf 864786796906020910) (lf 5435940873) (lf 5435940873)) (node (lf 12953526453) (lf 8264961094718503436332) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 1130517866820010022) (lf 680011) (lf 680011)) (node (lf 9335178535360133824700) (lf 1153035866164822072) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1515669) (lf 1080973874818842696) (lf 1515669) (lf 1515669)) (node (lf 12819292319) (lf 7084369478396991160372) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 1130537662861443182) (lf 1990851) (lf 1990851)) (node (lf 3457325) (lf 9076897090125446414440) (lf 3457325) (lf 3457325))) (node (node (lf 15503515783) (lf 7379481341585722294300) (lf 15503515783) (lf 15503515783)) (node (lf 15638077641) (lf 7896125303430559924288) (lf 15638077641) (lf 15638077641)) (node (lf 62129722466349) (lf 1153055654153191432) (lf 62129722466349) (lf 62129722466349)) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 9297978754052024352796) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323595) (lf 9298122893429356281928) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 8781587004781436207116) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 810737553727979550) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 7822284265248361283614) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 1130534357749841932) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041812513980596) (lf 9076734915458884042774) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14295408787) (lf 963869282075697204) (lf 14295408787) (lf 14295408787)) (node (lf 2056383) (lf 9298113870836938735660) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 1130517868833275972) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 9076734940747651481668) (lf 3318163) (lf 3318163))) (node (node (lf 8117414155484147122316) (lf 1135023665269669972) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 8855355988668131672116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 6124994647185017716744) (lf 16443547813) (lf 16443547813)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 8855355975473992138780) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747527) (lf 8855446078252865290324) (lf 7449747527) (lf 7449747527)) (node (lf 1974385) (lf 7674674275065304383502) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835723) (lf 963877533244899358) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772698647) (lf 7896161313535881281566) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 1130531059751780372) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805122822326) (lf 1153035864822644772) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10256777031044682629126) (lf 1080963977066709046) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094009373) (lf 7379517380278345973806) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 1130534361642156102) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 1153035867104346182) (lf 3277077) (lf 3277077))) (node (node (lf 532509) (lf 1135039058432458864) (lf 532509) (lf 532509)) (node (lf 1035945575395639430) (lf 8265006136212335362102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 7305793433487435923464) (lf 16040911047) (lf 16040911047)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 783715955829489692) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 7822194193255813709854) (lf 11745452199) (lf 11745452199)) (node (lf 7583965257) (lf 1130485978969063432) (lf 7583965257) (lf 7583965257)) (node (lf 17248952559) (lf 9076870019049658892302) (lf 17248952559) (lf 17248952559))) (node (node (lf 96217938911371) (lf 954857684640227372) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515577) (lf 8855220876281263800364) (lf 1515577) (lf 1515577)) (node (lf 1761493) (lf 936838892849070116) (lf 1761493) (lf 1761493)) (node (lf 1711436585663037500) (lf 7305793459875714990136) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118208171532423) (lf 1008913531800387648) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592287) (lf 8265060175009817395246) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 1130534363923857512) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 9003074071839315427408) (lf 3227941) (lf 3227941))) (node (node (lf 12148121765) (lf 6715389547731715719196) (lf 12148121765) (lf 12148121765)) (node (lf 128106595147973) (lf 8855401025763917086774) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 9002947931467330224136) (lf 7449976939) (lf 7449976939)) (lf 3539285))) (node (node (node (lf 11208302727) (lf 954870333855924252) (lf 11208302727) (lf 11208302727)) (node (lf 16174817453) (lf 7084360459103108497438) (lf 16174817453) (lf 16174817453)) (node (lf 132506252353741) (lf 1130533257969762312) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577896691) (lf 9076734914359372414996) (lf 16577896691) (lf 16577896691))) (node (node (lf 663565) (lf 963865983540813870) (lf 663565) (lf 663565)) (node (lf 499763) (lf 7822284272944942678060) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 1130537658029604902) (lf 2056413) (lf 2056413)) (node (lf 25636552766) (lf 9003083065844430651448) (lf 25636552766) (lf 25636552766))) (node (node (lf 253979) (lf 963882476215304259) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 8264961099116549947444) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 1108019656671526939) (lf 7315726437) (lf 7315726437)) (node (lf 3408175) (lf 1153052362329145452) (lf 3408175) (lf 3408175))) (node (node (lf 11208532105) (lf 8264925057125391384604) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 7896161332227578953792) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 7674584201973245181964) (lf 139104396091627) (lf 139104396091627)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 7896071240443822080028) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 7896161338824648720460) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210991) (lf 9076842996352382992396) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 864780749256523806) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 9298023791147809767454) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308438262509879316) (lf 1130512367651176462) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135041811574325428) (lf 1153056754604359702) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12147990677) (lf 1008913530995081268) (lf 12147990677) (lf 12147990677)) (node (lf 1400987) (lf 8855446056262632734764) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 1130533261996294212) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 9076843027138708570180) (lf 3482023) (lf 3482023))) (node (node (lf 105014031999119) (lf 1008923977362178134) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172896167502018) (lf 8855392017465150701620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 7674584199774221926408) (lf 7047274567) (lf 7047274567)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 12684992653) (lf 8855392004271011168284) (lf 12684992653) (lf 12684992653)) (node (lf 7449665551) (lf 9298167937122211463254) (lf 7449665551) (lf 7449665551)) (node (lf 62129722695761) (lf 8781532962685419290638) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 774704907278172292) (lf 1080953531370700830) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65425170161703) (lf 8265105202209998159902) (lf 65425170161703) (lf 65425170161703)) (node (lf 1540295949585891350) (lf 140754333892628) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 7986815033) (lf 7674674288259443916838) (lf 7986815033) (lf 7986815033))) (node (node (lf 10671546515) (lf 900827140743299136) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 7379562416274619760686) (lf 12953559213) (lf 12953559213)) (node (lf 123160269340830) (lf 140754334302278) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375389) (lf 1153049061244076102) (lf 3375389) (lf 3375389))) (node (node (lf 1297089473536049180) (lf 6420178592157042720796) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 40136939708425) (lf 7896107283534492270646) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 9002893888271801679880) (lf 15503777959) (lf 15503777959)) (lf 3457357))) (node (node (node (lf 1006706695) (lf 878301993364799516) (lf 1006706695) (lf 1006706695)) (node (lf 12819226767) (lf 9297933719155262193694) (lf 12819226767) (lf 12819226767)) (node (lf 925777) (lf 1130494775062216712) (lf 925777) (lf 925777)) (node (lf 16175177961) (lf 1153056754067488782) (lf 16175177961) (lf 16175177961))) (node (node (lf 95667109314694) (lf 1008913530458210348) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543157) (lf 7527082324569524437036) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 1130533259848810532) (lf 15101239497) (lf 15101239497)) (node (lf 141304224719085) (lf 7674737348549831868472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10134659209) (lf 1135014321366990912) (lf 10134659209) (lf 10134659209)) (node (lf 516151) (lf 8855392014166615818286) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 1071986464089030764) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 9076870055333542608976) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 7822194192156302082076) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 9298239977124063477814) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 9076842994153359736840) (lf 15906726059) (lf 15906726059)) (lf 3473751))) (node (node (node (lf 13355835527) (lf 1008892084880957468) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 7896017198347805163550) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430988) (lf 1130537656016338952) (lf 131956429430988) (lf 131956429430988)) (node (lf 2007157) (lf 9076897043945958047764) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 1080971124630487086) (lf 1543675923) (lf 1543675923)) (node (lf 516139) (lf 9298023798844391161900) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1130512370469748792) (lf 2056415) (lf 2056415)) (node (lf 141304224686273) (lf 1153055657374416952) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1269907) (lf 1080976071694614604) (lf 1269907) (lf 1269907)) (node (lf 17248559289) (lf 7527136372163099492404) (lf 17248559289) (lf 17248559289)) (node (lf 7315693605) (lf 140754334679156) (lf 7315693605) (lf 7315693605)) (node (lf 3391797) (lf 9076897093423981297774) (lf 3391797) (lf 3391797))) (node (node (lf 15637733513) (lf 7084360458003596869660) (lf 15637733513) (lf 15637733513)) (node (lf 1053954476615417994) (lf 8265105220901695832128) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091597) (lf 8781478918390379118604) (lf 139104396091597) (lf 139104396091597)) (lf 3195235)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 11068316684945203691532) (lf 7822320292945868685340) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121509793800333) (lf 8265105227498765598796) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960495) (lf 1153052355886694412) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 900806791725080606) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 8265042151815214858270) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 1071941932995690510) (lf 14295916741) (lf 14295916741)) (node (lf 974903) (lf 1153029267752779812) (lf 974903) (lf 974903))) (node (node (lf 14295670933) (lf 1135014320561684532) (lf 14295670933) (lf 14295670933)) (node (lf 1548349) (lf 7084360467899201519662) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 140750642962500) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 9076897070334237114436) (lf 3211529) (lf 3211529))) (node (node (lf 999903581552459918) (lf 1135024762163740739) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172895966150788) (lf 9298122882434240004148) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 7674593206973476683784) (lf 7986798663) (lf 7986798663)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 9298122869240100470812) (lf 1433647) (lf 1433647)) (node (lf 1504262754050555918) (lf 17181925403) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 1657386792527921232) (lf 8560226076996030562318) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7527046286980775231620) (lf 1134993975838007326) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669463) (lf 9298167906335885885470) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038151) (lf 1130531059885998102) (lf 14967038151) (lf 14967038151)) (node (lf 206716105818168) (lf 1153030367398641702) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 12282224791) (lf 954868685058244672) (lf 12282224791) (lf 12282224791)) (node (lf 12685058205) (lf 8265006131814288850990) (lf 12685058205) (lf 12685058205)) (node (lf 17248821471) (lf 1071971067906097179) (lf 17248821471) (lf 17248821471)) (node (lf 3408159) (lf 9076897071433748742214) (lf 3408159) (lf 3408159))) (node (node (lf 1351843) (lf 7526983236581629083676) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 7896125297933001785398) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161893) (lf 8560181037701221892104) (lf 7584161893) (lf 7584161893)) (lf 3408207))) (node (node (node (lf 1543626759) (lf 900809546141335580) (lf 1543626759) (lf 1543626759)) (node (lf 1433773) (lf 7379481342685233922078) (lf 1433773) (lf 1433773)) (node (lf 6510223437) (lf 1130511267736879112) (lf 6510223437) (lf 6510223437)) (node (lf 17248952553) (lf 7674728321559367811092) (lf 17248952553) (lf 17248952553))) (node (node (lf 1006739465) (lf 1135001675037114412) (lf 1006739465) (lf 1006739465)) (node (lf 12416639157) (lf 9297969755648862617644) (lf 12416639157) (lf 12416639157)) (node (lf 123159665344712) (lf 140754334023716) (lf 123159665344712) (lf 123159665344712)) (node (lf 9445872513900345131228) (lf 8707800052675719594040) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237129) (lf 963880284506996808) (lf 1237129) (lf 1237129)) (node (lf 12953575607) (lf 9298122879135705120814) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1108015258624950299) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 1153056758496673872) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120685952352403462) (lf 9297933718055750565916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035269) (lf 8265042170506912530496) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722712141) (lf 9076861008551869251592) (lf 62129722712141) (lf 62129722712141)) (lf 3391835))) (node (node (node (lf 1122313) (lf 1080971123422527516) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 7084369466302363254814) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 140754333794312) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 7305658333195195957270) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 864790095440904244) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 8855337969871575646252) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1130533261190987832) (lf 1728667) (lf 1728667)) (node (lf 141304157569216) (lf 8707755023276515573828) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 6241361941) (lf 1135019264605519939) (lf 6241361941) (lf 6241361941)) (node (lf 614467) (lf 8855301945472603127860) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 8707493781512778776584) (lf 15906709733) (lf 15906709733)) (lf 3506487)) (node (node (lf 1515657) (lf 8855247889082935050268) (lf 1515657) (lf 1515657)) (node (lf 59928820162629) (lf 9298167925027583557696) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 9076680866765797359628) (lf 139104127590573) (lf 139104127590573)) (lf 3211625))))) (node (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (node (lf 3154468875) (lf 7896026204447548293148) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947084) (lf 8855392028460266979400) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368015970476) (lf 1153030365653811212) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1122437) (lf 878296495940796446) (lf 1122437) (lf 1122437)) (node (lf 31339638579221) (lf 9297978755151535980574) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929188018558074372242) (lf 1130517865075179532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461493) (lf 7674737329858134196246) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182981059645083369476) (lf 918833285130903604) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564851) (lf 7896161321232462676012) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 891820488761327684) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 8707800059272789360708) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 1008922877850550356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728707) (lf 9298059832039456702516) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 9002650693891923230728) (lf 15906676933) (lf 15906676933)) (lf 3473723))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 11611234469) (lf 7822338307344378200092) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132620) (lf 9298239989218691383372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957436268718) (lf 8781388847497343172622) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 42334217805837) (lf 954870333990141982) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 8265060166213724373022) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1130504671472320532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259766) (lf 8781587017975575740452) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 47830836371463) (lf 963877534855512118) (lf 47830836371463) (lf 47830836371463)) (node (lf 4094074925) (lf 8855247898978539700270) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 1130531063107223622) (lf 14832803997) (lf 14832803997)) (node (lf 3522835) (lf 8781587036667273412678) (lf 3522835) (lf 3522835))) (node (node (lf 532511) (lf 1135030262339436640) (lf 532511) (lf 532511)) (node (lf 963880284776317062) (lf 7527136373262611120182) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 7674674271766769500168) (lf 15638257863) (lf 15638257863)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 774708756574732316) (lf 10000375941) (lf 10000375941)) (node (lf 11142328842320922066958) (lf 6641602572536254922782) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7583965261) (lf 698139315229851656) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 9076861011850404134926) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253967) (lf 864785690951942188) (lf 253967) (lf 253967)) (node (lf 9076626847213796245654) (lf 7527055302971760164908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1130504672546062372) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 9076861025044543668262) (lf 2056427) (lf 2056427))) (node (node (lf 100615985488019) (lf 963877535526600768) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 8855337970971087274030) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 140751447654427) (lf 843877) (lf 843877)) (node (lf 3244321) (lf 9003056057440805912656) (lf 3244321) (lf 3244321))) (node (node (lf 10773132750418740527108) (lf 9297870667660967264284) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12101532526851584983048) (lf 8855392018564662329398) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15638241481) (lf 8560226073697495678984) (lf 15638241481) (lf 15638241481)) (lf 3391829))) (node (node (node (lf 4765048839) (lf 918841536836894748) (lf 4765048839) (lf 4765048839)) (node (lf 16174817455) (lf 8855220868584682405918) (lf 16174817455) (lf 16174817455)) (node (lf 7584096337) (lf 1044920334828765192) (lf 7584096337) (lf 7584096337)) (node (lf 7986913395) (lf 1153030366190682132) (lf 7986913395) (lf 7986913395))) (node (node (lf 663567) (lf 864786790463569966) (lf 663567) (lf 663567)) (node (lf 1515701) (lf 8855256905078282829868) (lf 1515701) (lf 1515701)) (node (lf 1558296054108602394) (lf 1130531060959739942) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 7986864191) (lf 1153049060304551992) (lf 7986864191) (lf 7986864191))) (node (node (lf 1515657) (lf 1135017065582231619) (lf 1515657) (lf 1515657)) (node (lf 12819226783) (lf 7379517383576880857140) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 1108016360619688046) (lf 1990819) (lf 1990819)) (node (lf 3506477) (lf 1153055660595642472) (lf 3506477) (lf 3506477))) (node (node (lf 100617059360903) (lf 7527055294175667142684) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027399305) (lf 8265060184905422045248) (lf 14027399305) (lf 14027399305)) (node (lf 68726792233005) (lf 1153056753664835592) (lf 68726792233005) (lf 68726792233005)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 7379562406379015110684) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 8855446071655795523656) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929839) (lf 9002947933666353479692) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1006739467) (lf 810734798842003486) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 7896071241543333707806) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1130538755796418572) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 1153049058022850582) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 99516339626131) (lf 963877534721294388) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 8265105209906579554348) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 1044942876092203076) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 1153035866970128452) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1135023662652096579) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 9298077846437966217268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 7305586267904576503816) (lf 15369543845) (lf 15369543845)) (lf 3375425))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 12684992677) (lf 9298077833243826683932) (lf 12684992677) (lf 12684992677)) (node (lf 5436399631) (lf 9298167936022699835476) (lf 5436399631) (lf 5436399631)) (node (lf 62129856946281) (lf 8781478919489890746382) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95118293049477) (lf 1008895937332641822) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 8265096195010743402526) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1062934734143586324) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 9076861023945032040484) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10256777044239291965458) (lf 1080963973643788342) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8389107757) (lf 7896026214343152943150) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 1130537660177088582) (lf 15101321431) (lf 15101321431)) (node (lf 3293461) (lf 8707908146763358076998) (lf 3293461) (lf 3293461))) (node (node (lf 794653) (lf 1135039055815114819) (lf 794653) (lf 794653)) (node (lf 1646665) (lf 8855301946572114755638) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 7674728314962298044424) (lf 16040911015) (lf 16040911015)) (lf 3375437))) (node (node (node (lf 13221666949) (lf 878297595318222876) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 7895981169550786134046) (lf 11745452175) (lf 11745452175)) (node (lf 663625) (lf 738675560167014408) (lf 663625) (lf 663625)) (node (lf 16175194321) (lf 1153052356020912142) (lf 16175194321) (lf 16175194321))) (node (node (lf 96217938911367) (lf 963864884029186092) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737953558581) (lf 9297942734051098345516) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101255881) (lf 1130517866685792292) (lf 15101255881) (lf 15101255881)) (node (lf 1711436585662906428) (lf 7674728341350577111096) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 118209782210711) (lf 1080969474624847936) (lf 118209782210711) (lf 118209782210711)) (node (lf 532543) (lf 9298077843139431333934) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1130537662458789992) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 9076861048134287851600) (lf 3260709) (lf 3260709))) (node (node (lf 12148056197) (lf 7084324429206577840156) (lf 12148056197) (lf 12148056197)) (node (lf 110514274869385) (lf 9298122883533751631926) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960491) (lf 9076734907762302648328) (lf 7449960491) (lf 7449960491)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 963859940924637212) (lf 13355786375) (lf 13355786375)) (node (lf 1974465) (lf 7379508364282998194206) (lf 1974465) (lf 1974465)) (node (lf 132506252353737) (lf 1071941932593037320) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662547) (lf 1153035863748902932) (lf 16443662547) (lf 16443662547))) (node (node (lf 663561) (lf 1008901984982138926) (lf 663561) (lf 663561)) (node (lf 499755) (lf 7896071249239915102252) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 1130538757541249062) (lf 1810587) (lf 1810587)) (node (lf 25636487230) (lf 9076870042139403075640) (lf 25636487230) (lf 25636487230))) (node (node (lf 221203) (lf 1008918477656555596) (lf 221203) (lf 221203)) (node (lf 12953575609) (lf 8855256909476329340980) (lf 12953575609) (lf 12953575609)) (node (lf 7852597349) (lf 1130538762775740532) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 9076897092324469669996) (lf 3457327) (lf 3457327))) (node (node (lf 1515687) (lf 8855220867485170778140) (lf 1515687) (lf 1515687)) (node (lf 630859) (lf 8265096213702441074752) (lf 630859) (lf 630859)) (node (lf 139104127639757) (lf 8781388846397831544844) (lf 139104127639757) (lf 139104127639757)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 8265006121918684200988) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 8265096220299510841420) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 9076861010750892507148) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 864777994370547742) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 7527172388865490616350) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308434414017740820) (lf 1130517865209397262) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 7674593222366639472676) (lf 2023543) (lf 2023543))) (node (node (lf 14295474325) (lf 1080962877555081268) (lf 14295474325) (lf 14295474325)) (node (lf 2056363) (lf 9298167914032467279916) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 1130534361507938372) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1153049061109858372) (lf 3547567) (lf 3547567))) (node (node (lf 855771350710796430) (lf 1080981569252753494) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7822338331541218279556) (lf 9298113875234985246772) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 8707601867903835865096) (lf 7047274535) (lf 7047274535)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 15906218125) (lf 9298113862040845713436) (lf 15906218125) (lf 15906218125)) (node (lf 1504262754050588742) (lf 9298239994716249522262) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1657386792662171752) (lf 9076680867865308987406) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 918820095354028164) (lf 1080950779504255006) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633159703) (lf 8855401012569777553438) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419007622332438) (lf 1130504671606538262) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852597305) (lf 7674728331454972461094) (lf 7852597305) (lf 7852597305))) (node (node (lf 12282159251) (lf 918839888039215168) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 7527136368864564609070) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1130531063778312272) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 9076861042636729712710) (lf 3391773) (lf 3391773))) (node (node (lf 303139) (lf 6641539521041959993372) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 8265042165009354391606) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 9076680864566774104072) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490125))) (node (node (node (lf 1543577607) (lf 864780749122306076) (lf 1543577607) (lf 1543577607)) (node (lf 16040452239) (lf 6641611579735509680158) (lf 16040452239) (lf 16040452239)) (node (lf 53331750395977) (lf 828747552714588168) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248952557) (lf 7674584206371291693076) (lf 17248952557) (lf 17248952557))) (node (node (lf 95668115988618) (lf 1080958479508570156) (lf 95668115988618) (lf 95668115988618)) (node (lf 1405158271937331252) (lf 7822230229749414133804) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1843413) (lf 1130534359360454692) (lf 1843413) (lf 1843413)) (node (lf 141304224719069) (lf 8560181064089500958776) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416376981) (lf 918844288233209928) (lf 12416376981) (lf 12416376981)) (node (lf 4228243487) (lf 9298113871936450363438) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1130534364192292972) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 1153052360450097232) (lf 3211559) (lf 3211559))) (node (node (lf 10847144912193109418018) (lf 7895981168451274506268) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13490512009) (lf 7527172407557188288576) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 1153049057083326472) (lf 15772246187) (lf 15772246187)) (lf 3490135))) (node (node (node (lf 11208417415) (lf 1008913529384468508) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 8264952079822667284510) (lf 12282405043) (lf 12282405043)) (node (lf 131956429430984) (lf 1107970729612066824) (lf 131956429430984) (lf 131956429430984)) (node (lf 7852679221) (lf 1153055654958497812) (lf 7852679221) (lf 7852679221))) (node (node (lf 82814444134824463330082835) (lf 1135002774548742190) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 516123) (lf 7822320301741961707564) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 1130517868027969592) (lf 1826971) (lf 1826971)) (node (lf 141304224555201) (lf 1153056756886061112) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1269899) (lf 1080976068271767619) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 7822284277342989189172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 140753998102555) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 1153055660998295662) (lf 3424565) (lf 3424565))) (node (node (lf 1515685) (lf 7822230220953321111580) (lf 1515685) (lf 1515685)) (node (lf 1679437) (lf 8855401031261475225664) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 9076626823570268815372) (lf 139104396091565) (lf 139104396091565)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856059428) (lf 7896107269240841109532) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886822541) (lf 8855401037858544992332) (lf 130305886822541) (lf 130305886822541)) (node (lf 909359) (lf 1153055654421626892) (lf 909359) (lf 909359))) (node (node (lf 5167489035) (lf 900827138461597726) (lf 5167489035) (lf 5167489035)) (node (lf 9002857885867424759956) (lf 8855337962174994251806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416773) (lf 1130534357884059662) (lf 16443416773) (lf 16443416773)) (node (lf 7986667575) (lf 7674737337554715590692) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 864791194952532022) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575925) (lf 7527082325669036064814) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 140754334285892) (lf 16980386013) (lf 16980386013)) (node (lf 3227913) (lf 1153055658179723332) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140077751713934) (lf 1135024766928781398) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 8855446060660679245876) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 8707610875103090622472) (lf 7986798631) (lf 7986798631)) (lf 3162439))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 8855446047466539712540) (lf 61026049810471) (lf 61026049810471)) (node (lf 1504262753647902734) (lf 698134917183275016) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 132507192107241) (lf 8707800029585975410702) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918828892453707908) (lf 1135014319085289502) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135801968320663) (lf 9298239963929923944478) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577716439) (lf 1062934734277804054) (lf 16577716439) (lf 16577716439)) (node (lf 206716105719864) (lf 8707800042780114944038) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 14429708439) (lf 954868679756505152) (lf 14429708439) (lf 14429708439)) (node (lf 16980091061) (lf 8855301942174068244526) (lf 16980091061) (lf 16980091061)) (node (lf 15101305041) (lf 1071971070926241872) (lf 15101305041) (lf 15101305041)) (node (lf 3440927) (lf 1153055658313941062) (lf 3440927) (lf 3440927))) (node (node (lf 1368227) (lf 7822131141761518780444) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 8265060179407863906358) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161865) (lf 8707754990291166740488) (lf 7584161865) (lf 7584161865)) (lf 3457359))) (node (node (node (lf 2617368583) (lf 900805692213452828) (lf 2617368583) (lf 2617368583)) (node (lf 12953444525) (lf 7527055295275178770462) (lf 12953444525) (lf 12953444525)) (node (lf 7583965261) (lf 891797947497889800) (lf 7583965261) (lf 7583965261)) (node (lf 16175145169) (lf 8560172037099036901396) (lf 16175145169) (lf 16175145169))) (node (node (lf 122893) (lf 1135001672419401772) (lf 122893) (lf 122893)) (node (lf 12953526455) (lf 7084369473998944649260) (lf 12953526455) (lf 12953526455)) (node (lf 761939) (lf 1130504672680280102) (lf 761939) (lf 761939)) (node (lf 9445872513900345131196) (lf 8781587028970692018232) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1515671) (lf 1008916280780783688) (lf 1515671) (lf 1515671)) (node (lf 12953575599) (lf 8855446057362144362542) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1108015261108060268) (lf 1990891) (lf 1990891)) (node (lf 3375405) (lf 9076861061328427384936) (lf 3375405) (lf 3375405))) (node (node (lf 12282355879) (lf 6641611578635998052380) (lf 12282355879) (lf 12282355879)) (node (lf 15638012101) (lf 8855337980866691924032) (lf 15638012101) (lf 15638012101)) (node (lf 68726792478765) (lf 1153051256106614792) (lf 68726792478765) (lf 68726792478765)) (lf 3440987))) (node (node (node (lf 4899020805) (lf 1134996726765027356) (lf 4899020805) (lf 4899020805)) (node (lf 16308953267) (lf 7379517371482252951582) (lf 16308953267) (lf 16308953267)) (node (lf 5704933395) (lf 698136016963354636) (lf 5704933395) (lf 5704933395)) (node (lf 7852433461) (lf 1153012774138593302) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 864790088998453300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548467) (lf 9298059827641410191404) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130534360702631992) (lf 2056395) (lf 2056395)) (node (lf 141304157438144) (lf 9002902928456405270596) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 6241361933) (lf 1135019269370642508) (lf 6241361933) (lf 6241361933)) (node (lf 680003) (lf 9298023803242437673012) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 9076428662987640897544) (lf 16443580645) (lf 16443580645)) (lf 3522871)) (node (node (lf 1908921) (lf 9297969746852769595420) (lf 1908921) (lf 1908921)) (node (lf 44535388872717) (lf 9298239982621621616704) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 1153029266142167052) (lf 139104127393965) (lf 139104127393965)) (lf 3309929))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (node (lf 7181033515) (lf 8264961085922410414108) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939107644646129676) (lf 9298113886230101524552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298226494919463764140) (lf 8560226075896518934540) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13490004101) (lf 783715955963707422) (lf 13490004101) (lf 13490004101)) (node (lf 31339638464533) (lf 7379562407478526738462) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 1130531059214909452) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 8781587010278994346006) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10537312403) (lf 954862087988478004) (lf 10537312403) (lf 10537312403)) (node (lf 1564843) (lf 8265096202707324796972) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1130512371275055172) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 8781587035567761784900) (lf 3219847) (lf 3219847))) (node (node (lf 990895282651873428) (lf 1080980469741125716) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1613893) (lf 7822338320538517733428) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 9076437670186895654920) (lf 15906676901) (lf 15906676901)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234445) (lf 7896125283639350624284) (lf 11611234445) (lf 11611234445)) (node (lf 8707854107422429315212) (lf 8265105231896812109908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436235950) (lf 9076536752677232869390) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 95118293049483) (lf 963859941058854942) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772796967) (lf 8855355976573503766558) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1130512368053829652) (lf 1761367) (lf 1761367)) (node (lf 135805928128694) (lf 9002947946860493013028) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 47832447049751) (lf 1008906383028650038) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 9297969756748374245422) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 1062958374113345606) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 9002947965552190685254) (lf 3178773) (lf 3178773))) (node (node (lf 794655) (lf 1135030259721961539) (lf 794655) (lf 794655)) (node (lf 1035937878814244998) (lf 7822284278442500816950) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 8560117987306438590472) (lf 15638257831) (lf 15638257831)) (lf 3375433))) (node (node (node (lf 11074117765) (lf 774704902311346204) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594852366) (lf 7084324430306089467934) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 663629) (lf 1130484879457419272) (lf 663629) (lf 663629)) (node (lf 16175194345) (lf 1153051256509267982) (lf 16175194345) (lf 16175194345))) (node (node (lf 385039) (lf 900827139401121836) (lf 385039) (lf 385039)) (node (lf 9076653869361651826838) (lf 7822203208151649861676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 882795697320525860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 9076897053841562697766) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532435) (lf 1008911880586788928) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592311) (lf 9298059828740921819182) (lf 4362592311) (lf 4362592311)) (node (lf 827427) (lf 140754334384208) (lf 827427) (lf 827427)) (node (lf 3178789) (lf 9076843033735778336848) (lf 3178789) (lf 3178789))) (node (node (lf 10773348923200854310916) (lf 6420241642551826022428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455614661) (lf 9298113876334496874550) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145161) (lf 8707800026287440527368) (lf 16175145161) (lf 16175145161)) (lf 3424597))) (node (node (node (lf 9597689991) (lf 954852741669879836) (lf 9597689991) (lf 9597689991)) (node (lf 1581229) (lf 9297942726354516951070) (lf 1581229) (lf 1581229)) (node (lf 123709085556937) (lf 1130531058946473992) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986896947) (lf 8560226080294565445652) (lf 7986896947) (lf 7986896947))) (node (node (lf 106505) (lf 918829986596020270) (lf 106505) (lf 106505)) (node (lf 1581241) (lf 7379562415175108132908) (lf 1581241) (lf 1581241)) (node (lf 1827037) (lf 1062940781927301158) (lf 1827037) (lf 1827037)) (node (lf 25636552814) (lf 9076861034940148318264) (lf 25636552814) (lf 25636552814))) (node (node (lf 101165137297544) (lf 954875276826345539) (lf 101165137297544) (lf 101165137297544)) (node (lf 864796144030826654) (lf 7822239241346715402292) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8929278100447367282850) (lf 1130538762373087342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522861) (lf 1153056760107286632) (lf 3522861) (lf 3522861))) (node (node (lf 8486322024707295297670) (lf 7822203199355556839452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012041) (lf 8855355995265201438784) (lf 15638012041) (lf 15638012041)) (node (lf 110016382146554406048989228) (lf 8707502790911056789516) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 7527136358968959959068) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 9298167929425630068808) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897071) (lf 9076734909961325903884) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9597722763) (lf 878300893987373086) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 8265006123018195828766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879364) (lf 140754333827084) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1103514964915290292) (lf 9076861016248450646038) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108525670547) (lf 1008905283517022260) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466523) (lf 8855401020266358947884) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 1130531062973005892) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 8707908145663846449220) (lf 3416479) (lf 3416479))) (node (node (lf 2080563215) (lf 1135023667417153620) (lf 2080563215) (lf 2080563215)) (node (lf 117111747322053) (lf 7896161325630509187124) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 7674521149379438624776) (lf 1892455) (lf 1892455)) (lf 3408193))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 11611185293) (lf 7896161312436369653788) (lf 11611185293) (lf 11611185293)) (node (lf 7449747471) (lf 9298239993616737894484) (lf 7449747471) (lf 7449747471)) (node (lf 62129856946257) (lf 1153022669206519822) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112710479093893) (lf 1008893184392585246) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508503) (lf 8855392005370522796062) (lf 65424767508503) (lf 65424767508503)) (node (lf 1540295949585891398) (lf 1130538756333289492) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 7986913385) (lf 9076870031144286797860) (lf 7986913385) (lf 7986913385))) (node (node (lf 10256777044238822162438) (lf 1135007172595253302) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107741) (lf 8264961095818015064110) (lf 8389107741) (lf 8389107741)) (node (lf 15101321375) (lf 1130538759688732742) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 9003056051943247773766) (lf 3162391) (lf 3162391))) (node (node (lf 6510092317) (lf 1135039060579942512) (lf 6510092317) (lf 6510092317)) (node (lf 44535120453701) (lf 9298023804341949300790) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 8560172030501967134728) (lf 16577781959) (lf 16577781959)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 810737553593761820) (lf 13221798021) (lf 13221798021)) (node (lf 11745419407) (lf 8264916051025648255006) (lf 11745419407) (lf 11745419407)) (node (lf 7584096337) (lf 1130493675550572552) (lf 7584096337) (lf 7584096337)) (node (lf 141303419347177) (lf 9076897040647423164430) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 783713206178758790) (lf 1008900885470511148) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825655861) (lf 7084360466799689891884) (lf 3825655861) (lf 3825655861)) (node (lf 1843415) (lf 1130531060825522212) (lf 1843415) (lf 1843415)) (node (lf 1711436585126035516) (lf 8560172056890246201400) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118209782145159) (lf 1135012670153392192) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309039) (lf 7896161322331974303790) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1130538761970434152) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 1153051260938453072) (lf 3309861) (lf 3309861))) (node (node (lf 99517413499013) (lf 7379472334386467536924) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399367) (lf 8855446061760190873654) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 1153035862943596552) (lf 16040960235) (lf 16040960235)) (lf 3408215))) (node (node (node (lf 10134610055) (lf 963856087936163868) (lf 10134610055) (lf 10134610055)) (node (lf 131954281660588) (lf 7527082316872943042590) (lf 131954281660588) (lf 131954281660588)) (node (lf 123159329734856) (lf 1130534357481406472) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662515) (lf 9076861015148939018260) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225023080049508360) (lf 1008901980485607470) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 499739) (lf 8265006130714777223212) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 140754334040102) (lf 1827027) (lf 1827027)) (node (lf 210014640652350) (lf 1153052358839484472) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1286299) (lf 1008918473160097859) (lf 1286299) (lf 1286299)) (node (lf 17248559295) (lf 9297978767246163886132) (lf 17248559295) (lf 17248559295)) (node (lf 7047258181) (lf 140753863868443) (lf 7047258181) (lf 7047258181)) (node (lf 3522863) (lf 1153055660864077932) (lf 3522863) (lf 3522863))) (node (node (lf 1368201) (lf 9297942725255005323292) (lf 1368201) (lf 1368201)) (node (lf 15772262603) (lf 8855392024062220468288) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 7674674273965792755724) (lf 139104127639725) (lf 139104127639725)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 8855301932278463594524) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301325) (lf 8855392030659290234956) (lf 121510062301325) (lf 121510062301325)) (node (lf 909419) (lf 1153051256375050252) (lf 909419) (lf 909419))) (node (node (lf 13624270987) (lf 878307491057238046) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 7822320294045380313118) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 1130531059349127182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986896951) (lf 7674674287159932289060) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147925125) (lf 1080962874132160564) (lf 12147925125) (lf 12147925125)) (node (lf 2056347) (lf 9298239971626505338924) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 1107993270875504708) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 9076861041537218084932) (lf 3383707) (lf 3383707))) (node (node (lf 999886538786652302) (lf 1080981565829988419) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412634141899923931268) (lf 8265105214304626065460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 1153011673687425032) (lf 7449927751) (lf 7449927751)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 8265105201110486532124) (lf 130303739076749) (lf 130303739076749)) (node (lf 1504246260973486094) (lf 9298240000213807661152) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1657386792662171728) (lf 1153029266276384782) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 918828891447050372) (lf 1080971123556745246) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 9298122870339612098590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134471) (lf 1130511268676403222) (lf 14430134471) (lf 14430134471)) (node (lf 206716105818216) (lf 1153029267886997542) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 14429642899) (lf 918839882200670272) (lf 14429642899) (lf 14429642899)) (node (lf 16980123837) (lf 7822284274044454305838) (lf 16980123837) (lf 16980123837)) (node (lf 193520556802128) (lf 1062963871671484496) (lf 193520556802128) (lf 193520556802128)) (node (lf 3473693) (lf 1153051260267364422) (lf 3473693) (lf 3473693))) (node (node (lf 319523) (lf 7084261378811794538524) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 8855337975369133785142) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1153029265873731592) (lf 1908841) (lf 1908841)) (lf 3539277))) (node (node (node (lf 2617319431) (lf 864776894858919964) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 6715398556030482104350) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448841) (lf 1130504670667014152) (lf 5436448841) (lf 5436448841)) (node (lf 16175177937) (lf 7674674278363839266836) (lf 16175177937) (lf 16175177937))) (node (node (lf 95668115988614) (lf 1080958476085649452) (lf 95668115988614) (lf 95668115988614)) (node (lf 106115288719541) (lf 8264952087519248678956) (lf 106115288719541) (lf 106115288719541)) (node (lf 1745097) (lf 1130537657895387172) (lf 1745097) (lf 1745097)) (node (lf 141304224719037) (lf 1153030368606601272) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237141) (lf 954873085252239432) (lf 1237141) (lf 1237141)) (node (lf 516143) (lf 8265105211006091182126) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1099008061853302892) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 9076897076931306881104) (lf 3260711) (lf 3260711))) (node (node (lf 10847144907794593103878) (lf 8264916049926136627228) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595147913) (lf 7822320312737077985344) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 8781713103371979554824) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539287))) (node (node (node (lf 13355901063) (lf 1080953531236483100) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 8855247890182446678046) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069898653896) (lf 1130538755527983112) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8389566549) (lf 1153056754470141972) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 1135002771931029550) (lf 10134659219) (lf 10134659219)) (node (lf 417835) (lf 7896107278036934131756) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1130531062167699512) (lf 1728715) (lf 1728715)) (node (lf 141303419248833) (lf 7674737355146901635140) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1286173) (lf 1080976073842098252) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 7896071253637961613364) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 140754334695542) (lf 7852564517) (lf 7852564517)) (node (lf 3522869) (lf 1153056760509939822) (lf 3522869) (lf 3522869))) (node (node (lf 1351817) (lf 7896017197248293535772) (lf 1351817) (lf 1351817)) (node (lf 44535388921925) (lf 9298122889031309770816) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057627309) (lf 1153022669072302092) (lf 132507057627309) (lf 132507057627309)) (lf 3342691)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 11068532857727317475340) (lf 8265042150715703230492) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132676) (lf 9298122895628379537484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957436268774) (lf 1153056753933271052) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3020136461) (lf 918821190502998046) (lf 3020136461) (lf 3020136461)) (node (lf 9002839869819446395028) (lf 9298059819944828796958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295802005) (lf 1130537656418992142) (lf 14295802005) (lf 14295802005)) (node (lf 7986896951) (lf 1153030367264423972) (lf 7986896951) (lf 7986896951))) (node (node (lf 7822230220957683957892) (lf 864791188510081078) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575917) (lf 7822230230848925761582) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 936857579513495579) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 1153056757691367492) (lf 3293449) (lf 3293449))) (node (node (lf 253981) (lf 1080987066810892384) (lf 253981) (lf 253981)) (node (lf 5839069255) (lf 9298167918430513791028) (lf 5839069255) (lf 5839069255)) (node (lf 6912794663) (lf 1153012773199069192) (lf 6912794663) (lf 6912794663)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 734173611149213724) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 9298167905236374257692) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1130480481410842632) (lf 1712209) (lf 1712209)) (node (lf 141303419363565) (lf 8781587005880947834894) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1171471) (lf 783720904101576748) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 6641611587432091074604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650887) (lf 1130537656955863062) (lf 16577650887) (lf 16577650887)) (node (lf 206715971502136) (lf 8781587019075087368230) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 12282159239) (lf 954870336271843392) (lf 12282159239) (lf 12282159239)) (node (lf 12684992669) (lf 9298023799943902789678) (lf 12684992669) (lf 12684992669)) (node (lf 17248821469) (lf 1130534362313244752) (lf 17248821469) (lf 17248821469)) (node (lf 3490079) (lf 1153056757825585222) (lf 3490079) (lf 3490079))) (node (node (lf 1400995) (lf 7895918118056491204636) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 8855355989767643299894) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 9002902895471056437256) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490127))) (node (node (node (lf 4764852231) (lf 900827138327379996) (lf 4764852231) (lf 4764852231)) (node (lf 16174669997) (lf 7822203200455068467230) (lf 16174669997) (lf 16174669997)) (node (lf 62128917192777) (lf 1130512367248523272) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952529) (lf 9076680871163843870740) (lf 17248952529) (lf 17248952529))) (node (node (lf 5435940877) (lf 1135014320024813612) (lf 5435940877) (lf 5435940877)) (node (lf 12953526455) (lf 7379517379178834346028) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 1130511269750145062) (lf 761931) (lf 761931)) (node (lf 9445872513900345000124) (lf 9002947957855609290808) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416360585) (lf 1080973872671359048) (lf 12416360585) (lf 12416360585)) (node (lf 12953575583) (lf 9298167915131978907694) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1130538762238869612) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 1153051262549065832) (lf 3391789) (lf 3391789))) (node (node (lf 15503581351) (lf 6715398554930970476572) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 9298059838636526469184) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930637) (lf 9076870015751124008968) (lf 68727060930637) (lf 68727060930637)) (lf 3473755))) (node (node (node (lf 1188989884648439812) (lf 1134992876326379548) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8929043885775664726162) (lf 7896026205547059920926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7718232147) (lf 1130484879725854732) (lf 7718232147) (lf 7718232147)) (node (lf 68727329169461) (lf 7674674279463350894614) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 878307492533633076) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 7822338316140471222316) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1130537659237564472) (lf 1663131) (lf 1663131)) (node (lf 1157563658807279808) (lf 9076689904751377694788) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 85837127663780156267462668) (lf 963886879429279828) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 7822320306140008218676) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 8559928836122088685576) (lf 15638241477) (lf 15638241477)) (lf 3277113)) (node (node (lf 1908873) (lf 7084369465202851627036) (lf 1908873) (lf 1908873)) (node (lf 59928551661581) (lf 8855355999663247949896) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 8707754992490189996044) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p31190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8cc0c090d0a2171b4c884c601220f1574344510585021a3a7d3c0791f4d440e2c4849d20fd3ec61bf8fb0a2030154097800300fd43fe15a90f0a1fb00bc0158deaa1f7166c25683a0a1f31ff487bc07f21eb1f9438f42c78b5e01b41d442c5858a0c1416350f3807e42d2832c1b520c943c60db90e8a1df13041d450ed836e075c875d08900fd43a62ca806103b1439e1c083a2a1cb06dc07982ab03b204bc871c75721c3201c39842a380e60e9a14fc2a305fa0a7a86fc4bf07451a4e1ed857f0b911a363468b7d065a2b3a346c323063a0c7c56d46098d26153c34646058c121534302446d8a3a11b43788542a1bb144c051905f0bca088486dc82b0ec7203c3b150d98cf219f45f847678f261d9a86bc203048d43562c681d09f0f18442298f86904b080c3098247104a209c3b550d38b9e1882864c4650a124322868c08f0165433e335868aa19b1624345419b86020bec297819aa197028c70441e786c60d940f350c98bc23e4a863c6111f2543161b082bea17b114c85e50c39db23b743168edaa1831fe440f8753018e075a85fc7af104e1eea85ec0c70c2a38fa852c0a314511d7e852875ea177164c2ca8eb8838f06d401a8219038d42e604780d2a16f023c06750b5811e02da355c6c10df91a9e35385570d5542964138834821f043c85250b38b62079a858c61320b942be30990ad88ba41723c4c83d05f21e4c3c450ab856e42a641b877990361de2853c37f0b120e6c29284a31ef542962928f7aa147152c310418982de0622850c35d0c41427e04780b4a13b05d40b780b4a137023c0685099837e082c01350978b42187a84ac2ad03b1424e00c85669c1f03b470750918b56187a847c37900ca0e82846c25501ad422e13a83189aff03946bf50898c4a1c6225cc0fb09721212843c8210e35421631287f8906320c441987c2a1070f041da8c5ea103123c41487c790361f1a83fc37f07be010c1cc507d8ace1b0c3388500a0f728f40cf8ab8a0f30d241b5481990521aec388c711103141de28486c8a0eb0ddc1c550738e8e41c640f879ca0df06d40e3506d86521b2a834c5a10b91419e36190668c7f18fc2c186d320d21802835c3770ade0eec1c550698df6097406b50678cda1402832c2870ae200e40e450638d0e1b7a05ec3ed0a0e100a05cc0b9001a02f27dac3631f69418634c86e6a0bf0cb42f286ce833305c40cc505d8a26177c7c9505ba0361cf282cc4ed09ce066a370c5270dc1415e36086df0dc219ac2c18566a0ab01341ca47078e361c1600487070e091036049840d016d414e7c587e6a0a315fc1c9504f8ae2071a81cc38120711cb63a781030e171c2c396504d8c9a035a825c4bf0751412613e8318a08f09d4160504585163a9a3bfc8070efd40f61c0903ca0870dfc0dd804f004d410664e8c9b0a0140fe2c6804f072d1e663f287988e9320843a4503d89820f3c1d243d187a240ee2d29032a07313041e783a88ea312fc354470d8e1a1d4204cc175013140de1c083a4a0670e041d34fa7870240ca3decfa70f7940d62e7861ea06716cc1d35031837a079a7bfc51f1efd40be19f8186a05b042c08c8026a057157434541878a4a061a1d5c381075540a61c085b3075540660b79018a04f06f42d981e6a02f05bc80b47b990661ee2395c8070e55200e40988028eef19ac34447158e2a1dda812c6c10dc1408e41087968f9b20cc3e647138e261ef2810c8270ebd407e7c787e8a03b1f3441988228fab1fc43ea501b8e221f42806c16f201940662949017866a062280ac7990fca1d3a809c527084d3e062948f80a01b14ac80650118f2e20843fd500f82e205d4068500d86860622805c67906521b32804c5cf0c01401e7fa8636a00b16a47ff86a4a007168c2e44f738d363dca800c54b0d493ffe2ab855d0c3d3ff62a5854d0c3d3fee2d486a48e1f20942f0870f101618ea7fcc6111fd23fde31c8ff5906220cc40447178e2e20c43764ff39f9617844158ff18c6e2036389880c9f970cac7e54fef8dd63fb67c588229fd720d47c78fd89fd318443734fd9864e3f627f2c6111fc93f9e308834d063e0b4c7f2cfaf0dd93f8e05781889fc306fc0e083189fbf0fc42804fdd8d820d042fe86e29fb701bc0684fd98a2e19e43664735904e1cd27ebcfc106d53f56066819a8ee7209c3b94fd387060e142804fd188f6124a7e7c47b09653e467c8863a9f9b17841104fcb8a2e3f262f086ce9f8f0c8c1908a229f8b082419c83189f870b4c33c836b0d963f067c7878e9f0f0cb42f086371012202c38b870f0f7220947c34fbf937229b47dec33b1f77044c7bd4fb984e60ada7dbc5170d993ed60b8813b03313ece2be85c89f6316241cc46278e8e189640f875281af18942aa862681ab035400a80d69f5f20f47d6c36b0f231c543c8476f8e2a1dba7d5c6130d361ba27d4c6110d361b9a7d3c80f10713e961b2826e9f471bb47d0c2471f3f20e43b6c80f0ed93e7630886ec9f3718543764f99848e20243b4c8330ed13e5e07b80269f2b05c40cd4f938c6e1b3c7c8c80b1f1f209c412473990661ce27c6c83b0e7f1fc439f4f8b906620c27c4c83110721c5c38988230f7a3e1e3678f8589be10e27c1c83110661e327c0c16f01623dfe19f81889efb15742a683430a563dec0c386e302261a3a0c3c16f022a061a7bdc16f030d) (ReplayFast.packedGroup 6 0x15163ce881f0e321512128ce9d0326094415d86a68f4308ec85c42519d3a064c8a08e951cf209440c98d9300b2151603f802d02c63952128c3cb0e3e1f943ac911521e1064e74b8d9300b20f2c2c983790b6e080485d84a707421e7440f871904a239e403a819284a30f2c2c983791b2601641d087a1100e1cc43ce881f0e321e8c3f287fd0f3e20843cb81bd00fe44040148031005a43f415282af1d3239548868ea9093e42cc131825b04a21ad475285451d4e3aac316858922163a8a0c9c0590325451615e9144a28f01d40de82bd216542ee1e585b7040242ec74b510d9b260f2c00a8ccd221a000a8a2c3cb0d6a1aa43358ea6a23b0f2c35a911ca247160c8914193832601fa8a1c077074944fe35a8ea6a26713943e8c7d110361f72897c6af1d5144a67549115854a1a9a872c6b31d5115161e585bf0d6a15a42b58ea70a8a3aaa85dc6b50d663a9c754866b211316c43515045805a01fa750d08700fd1e0603b91328c7b0e0403b84c50751166e03090e4874f0e041d343cb8b363a842d283cb075a0e0431e83a780da0e9a31ecd930b3642242cd83cb075a40ec750459b8b36364c0ff8ea08b37166c74e83cb075a3a841d98e99044e3a9c3c085a31d521ac431e8e968f033a741e583b31d323a842bf83ad0f021722400c82110011e068948ea08b37166c31ec1fd1d41166e750912f1d3a0f2c75083b31d321ca42cd863c8e5315fc3c0459b9d3a42ec74a8ea107960ecc74c857f1d2e445403283ad1caa44fc2ad85a31d5242543aa88210e52166c1bf8049011e0e640138487093a03c48228104a27f3a7475083cb07663a642bf83ad0b92098c85c859aa17707c47504781893e42ea323c8330f020be21e5c3cb0c8e01b46c9908980e618f2323c3cb1d42191c0b28ea10796364c8448e9d227e3a546c9864700a2445403f8e7906f21c843c587a521f63aa42cf83a1094e0b84353513fa27e364a8a0c2b90d4d191e0ff8e9d0c8e364a844c06f0c79191e74b8051211201d40378e951c4644542cf837921da01fc11d823f0e421c7c752878b0fca191c2d087a50eb20e8484a9119094e3aa415286230aba1aa2844d1151d2e014473c9089227e3a52844c07f211244da89fc0710c7944de155911887973a841e5912f83fe364a890c66b0d4943ae0ad8e788e5f0dfc1cc45478a4a06122a2d1231d45106e40f872e87973a840fe8e97083644bc890913703e201fc74a871f0fca1d6489e90951cf23aa489085a50702151c2a284c507520f2c74c85751d4e19ac35482a5057a3a5402b90eaa27b151c2a2913585560762846c37f0092423214ac29509421a3a897ce9d222a106c2a2913500b244ba84ac1b7212944ee0ae8e78a2730994069441b883644de02b913583e23a522cdc0e71bd5106e2cd8e9d2242106c75481f11d2a44d48998e78a26b16740db82b521d743ac0ec51338b4a0e0489951218b4a0e040189120a2670f4c87751318ab2156c013459b80b2106c75481f11d2a43a473c819308363aa402c81f11d2a166c897c0e101ce388c6f5808f00fe06dc38f87e50eb2075c889c23b01a543a61bc82b521f644643f9d1130f4518f60708e22883744bc20d81f11d2a015c31e911500ae01fa31ec71b0e421c7c410878b0fca1fcc3d287590c79423620e839688374234897440f8836103c280508d83e23a5402b8ea3222a01fc38f908d0fca0a94874512f9d3a412e1c085a307a6412a896c66f063144ae41087f30a9144a632d8eaaa24f06dc02b90958b3a4252892c37700620e32874c759223118f62cf81b703ae08ec1bc863ca1770dfc874463d8b4642ec2ae86630a92186c752863d0c45441e88385fea24719ac3698688a2433a641e583a6a10f421c3cb511f836e167415a81d8a23b3a9c88dc66b0d4543a602690e8a23306dc2cf81d8a1830de486083a0a22f130c3535115805200c40168e551d32127c1bf857f21d30f741cc508d8b46167c0db83790e361c8438f908d10421e2c3f286470fe61e943ac8ea52176172c3318548a1770de40db859f03b20e8415284a70d5142362cf81b706f21c6c390871f10421e2c3f287f30f4a1d641d081d7094e08ec354855d0cc6188c2a485cb1d49000e001908d217603841dc8e2300e63a72846c003211a42ee6c991031d4e1ad488a508d9d4601440708e2300e201cc0378e9521763a74874881f0ff216fc315862d211a3a92874c379036e39e43a9879d21d243fc1d082a51d52430625386a6844f002c00d8589093a0e62001cea300a23a640018d9300620efc0708e2300e201cc0378e9521763a7473c90f90bb5057e11982270631000e8608e9900763954028806b00da42ec0348e791d2a000c0338e23031e438c0af8e96a1c706dc155812921c60762860ce9900da3a740338e2300d63a540348e7921763a8c02890c0a22b059474b51138fca1d62888c4f1083d43060db90c10bb706dc1d883770b7e18ac3168ea522221d543ad88210f161fcc3cb87a507160e8487d85db094e3aa42a485a90cc61a8a888c1b703b243fc0eb82a51d5208ec2d48ffb221f1574310510d846a02dc1fa841d1d3200c41c54ccd801600542b58ea30ade08d474c841d016d332e2d486ad0aba18a20c9c02d1caa03dc0188e9906fe43f40148ccd19960384711808f004e07040df81810632064c12990b68303)) (q (ReplayFast.packedGroup 6 0x27483a50eb8b2a437e0f78ec4821f043c7a690df03de07ec0fb8ec51d5a16548778f17077643aa877cee721cb440c35a8f6ca1c7044c19d82338a523dea087c08f00ce43947b48591007e0f940f78ec503f607dc8718ee71d5a43bc78b837f00d610542a990f3213e0e540138233021d43be03390eb21db0ec479a815b02c240dc7478e6f094e166a875c03d0ae216fc3fd90230e9241d483783f5042643ca871d0e31ee218ac874c54108e9439612a80d2a1c7437c1f28f4ca1bf019c3188f6921bb095485c50d5875a0f241e78f171e9a18c475144298b2a075a211c42309d210a2753c59f00ca189488981d6828b009c0a280ce87fb3a9c1fe412981e604a2115c22b2177174c83150b38ec61c92846c27505314216251839aa0d315542ff50638122084282ac529207141460308544a09f146c20f43fd806e0ff281fc66b074515d62ba879ca07b127c3975039866a3dea813c35f03293f8e32185c89fbb168c88d4fd584f603f27e6c1850a520e527dbc52f032d3dfe2518fb09efb01b481b4eab80da206a754c3f101313a9e8088ea38ade16fa3f9c7f31c450ff61fe906a9d3b16141cb4e999ffa41a274bc53b0a013a562978f949067147c0c248278b660ea240dc5a5075103ee7e980fa90271654871481180ae43b238fc5a90e3d203e19690dc8c7f173c31f47f78d8a3df23fac32d1f9901ae1bf806a8fe3018489e47ef80ca43a23f2c065226d1f8e0da904e8fc31b0483140bd888602f23efc5291fc507160da81c4839306d40e4417f82d205fa0c8c16b0321076e0db81da87430de41d041d7836e075a0eac1b703a91e4e1b28fd481eb1e4c07a477d8f261df23a0c7930e811e163f887848f7f1fc43f747b58fe21efa3c5c7f10f691c863c5872080131f9400447a38fca1e8a3d9c80f0f651eae40787aa8e47203c3914669903619a23bac81b0ee91e0e41387828e13209c38447af904e1eba3c3c8330f0d1d1640987448cd3204433445498fee15223eec7f50a9113963f184e48fb71f7427247d98fbe13923c3c7d909c91e163f084e48f071f6c27242f98f0e0be2392c78505f11c263c182f881eb1c9407a40098e12002273cc6d30b06442272ac55d0c01151e0b785469c47019488c42a387020a8a0f3c1bd03cd15ce0dd90d4838f15cc0e344b9870a12e2370c6c10dc1364e1bf9054904301dc81e481f86fe4142403c07720711ffe0b78f7e81fb05cc07e4211837e08421f9c38307e5060e0b78182830b05bc0c2418b82de062a0e8c1bb03a10e561bf839487370dfc1cd45d78d8a175a36fc6c10dbd1b7636086dc8db71b0436d43a987020ea213fc1c104fd12161c28484832f05c40cb419d82e206720cac17103291b8e36086e28c7b0cbc7db439786fe0e5a1c9c37f072513de2d7863c879701e481343a586fe40fa0c9c5271fb901ae20a839680d30c3418382c0800701a474e819300ca3a54035800302b213dc74b43998266009a034c00300d601a41c083d509820e92035c7ff00060e640358e7900c60f2c74e47ff80060e640358193079716cc1ea903287330e641e5473189ca0be439887e08fa30e0425383a4879739e474a8e97079601840c98003058e43923cbc5ab20650b1e1ea8381097e0b1a27bc4f707951d6e2c2908c8e631fc43c341938326058400145db8f161d6a27bc6b31d5216c4261914489170fc4212448982f2040a1d1c5a90d450e660b28002871b42142df41938006059474b83cb1d3a000c0c983b11d32440c89f41938006064c875438b854a445a128c03b06f21d543ad88210f161e5c3d2838b071a0e84245848907da13943e884b28327395474b8e9d0006064c0f78e9483270f2c2c98379000643a42a286b51d521d543ad8ea710421e2c88187970ffe3a642b7803b0bb60e34751848722463aaa097c4f7098d000e6c983cb03260eb41df83b91d323a741bf800300a2015c02a8e951cf216cc87740039b260f2c0c983bf1d320dfc1dc8e9d075a000c24f804d0732152c2c48ea7074612fc89740039b260f2c0c983bf1d320ee474e83ad000613041bf91428007364c72a881f0796064c1dc8e9d075a39e40798003094e12fc7548251025e1cc4403875721e23e9c74a40038796364c0c983b91d3a0efc74c83ad216601cc1138e231d4e15b400150b38796364c0c983b91d3a0eb41df8e9906fe0e926f5c5af21bd000e00180db0b0a42346f5481f9d2e364c0c983ad07960efc74c83b9103e3a72752c7e90f8b209c3e2481f86fe0f2c35a86b31d4e3aa411384bf0b5e0ea207dd0670a0203ec2424753849e42e238fd10f0d45094615a8ea483270f2c6c98251094e064c25f8ea9098239e43598e9703da3a5487f82b50ea61d5c40f88070e321cc488042519b26094438f80571d4b07b474a4ccd836e08fc0eb471f8e3e39e40ae82508f3b0ddc1c6471f999a3aa46c982510e3e0f2c3578ea700fe1e7401685570a960a5472a4ccd8e3e064c2d7879c8e3f0f2c38f87e50eb2333474a90ff225243c2666c1ed04a3094474b479d83260e046c983cb00fe00c401690fd1d3239541e4849f20aa0ea420e8ccd000507660db81d884a309440c94545836e165489a425187961acc75485af2239064e6c98e9d00b2064c1e5859306f2094425385450741094674e8193227609447548e9d0326364c02c837921f6) (ReplayFast.packedGroup 6 0x16842b485c8813b014c3d28e6f1e9a3cd41d285a1013a12ec6ed4ead9d5a014c73783a50b0243ea7b6c06f1f2d39be1d283dd1cdd3d761d2809d1bb600bc0fc8eac9e2f167c0eb4e6f874a171c2e283ad00a616843d2809d1bb63c5c018825503fa07e47738ead0af2188c2ae85d70e36408c3a4879d222e072424391051ed9175e2eb8429a21e0e96029809d1bb610a4028805500ae01647478ec51e6a16b41d2427f81f209fa214c4291ee23cd2214c09d1bb63dfc0148031005a00ac78b8e6f1c2a058c2148ead0b1a3d7477386b51eda0a5c11781d09eff10a47568f7f03d23b127bfcf5d013a376c1dc84291d5a175c38c8f7f0c4a1f940fa8ee69eff3a3c3d2806f013a376c02990dd2229175e04e807f1bb510a67ae87a5017e014c305809d1bb6356c0178f711e6a01641dc85d700e23b1403f8571005e1c6c38c87490c4a1f8c0e48429064a080c7bf45d78bae1e9486e80529ee31e94029807322163dc27bfc59500ae10a40ec8273069e3da27b8d0dd1c293da6384876b048d3d3603987968aeb12342ba4251854a09440ec4e458aba1a3a6afc6470eba0882094c12900a5071614381c48f4b02748848dda8257163409544bb876e0ecc7a68f170c8a1a4a251c3ad0b91106e337827e882f01241ca43ab879240f21d2c4c1075508a6018807e830315742a6868e8257013c397405380a6175a082c4bb096e1402029cfe31eba02746ed8053075a0f041dc83bf1e9a3cd478b8049082a43e41d283950ad2152c2c48ead090e127c4038f6d005e39bc747828d01e603c608281c880a702746ed80f100a6391402b8ec500a21d4a078cfe31eba03c475685710452060479a8f690b2202746ed807f0e361c6487a90230e9218943fe87e3039216fc109862b0c623d347b8812b1d8a07b47738287222e39bc7b680451efe43542a08f1708ee0fd483a412b9ed23f8c7ae85910852076411d82cf04de0dcc77340f1845202746ed80f11c8a014c03f80f1082e3912078c047037608a40c08f3507023f8c7ae809d1bb6023c039802701e2426c0c687a500fe1c64312841b0946129c0a3812b1d1d1e9604e8ddb00aa015c7478ec5028e40a2251c07301a60eac11d85b30f49105e04e8ddb00a63f8c7ae8f690e3218940f48ec5047e10a2114c1811e6a02746ed80311e2e00bc756858d21f23d340008fe31eba3da42178e45011e01cc069823b04521fe43128429082d08a604e8ddb005a39bc0188f17005e3ab40c08f350b1a43e47a68f69085e39140478073208603e4069909b06ca3f8c7ae8631005216446af8d5d0b7e15b47b684a3052e18240e8834104520c6287cc3c700d5060604e8ddb00b23da47f18f5d0b2206040148049008e011478b8ead1cde15bc87e90f90b7d43f604e8ddb00b243dc7f18f5d1ee218ac2b787590e9e43bc3f18ee704260dcc13781ed04761e962148ec483033da487e809d1bb644347a6913d1ed202746ed80591fc63d742c887a508620e848868f4d0136356c0c0807f0e36408c3a491351e2e105484f90b504260cfc3f18f7b1d5a14942c6839a83033da47f18f5d0b2202746ed80590f4a0e84218910d1e9a026c6ad81811efe3c5c75091349eff0f647bf51358ade44d220bc24f1d8906067b4809d1bb601647f18f5d0b221e9421883a1221a3f8c7ae8f6d0ada3d3404d8d5b03021fec81191351e2e10541ec849f1b2506067f18f5d1eda15b47b485910b7e18ac35a8f711dce06042a0837308e61c0c20b86e28f4b44347a6809d1bb601643d2872100fe02746ed913d805e00c47568f17227716341ec806a87b715fc1ed806aa26f01347bf406b809201aa89ac79d20ea143423d912f880a44a63d987d8a22f0a2488b512380ee40ea88ec57920e94466312861d03ad445e2bb81c8a22b039c70a4fe39fc6175e8858e1487df0fbc2eb511384ea0b0a887c09d1bb6015c087c1f11d89041608781049fc73da40f88ec50b3202746ed805703f23ab40fe8ee71fc6075c876823b047e3a3c8878e449fc702746ed802f0eb243d403f83ad1fc6444c79a4fe3813a376c7f183b300923c5a889c09d1bb616941519108a21f01bc85c510d88563da2885c09d01ce376a7f1c09d1bb60eb41db83b31fc544260708e44a1fb10cc7225011a0ea40442df50fb8a8a3dc2877c03b050e0722876c06105560762875c7c70fb5439609b80fca1bf1d243fd85be8e1b1e6c38681c89fc73d3478b857f00d515162d08fe283f71e24374409d813a437a094c64b1ee1027604e8e4502520f541f290eb1e6904a609481d3013a39140b28ee702b63a3c162818f055629f40ca8365018e2caa094c1f71d5a07ec78b857902ca3b9c0b08e6f00760a1c0e4874708360274722805d02b63a3c0c782ab025107ee1d681fb1e9a027472285451d5a0e9420a90ec8a8b058473783ad03f63d340b28ee722063db402180390aee43947ae857f0a8a01ac70a50ed81ba38520fdc1ff03f63d7477383bb21ca3c5a875c42d1e991cb63a481c8813b019c0ff81ef03f63d747628ee721d61cb478b90ef21da1cb404e8f16a1df1cb478b83ad01391cb60fd8ee703fe43947ae454582ca056c7738e8f050e05e4079872d0391043e395874c813b02740ff8f5c813b0ddc087856f1c2a00dc0b0816502b639bc7738e8f01e607bc76281b700c215143aa90230e0a))) (q (q (ReplayFast.packedGroup 6 0x4a48d48adf06ba2b0c06186130f82133c57b47c186b21a843e04afd8dea2bf48bc910ca3530b9c1ba51a786620b8c1ba489d913a20a28d2d1a1168d468e1ac86eca3430d547cd519f8f5e1f1420284e309253e263088f891f39466608981828edf091c3b784389f7f160c722ce450c053e3637a9024953f144c3674a9d8d3609cc3c486ea8ce319c42424a97903218f253ec6bb1dce1baa3e0c1270dde3e340c847758f822a743ba826d150d296e19a80ff0305292619a83748f831dd454382611132292452d820314fa2a7c2f087c10c261bb425dd0071072039425d4a7d9132292453e8325065626e42958fbe94fb1dd45438a7d0dea2a6c3798a9d066e098452d87c10c2606b423286ed137220ec0c387bf152e464e2828536952b162c2c386e294fb2a543ba8a87066e1b8429386df0ce617648cc88991492296c30e82030f821dd4543919f06ea0d6c53e869b0dd220d441c90210eda464c06e8246a33f1dd454382cb05ba29f434d8f350dd146661308a86952b1dd454a9199106a205c8cf8a9b150e1bd419b851d0dbe19cc0948a7d0d360d4c8d0837506ba3a3c52d51a1825229f434d82cb0d75467e8cc87e90a0e459a8cdc0ff0925466644c8a4923321dd454387af23361bd43798a9b153a141c2f184591f2d46761018220a3371dd4543833723361764812851d0a562a6c0d689b8a33722645248775150e0cdc810919905ce464a8ccc09b014a40344dc519386ea0d748c982208eeb22640d581b113722a6c28f8fbf05a61dd28cbc5e50a261b428c7c3432049461622985e1230541b6289905e8eeb1dd45244a998be2103487d4775a30a147c18f87750bb22a6454f8343231e409254cc31f069a0dac3c6878f1f163e3c7f18a9709922a623bad06d013640343ba51858cf219f454f8a9722bb0d0c0c3506d8a3e1d8407f8f7b06861dd654f915d20d91d8618f91850f1e0dac17982f104420a443ba8760a30b40843b99184a327080c52d51918bc6460a8c7c6f12321461611082f70521460e1a6916aa2bf0dac3c68f8b22b1457618f8829105620bc3ba87630f220dac17982f10442026c1548833067603fc5368679052122668c2915f113206ac0d889b915360cfc7c0902f0a3e2a5454b8f7b1f7e143407f915d153e19fc18e82cb231e460a8aec31d059645748c8c34d1fca2a7244ec7c7092522668af9191153e0d048c29193153a227444c81ab036226e454d902f0a3e458c54b8fbf1ef60c74169867d01fe0d341b5878d0f1e3e2c3b4877305220bdc138827314fa04fc8ca8a5b0c26090c37481d30d2a0b128cac1e521891f7600487dca327457c8c99191153d464e8c2915f068245740d88a9aa323457c8c28323035606c44dc8a9b067e3e04817851f152a2a5c7df8f7b0a2619dc169900b01fe463e41791570f220bc41b54a998dd61a6454c518d8d32462e1a686eaa31318747265187818e39328c2d15f04ce2a1a8c1c3290cfe1b328b3c45b0a6d457e13381a522c2459c8af518188f645fe34c849310621baa8b3c33f0a3e3dec07f8f8117aa40bc5eb850d099e45fc5ec87c308f6459c249517f899e2f647c5917d86b245627f7cfef1efd45ee1a0915ca2f3208c7c5917786b23e728bac713087145ce27884248f97161439747858f0a20b238ac7150f9545c60f082be9faf0c8c7eb86cca2df147c7dd516d9f5e376a8b5c611200d45a628e86dea1531a8415b90a90dd5459e8178f7b17ae044c33e8b70a2c7147c8b15165824e1a747e751638ffe3dec02280a7020e009a8b0c1a717b5455e19491568e7b0d44093869d03220adc3bc873ca2bb14748ae515f833e283235cc69b0dd63b9c35c4481890203f28aec6f1227d456e7eb910ca2b31a64375515785221dd441486cca2ab403429582352049454e089829ca2171174885515183960a6a8a7c67d0d75453634d86baa297067c511514987da10e28a2c11b0539450e30990068853153c21451418cee19e45bf513f8bea409289ec82d0f7e14da89ac69b222b3cd46ed510f9bb619dc41a8f8f20ed4436287900aa217177c803d0070dd944262978fb483f71a8413981fa8f830d5c1ac8a5a8e8316bc87344ab8192187421c87bb0f821c4c3c187411072064425586eea20b1ef421a50fd87da40a287dd0670d1d43e630e86eca1bb1a647f750d58aaa172281ecf8f201540a637687bd08713f8e28786770d993e5e1f684049eff19dc31e4f718c3a27b27aec5e514813d367f686cc9e6b1aec773c711106d3b167f68dda9d5b1e1441d4eab8f8e123a747c61d0ddd39ee28f90389cdf1a843754e159f16376e1a9869b0dd5366689484009b1b04040bf4d8b86a61a6c7f7900a8edf1dbc3e04d5b8faa20ea3d2c82b0f6610122ebc04d1d3910a62ae85fe87af128430443a58a3e405a154c51f0311085603b903682530d6c16f8374821f043c094806500c6362a094c10f1b3201846c6410f80aa015c02c8e7a813b0f5c755405380a61e941d28e6f1e9a3cd404e859f021d02760948e8f00a61e947378f4d1e6a0e940f881fd013a3b1477387190c4a1f92094c1291d5a3d7402987a51cde3d3479a8429074a02fc3058d5b00de027438d87190e92189483781c9064a07c40fe90dd1d8a3b9c70a8e2303ae0a0c10a82a91ed112ee3b68246813b02747ae85d6825304a47378053074a) (ReplayFast.packedGroup 6 0xf6406dc3cd1a6e036c00587971a2247b41e88c9900e6019c0378d2718d232f41dc8d4907b615fc394822719121cbc6568d5703f200ac24380f319a215dc14680f087a31e5c68883cd1a6e0f4406e8c888f2f05c417c80db0016006c1e68d3706120c3c3cb8c69077e0ecc6a48d270b4a485403b865d03fa3ecc67c82bf1aae1ac42e48d5d0a9e1d423cbc0db00da349c1d881ff1a91036e06d8c89201e037464c44ff8b1247e206dc0db1a920f3469b817107a2344427f803f18d20efc17c44ff81b635241e68d3709fe349c3cb8d530b220e041e88d110ade05cc0b78175226202cc90a80270546084c67381bb1932334402e823f007a47f227fc0db1a9205c427f82f887a301241e844ff879a34dc1dc83b118d2344401f83d1882a427206dc3cd1a6e05c41e881ff1a4e31a427f81ff18d2322480780db193113fe1ed8d1107660be21e6d2111932483427f92031912012490983cd00da4822909d2112426326290ac17302ea06f403c802689ff10fc27684ff083e484464c92031912427401f921381c631a2908d211242547f68fe906ea42705c4909825501a9484e693842b1aa548469018c89087e48440ba817100e6096c067521189fe05bc2768175017202cc024841ea41f05bc0ba822f0165480e90180e918d148161279204a407037c9018c98a41b10b4693520b89b2133c8735209a26240ca903c56b0b7d48160ba817100e20362901c067201d480628b832f0d9d47d662e83b523f647d463051ffa3f6319286fc57121bd47e61ec91f8a1ab16942e4502ba0561802349c57b21aa180a328c6510af6104c30185550d2547f631381d6a3cf012c8f351fb98ba0ec462c4d09a3f60efc1e08d08a3f731841dd8c58a3f312741c951f780b20e828f9c58523e50ae615c86a4a3eb16141ec91f388260e5a898c17302ea44c2722c3f5090e0a0472251f18af619441f185c8a3df05cc184830f02e205440ae82c0a3db05c417c51eb85ca0a628f4c3ff077e41d2663ccc7009e010c6264cc798b2010466347e18a460cf43f051cd836247320a5d00d008a46920a3c1470296009a8f3c29722fd47961bf8383083d1a162f885eb0acd1a0634086850acd475610180c723a9478e1b18531029a06628f0c5570a961a3a8efd00d0a560d0c7bd80450736429c2f886e2a3bb0d8c09d8194a3b714c409e8196a3b310dc38987d2a3af14c409e8198a3ab0d5c8e9c61d1f4547461a18f7b201a061c0228107127624fc5f080a9004d473e2f984268447162489b872f015e062a10fc22305da087a8e6c1ad034e26da8e5c35f0e0147260d68854a38f3c0c6e283b31e4147161de83bb1ba9470e7868db707823c528b0c1e10589226633c8f6e8f4b0d0c36f47758a261e948cb42f985f21dd444c81a522c1463e295918ea34b14ac8d251b5863e46728ccc52b06861b7c32a86e2a2ff162c0e8505f8a5646d22a3c1150a8d3e8619d91989f1b141c89e905e976f17cc20f489985f21dd444c8bb71f1a3e828bcc47b0f0d45d62f08f889f432b9c8db8b71064a45d45ef8359099e2f6434c86eb106a3e3c7d05175a36e147c1a1900d234a061c07f811122f2133c5ec8bd708f61a645b8867d06b203148e186f122fe1bac5ee84df1072114c3089174a387409436f85830d1e19ac8e185f317ba3ffc3088f76a3872f5485a84471c8545e629c900d0a3e4694088834322f210348e186f108e1470e360851f02de14048d281070686061c36f84cf20ce12128e0c0270ac20fca8dfc31d05a63eb28a7c6eb1dce453a8dec4452305453e169914ea3771a647e751b98f9e3e3c7bf51b78a3e3ef28dac113234946ce33e850d230146be34c847b07da143475686eaa34b0d0c7bd516f868645bc80651798a8245be20c86e0a15718741234fa189aa3f8c5eb4f8d834a1dd27c1c36b1f061baa608cddb0d3642aa5ffc2730e7b031439e4bb7833e06945064af78406030c30e8af695f714747c64ad18c3a3e8437742f991321dd456882f892bf194c394841e8e4b026c0c142f985f209b457d42f985f209b4392480f8406203a392c725034e3032392c26d17060cc40cf916f14410be68bc82f90dee0d6437a8c1112be258c19282e702d60dbc1b88261168a067c1018a21153a203c0b781870a3e0e945db8bff180a3dec3ef80a9221a041c0138823027e07843238271057d0be68bc832502d609b41308b45033e030c1aa820314420cd40c3851f074a04a46028f7b01362edc07f82731abe191c17c87250bb21dc439f876d235606441208c11055619fc1485179834e09b46064ad18eea226456881a715f209845a18adf86aa080c061861315bd452e138831896571efc57ec44f0a6d2b463ba889915a22bf459588990eea2b4419685e10eea3e261ac80c508a63e22595cb651656452a5b2c3370dea04a2595c33502521bd41308359168e4694101861301863e8257ec77506b222645688afd033e280419a81870a3e0e947bd8bb10136044c5b2832522f22ee437a91ab0bb246bc1ae8b2b0406184c8d8c0c3233a091c3b4875ca35f1bd48d6c16306e945e619285e10a1e1b3c4158763233a09845954afd8c221dd457e80c522f146ae19b9024a2f3133c3e0826116812bf63ba889915a2080c0618af786b22b7e123876d1072468a568c19f139e0cd40c3851f1ef62bd40898ad115fa)) (q (ReplayFast.packedGroup 6 0x16fc1e38c6d0866185462081d700e2314202dc03318ba00a42a583d318ca01040b98301061e05d4898805b00be47ec1d89043009201342098cc7187a31148fc80db18e1017e014805b0066317402f858f011a1d543cf83a1078e403c63443c78b5a16a46288c750d3a388a046c0290aaa152c1e98c650082408c3a484f50946180a02dcc610066016c62e405f80ca017c6568c5080b705d40b8842b085a31b4620825501b100ce01480330b5631b418485af18ea16cc6288313061e01cc03b8c4104b23124164823f056a18445984033805216bc2d9863f005216ac18485af18ea16cc1878c49059200cc8078c408067314415a8c6d06260c240b880bf047e096480a402987a6319469b8c6d00520eb40198c591a1247fc1bb82a31882201c6248489189a06d401e85a10ca2016c1d484bf078e31d202dc05b07a631942c8804102de05d4005807902c63144622823f01e6075c3aa87490e0a128c0468c3d083202ea328c48900520f4c01991ff0ca201e4100465198aa00cc01483d323fe31941d683a9097e1acc63a45a187a6319463885a10d6a31522d0cc71006631642448c4d007a00a41d683d318ca34248ff82a31882201c624805b0ade34dc636859103da314411f81d70eaa1d240e4828d02c63112244c1f500520f4c01991ff18ca34244038c49075a0a8c6208d3718da0c4c184830f02e231540f48c5104b20afc11f9092878f0f4c6328489008100ce01483ad07a631940b98175006615c42b68c4d18e2089c821403380520eb41e98c65006631c41e38c61076a3174113903289131acc63c8cf918a90f1e020803318e2161420991f8806700a41d680410eb630f41c383d318ca0c0418786730066331c026804f188a036e150828d0b7a05bc0bc89fa806719cc01483ad00821d6c61e837f07a6319469b8c6d0b220c0418791f50f960f1c6308631093e311401980db046215cc1fec1f50539036e622921518a219cc0b98301061e05d462682a1051a24540e480270e8e014403986250e1900a61e98c651a6e31b42c8804102e605bc0ba848918c218c4395865118e215b42df87fb0e9200a462c837f0b0a0ff4626874d1cf2009c06d887711aa1684301474d8c6216442df87f90c4a002c028842b18ba48540398c510e1b333462043fd87a6319431885910b7e1fe4312817302ea410c0fa81e918aa314421590ed18ba01dc624402987a6319431885910ada16fc3fd9023008235741fe8c4d187a00a46ab465187a63194636859118c218c4395865118b20ff47518c3d0ff6408c3a4874d0e1a31323a6c16f02ea479c0238c45017600ec1fa906a8e1b0f4c632856f0082160c01e906b0f3a39140e4465187a631946368c610c621944386472b87a6319402082310946437c626470d893a05cc180816f061e05d489b8227144230146229043020247ac5c1465198c231b41e4842b18b9168620e809f187912260208cd10e1a08d411884a3187a31343a6874f0e561e6463c848918e21944369855d1aa61a2424e8c5889130f4c63280350d6a31540ae81631892311414680f3091100a6014804b0b4139e6014804d03920a3462244f5882613d2386d09d188a39e462a8c7907a6319402081710a820dcc38186d305f231c41ec856d18b200ec38681f5189939e61e98c65008205c435a8c7118f239e4869c4d705f142761e98c650082058c62a86b518e2128473c8c7899a30f4c63280410ad216142c3858318b23134638803d0e1a311435a8cd09abb00f43868c450e92445c668c16318a9194602085830da618042ff821304620fd42098c4d1a46316231fc4c123dd16862ba8c4489f71abc31f8c70871b0e340eb44f598b20fd420c8d0d006e30f2251c3d318ca01041098235046230f462680350fc50f4e02084f50b42194c869825b07a6317427a80410ca616848698255188210b463081f118a2019411d8f170eaa07e462685cf0af6194462c84a31ab913d663684f507a6317466880410b4647c227ad09d18da07c462883d318ba010432984f506120c3c27d817502e231d4068806f18920b2426382b5095a18445e5509d98da0f4c62e84331881424e1559015831e295a1e9c0410ca615ec1e990d49abb00f48118749223a35241fa821301e1348e2bc8d2287970b0c1e54d5782de05d411b80b29a4700f4691470d8aea0a343864cbd997a18026a9c03d0af244743ce83f5090e441a6a4c03d0af241ba69bd0350081349e00d90929a4741d480a906e9a23344487b874e9a2315e48774d0d8ade41d21e3c3c723e533e63698ce786e61bea668c42b18c132f63698c78995b48146204c99846a106405c4c7d81c2039c63e4c899882037461e4c69988210cc63647979a460ecc68641a3834606840d48874834721640d1894a89db05bc0b883e5912e210c0d788b087a3067c0d28858879f05bc0b891cc879b21c40cf88ac81e3194c2bd860281b705cc0ba855f0ac2009a020c0db079a34dc1f283cf1a4e01640788d110082334401e80db075a01fc0208cd101b60f3469b83e31a920f3c693859301e234442bc803d075a0c04276871b21ea408c3a487fd0f3a41d40e485bf090e0fd4140867d0c56355c23986090a8240921e7c0db079a0f3c69b404187a20104634804701ce32221e8c3cd1a6e036c1e883e587ca31a21e8c0e7241e3222078c3cd1a6e) (q (ReplayFast.packedGroup 6 0x31761bf8383213a3172802cbf917560b3c34d86111dea40147775293859a2f3a33dc0c5151d19d633a867b0a914a46080928f8cfa0a42859c47b09210a161688b6a84370a1c14290b304351cde1928736a51b19ac8f086a4a467080c919528b8bb2178c3708a28a51320d42bb528786ae0d4c59752858dd61a64618528395c60b34577528184f61d6a1a7c34f0c2607ea39bc7330e6e191c3b190a985ee0a0c10d502b86a642a26f5c5832055092e6f5882a80d3092c03442498c263bba122c24905e6091293fc57d0d1549f603380d2a4f7145c8ab5279803e004405a5277a4561c028fac69b23e949d634c8f8b0dcd49ce5d5925317f149c632d8700a4df0d347ce43fd87fa0a82936c571039149ae18f8220a4d30b947095267809a0a62932c453088e3082931c015001602da930c6a71de942760108013016507360e6909ca4bf0cf434385230dc5497634d8ff8981b114c606525b8c22114c2f09006982b3054610525984ca1be292bc5e51841495626e84b2a4a70d4c9134ea9841e02a47545251842e1b2a606c44d1819493e7228be4903b1df440e4635901a18d2926c32d0bc21fd486d86caa497161c30050c58d421bba12bc2572189489e3089226a49315543004e1384ea43526f8cdf11bea1ad47094df18d621abc6f852478016034a852d0a513ae0284581524586be4052852c09f2149490e33590010d1149066ad84ae8c1b0cec08e860ca47f178c908523d83a60afa91dc5e10c2635524b6c96d12e2009a91cd1d515dd48de7c78fe2a46b0a642c5829ca4670d5c063861d088e0fb43b752318f5e1f1420184e3091d1b46196822121b61b420a4c363029132f613a8cbc9f8b1e2c7e24c5998b20c148d3522f8ce61b2a916d0bb063148ae29385f30dc548a63098357244f114c80340df84060d5c3098fa30c26080c06f8f8b0aed037e2f0875d1012037a38bc3570e2d48963b490aaa447080c1a78646a4433e2c87cc35721f1487e10190ab86ae031c855521d87f6313290dc3570c26091a06fc7f501be18da3c5c32d1892436c3c552198b5e1a9290bc5b10d49485613686f88e0f1c1c03f521384d21c02908c45d18d9483e2db8200a41b015c0ec52098a56403411a86e2a40f08bc14c5195827e4652902c34f1f55480e2ac855f0c3d47fe1af8374a3fb0c141ba51fb89e2029c04c51f98d363bd28fac699179147ce1d88db8a3e309d415f51ef833201bc7ca51ed867204740568182a3b3208c8e7cf8b18a1470685c8194a32f1a2414d51738b461a928b8c067217145ae23191638b7a18e28aac4850a01454e1ab9158a2a318f435a8638a217184c885514386ae18748a14f9fa23a3e7c87c51438dd220e43b6911c829305248b8511d8c3a4472898c78d1f1643e288ec0c70491441e19186cc86430c8418f89d69bef37dc32f8deea1ef178c61150ef88ba306a306c1cd0531081e103860d048d437e1838238a1ab0774328509d822e0a627ddc5f30dc11e4e0ae819882e70ce41b28fa11f76029c05684e709d61e4c0b980269abb139c8b9439982720e6210ec5e104060872668ccd116b902c60588d5ca12704cc2405085889a0e7c21b4fc5a1c62f920b9c17304ee3f127cdc0cd1f35073e0e78117053d41ae80a8fa0a0870b4450350159f2a023c6844fc98d120a72086c10d023a009a6f5c0a11bd533460618ab887e30fc46844c15953e2c0c6688c149f870b445404f9b8196009a7cbc99f1346159a7c8c5e116053c5e21383d9084939e655c8a9f154939be3958bec9c8b144c2f280a320da20ac6f5c7b3198d3576294818a982b30548368b069aa73dec6a9818886970d2c1a38a809aaf011c8684d53808a02da69bc1891ef6011485a46a98a9e152c354420d86323f8410685669a1306647ca806f01a53416024839a99f302541084cd18a1e3f22663c4471f2d1e2e2f2878a997b0d8c18c4cad8bbe11747c88a9f8bbe2a7a3c5c0a304411d9611084050f161d9263ac1130676062a638c33b1ef5257e32e895e98db0d5c8a146b986a61ae2634c65519f131962ca920698c30e0c8e0481380c2204a111c589044515de1ab8f9a80b715dc02d4c5d8a4e473a02fc05f23f5316619d915298ab0d048aa41c5867245420b6c039038903d60b680f498a30d4c737475380e21d4a626c03d223915d60328f16807700ec2ba4c49865a465a1d5c04d075531161c08dea98830d7c74a4afb86463f0a3efc16f0fbd1e4e0b88792878f0cd40c342378b0e08da149c293078d036e2c480da904f0cdc57d47a58a561e922b9c079104d013e0278572987b0d7c8eb4b83889e45aa46ac189029602da403c3590dd51d6e0ee90c484470e4c29482228e9b0cfc8b1472b8676061a386c52f0dee150a382c34d228513961f6850d09c9194609d8363057d18fe7ca82f88b5b0c8c7f145a1941a02845ea44fb88ea108227ac5fd0dc1128e2548782846f011c11b81d0891301e41e484bf104d079e0f3819887a711ec8ec84b0878f03e420d40db809a4212046c5410df1017e1dc83bf1a09016e14681c880530104014865518f100ce1408608805300cc1e98c650082016c00591f5005215542a5858f00be15b42dd8c710e5632f202fc03307a63194020805b001647d462e80290ab2017c0468c610e9a31b42d48c7509f631e202fc0510b1e1d543cf87fb0742) (ReplayFast.packedGroup 6 0x19ec058834d06463f92058c6bd0262091c33d84530da202c43ef876b017e4772368c1310d7a091c33d8a1508a618447f9825b15dd1af6098824705961af41a6832306d61e347c58f9d0cf51af609882470cf62cec1ab826f0d7a3e048858be48d7b04c41238a150a2e0b845d582e51b162de233dc2cb17f20d34191867b06ca475c7d792848cf70c8c1a682cb16ba0926898836a848f04c4123824917f606ac0d2834d147e2aec33d8f9d244e20f43c8825b13522c5487b831f21c60dac5cf82cd17a2086e8ee821b255519ee124813117f606ac51f8247069a2d7c309826f1f02308c22e80c721f9092612381310d7a092439d8f810cf606941918aa50c2242b233dc6bd0262092439d8f81048e2a3c5f2835908ba19ec36840b186ca475c5f9894712963e04817817317ca11cc5f68b790a260fb46a2847b0f0a02c2124c24904b61af239bc6a71bc9092635e8737049206ac06b929f182a4a7c8218eee8493091c0988b3b04924a745f2424982621cdc59d824717561af47c08a1501ae09242298613240a20d441c8f8f101a454239bc6bd048e04ec1b191dd017e035c94f87370356303460acf8124ca11cc7aa4c0d869a1bb441c876d106a3e3c19189eb223a114c81481d309be47c4366867913f11cde098813b06c61af41238b3b06ae4a742bb8f9f17ca20d40e98f811f1e47c450a863d0cf22de235ec131048e1cdc35e81a5069a496c52741858a5204440c2478b826a4a0235eca8f06b21af239dc73b035606944e0473b942a067c54747378262091c39d87df03561e2c191834d1f3a489c41e87371f5920967d78c508fbf2bbc2f092728e771cec098824723ba3ed405f80cb09ce1dac0d5878b0fbe435417e8d530437070410d47dfa30a234a3c5d18513ad1dae7c38aee8e7704c413747378bc23e4494190e315ad1b4630890fc8d7b496c577424782622fe44cf89a3035606941a68a3d1572091c5e786bd1f021b440b9926508e64a4c77146d1a05e30ac19f8c3717f22d743688b9d02263e847de80a709ce481c1828d088da30c8c166910d1f8241e235ecbcf186e2fe41918b1304de0d948eb92951c8a20f4610879121c64a4c1b5424782622fe40d28ab9035628f461b91e31f6a30c42738fbd173a091c7c0902f184249942398c2b0a260fb46a2910d08f61e12123d1dd186e268c4cf8b1323aa39145ae8c2121aa086e17e827b0fbe3e6a0e1cee70d7904c6133813082ff044c9038fa082630b9c0bf821b02622c5455d819f06b228fc19a812906ea0d745af86130406030c123876d10724a6a098c17f043604c4527819f06b2275c19a83c706ea2c1c1ae8ac90c26030c2bb883510723e3c3b6910d048e2b5c17690e3215a3052098c17f043604c40e1835d234e0dd453a83350e75070e2f0832d0ed60cd41ba83050da22c8c0898fa118b20a6404d922f03861cda10eca07033e2a02098c21d04360cb40bf8261250e1dac1e381310da22d44762910c82632a045978131018620923b5c32d0da20d3a10ec17f06b604a48d38335043a29d439dc19f13f11cde86d821e843b04a419a821b0bc205fc130821d069f298c0cf89ea82ff0b9c39b835f234e30f410d837506360cd40bf8b15173e28fc5e88c3302d20d3c1308b5e869f080c1a7417f86be0dd419a8737234e30f410d817f16d62e5c56b85cf13f105fe10d835f06ea0cd418d8737187a09840bf89d715923fac2bb417f82fe1b444f58b570b9f47647e5417f8bc24a1c5038b2f013e145c101817f0b9d1cde1af91a705be04ec09491dd05fa0cd432890d500e2035c94f80d303de003400e8167023e135c60684751ea91c5e34c8ff88da3184c2f087170eba20248ce80eb0c6d08761ab85cf043a4a222e7c2490b9e3ba2120cec50d95086e1338c371626086c19a82e7078e098409491ff18562d746688bcf250e2ae4287820304822e747d08c5921c6026c3398f910da109060b58203065a19fc139878b0c8e1c2461087710e761dac294819104823dec15592b084370cb483d8a3d06be05a404f851705ce30f48d38375173a0bf41308b5d06ae080c0bf92bd179e09cc3c4929482ff05a439b821b02fd4af6173835f027605248e080d7253e37ca5c4cf8117114aee33b8b908d9717843654afb8bc22bea87bcf9121ee2c520c2c0af03094ae60a58f9aa5274a4c5ce52b786461b3a83ec5af20f90fc627883f08e13080c19287088d9719e436552b58c3a10e2959d1e704014ac607f8290a45b475459d50a3a31e1e941a186c102de0d7c8ff900d234a0b74149826104ce48b2058c33f06522a7c8868be517da045405850099f1e2a7a10ec5e1065a3e3c10e84e10d9d173e80485cf21450876101832d20421c24141821ca4af3e446118b150bc630da7c8d2570bbe3e4292bd257162513d61a084f4a55f135c23a52ad86820c62955c1dd05c219421c7c521084e0e3c21252a98b7a2fe2307c01f0032033a2dcc60f0b7218e2953c69d0d7548f617b8271247a0902952c01d002e034a402c5db10090e3e1c78474a54719f46164285a5460a145bc52a385a60b3c5d5428f84e60a3a950d1d70d4d2f0e2ad85610c3d04c65e8910d178504b630987c0800b04c4002812c88730fb42238438a53f18743088b5ca53b177c908529b96be2f449028c36a53317cc36d529788a610d294acc511861))))) (q (q (q (ReplayFast.packedGroup 6 0xa2473a46278c4e1f92847c59f211d395e1468e56a52b14842135293835a270a945c3370db94a2637a86dea28b09d416d9144a50f206488352858cee144c23d91930fce1fa43e28f8f091e1b3436482ef07f21e1a941c80d0fd93f961a68fe4a5030cdc3798fbaa4f716948735275863a1a0e1698f6887df17b41f745f98bf21a0c37152738a6a1c0427a478984061e242bb489da21a19fc44e526586b20642904c34124113e461a88f908f170b843c5525b866a47fa849c10b2125016e01c805aa4ab00bc00151d18a5647420fdc35303f52a761a98a9c89570d64255414580de05128a7c34d229d491e1a98b28a32f13048cb5235865a1b32917cc5114f5489635182c489070424241520781220c62890c57f224147e66ed8a7ea36321ac33b8880a35b127414e4d8781da03946c3519d9b9a0384721519780ee0ea26d1c015001602ca682c41d1a0936866d083b11b45457e76783b31da9455619e86e2803b007400780b6a2a314ac37151479cce05e47034cbd82e232f2898c339045e0a5c0c1410d821a3dea890c0490e5d44761c285630ab21a9426350bf8a0e14145f04483890642fa885c52b201a023c46a50f78afe1cba512c50b0a0e141451249698d36281213cc5070a0a25a208ec33b023a01240c1427784ee0c4413c9154a1cb14a420f50c5837606f410041e78b62451c0f350bf84ee439285dc5090a16141c51650ad836206b4506420d86720832855c585072534162c28d04a14b028c04f89baa14706b44ff50598752410e2ab8484a00b01bc03891f09f930c7c19188da9f8314242838be89f5b155c2a586889f5706ec0e085650aa6465a7cfc5090a0e141460c466b853a19ac91a8fc88eeb179419687749f23049c0c84f69869a457a777c5630aa21a3a3afd19d0ebe15da774d255201518d631a88389dcf19e493d4ee38ce61b7a73cc2730e1136360d28a749af304fc0f282c49a8b061c3474d118b161a2a668ccd125462e7a668c679257531660188d10819f183c06785668b0f161c0e84c15916206944a54c0d815a04440c14a3f8d6a3d2251eca3d01d603b46bc4a3d9bde039c6d2475d90e206ac4a3473790ea06ac4a5473584e63da2382c03f213d1b4600692468d7b003400580d0819f349c01080ce880b27e40d58b78864328fc0d58bfa842f2fe40d58a3c82630b3c77940b1816204c462a8216848f031c95a4217816204c48c785d90f4a085c1a681a5244e403404d91a5020e052c1a1816f0d82267c4d18ab91626091c5ae876b06ca4ae414981950632083c1cc4247840646d4912875c8263085c1a681ab026202c451e873b048e0d0427a8a2908ba0c841b284730c22489c7aa85d904aa41648124321842e06ac51e80b1048e13d4514845d068204c439d834d13d60c847da8a0705a2481441c883d0eda1e441b582ed21550c8627390250bb21c12123c217035628f4438887502621cec1a680b113ae0c8435e92271f3a176494585e3107a0cf4514879113f2149c1b586db059a1b4450342178162085c62a813117f202c410b84f517ca11741a0873b142a05a40508515048e2eac1a9873506ca475c30883ed17e6431441a87af0f06101423d85d917da148c8124735826202c45fc8217068213d45f2873b142a028428a824717560d4c22e8b3b0c2648447d5869b0bb220d441c90250e6a1db440685230c722fb42db92a915f62f6c5bc808905ca072c10081d3048a02fc07091db0e6d2bee1938afa848f47747da80bf09ce40942ec8611198e42fc21c421782622fe40588aef042e0d0c12392730162085c0988bf915de0d0c1238947129609bc3b58a8f0fbf0d64913476ba34a041c95c91dc842f04c450a8aef06561cec35e836523ae2fcc0588bf90c221dac5d583530fbe0cf45bc816903f61a843539273200a085c0fa8eb095f714446c647df82621cec35e80b117f21dac577824724e51dae3b582fd25551dae7da84e7128e252c36f86d1a3ba04ec1b291d7049e0b843c582c51f363f7404292b302cd1af6098826e848f17642f186e117c904c61338130843b034c0ca413181620cdc10e91a502620d748d641318162087480687a5066e04a48d28293231e05bc36090bb06320db4058833702524a1c10e90a3201a026c8c785d90f4a417c1e381310d7a478489086d115ae091c59146d1859e47e235ecae3165e2dac540861304060c948d8421d816204c435e8261066e1b443b58129043a0d3c123c2030c260d4c123478582d205ac4e0476b8bb24a2c2f186e1033e2a92368c9d7033e293a35ec0b1066e04a40988c3d0d7a1b842ec861108a6489c31b8353101249d45e446bda14a02e4932867b88e6384225dc5d9244d091e25d9204826302c419b8129179e0d4c173833702522f3c1ba835f06ba41ec55c8b5d231e3154806905f02d61764589809b173a080c19282731abd02c60988247059602c461b8bfb035606941a68a3f157619ec7c0902f184630b422e850d0d7a0d948eb84731f3a0fb46198d45106a11ec3c146bd97f60d3417082cb05ca2e7c94d831d1f5d19ee1a68b1504830c7c7f240b1848e0b2c09880b10e7609040d2834d06462ae41b5878f1f1e39e47c090e3149e2bec53a4241826202c4123824117f21cec7c08be5151e0d642ef922684832fe457782e117560cb4172824116f102c612382cb0262) (ReplayFast.packedGroup 6 0x22c01b80090f3a41d428684e50fb603d401d8668809f00ac319810f0d861b040dd86b30d6a013c2c58689090e08c40468251077e44943ca879b0c4a1c8411484c30d4e1a8c152858f0b5e4834670422999da015c11442518d8a13f418b84f309d63464683838120f908c62b7856b1a3a344c32a85b4811b0ee402c810f005618cc35986b5009e1b0c3608d11052e162c3448487011a328c66f802d1d424492046c3b900b21acc118808d04da135435542318b2604849638d1d196630ec26182510d4d023636084d50df1013e36186c11ada35cc26183a30d46358c2d78d2d0856350432f808c805718cc015858d188e33aa015c7d107164ad42c686330d861b0464185a919724ad42c7830306220f641fe804f046208bc646802b0772016403f881121ea1ff435a861518ca3562015c02b005a31fa646c6b51ac50f6624f812b07b2323435a8d40991b1ad42158d62990718cc35992d10b1a311e36186c119711f462c686330d861b0465c81f70d6a31ca1c5c58d06fe07dc31986c509fa0c5c27984eb03760e2c62f907d07931acc63b438b87160f2469485b50caa34ca1e4c38b0c6616341bf86c509fa0c5c27984eb037641f41e485b50caa4b1a1e4c6b300a50e2e08783c90c661f4495a858f021e338402b86b31a5e311c3fc862507160762623cc65075a1ad4095849d1a591f4695a862b0b6a1f44694862d1a5616a495f47d1a56a16341bf86c509fa0c5c27984eb037641f42d586b31ace18b40294633821e1f44678863319e60f2603b84c1079240da319c63303f233da319c7d119e24ad42c781f718ae337402b810f077218cc6238cf5191a1fe431281d7085a08ec648806f217203a46414c8d98ca33ec2da86551a05311e1dc86c50d82311c6328cfb0462195c9254c4780ae1fe431281d70476413467e8433192201bc85c80e7190518ce31585b519f618cc6818cf50fdf1b0404647d199ba07dc62b87d119e6167c1d981f919ee311c67e8c8d0fdd311e2b781f718ae0ecc2cf803100ae311c2df838d0ff608ec8118d0d088e413467a4c478d8218ac2da8cfb0c66340c67a85410dfe098406b47d1821e07dc3e88c568fdf3a8c315862d0b6a33ea3e8c0ed104233d22cdc5af0d45043e0fb830b06220afc0fc810f18ae337467b85950b3634043f78c4719e232343618ea30c5616d47fd87d119f5323602b87fd21ea08a2623c1f718ae1b1427e831709e613ac0dd837f0b1a4ad483e85a919e633f421580e719ea44ec64147ef877e0ee46788cf30b5e4ad22cdc1f7021e315c66e8057196a07e467b8303062243fc3ac90f50b361fbc1d683bf077233c467992c9009e46b409547ef8d5e33fc8f390451949166e0fc810f19ee337465a90ff0eaa408c0fb8c5704d208c41178cfb1906166c67887ef075a04ac24e92a28fdf15ac66e8cb521fe18943fc86950b2a1fbc2df8c8d0fa318b467e459b805615ac8f4410f83f207dc0878c47194e339465d80570b3a449c3ac90f5197e343c018807f075a4a241de8d3519820a042cd8cb722fe4ac22cdc00b009632ac3e8859a9983449c3ab877f055a1b0416a83691aa2197c37d4cbf83f21b0c360858d0d62353465cc49d0d1132de0fc822f195f039c6434ca78d66043a2dac6c50d8216d2646c6c52121311e0fc81f70d66319a3a8c6c50d8218ac3168c6b0b6b08c4925410f83f20c4418582bf03ee1b0c08785b5243231da2dac6c30b6a486467645b580ae16d42d78d4f198241443ac90f50452346464683ad025612749684229877e08a22dac3810d8a1b0c0dd85670b1616d43a892d08b6b1b0c3a88d4e821f07e4188830b057e07dc36185b5256a043c96b92d525121ab495484a7188e32061dc83bf1a0d311e0fb8c4718bd043e08786c319021a9463b4c81995e329c6404caf8d861a946604ca78556329c3f290511a49329e36187570eb2438487a910100fe129c01886ad1a31320636192c08b6b07dc08781f906220c2c15f858f0b6a33946298ce119da0ee4640871920e24302640c3b901ce01fc640802d045e328c8f38cea8b6b07dc08781f90b6a16a46a78c77198234bc1dc90510eb243d4646c0e700fe1ad4646802d1ada08bc8f38cae8b6b07dc08781f906220c2c15f85b5194e0aac6258cbb0d4e32e41dc854b0b1e1b0c36084a707421e7c81186b5197e1a2424e8487196e15bc8924ca78b1e07e40fb81d90eae1d6487090f50f461a9c25392df1a4a32e462f859b194e44041d683bf25ba341a96fc1f707420eb462383b919764a242cd812b093e32aa623c3ad03ee319c62583b10b36316c62392dd893e04aa96dc69916594b6668e83b318f54b5e63b8d2f0766346296acc5319c20ecc66f49258d3224923f7ccdd196a33cc3f78d00a2e71b0c8b952d389421a22967d2cf1a024b4635a8d6ca59f1acc95152cd8d6633d2965c6b319e14b262c683aa8e77473439d52c79a061acc6bb52c589820852961d2c3076a0eec68352c39a420ec468552c18d4a33b295fc6b31a5d4af62d58628a577152c35152b98b5218a295ac6c50d8606ec1bf858d0acd4ace2c592b18d623532675c6b519d54aa62c9859519c14a8e3578cfea513349468783b318cd1fc619b92888e9f0cd40c1438d8b2a0e32393c19905f11c2e297835f0331040e079803902061c9c38586250e9e1fc40e4529b850e)) (q (ReplayFast.packedGroup 6 0x14c47b489929a371444676c67d1fa1337e3608281039600940098fb51fa633b429189851dde047c33e8cdf1ce5344e2958343231e3eec6864d11868244fa5dbc527176d34362fa88d486030c048af8da69a0f19dc4c24cff84c223c2645c6f3050717d48d5421184da08441b980b08423099c13088f10ac615442ac855f04da3e5c30983570c420844489832702ee05a400988d303a2427404f8df31bda0a0c3c448b1a442208a108c33102ee05a42af8021033e22c4130817106be09b413388d3213a0844195809f0ac615442ac855f1f2e23c4310861306ae322c8a5878899fb0d0c3454cfb8026008494086f3016e17d48c74cf38686062a678c525094933b62ac85630d490c066d083b9077e3b2a0e5c30101fe072c67682cb1296305439b91a513520a042a8856306fe0e14345867919be4a1c281850f094a261266fccf10a62337a678cfb50d3624a2676c2cb1296244c16d8737125246943958c71068e26a44c2829f8a0619dc7eb41cb860203fc2a880130ac6008467689130e6e469439590e31f421a2405b81cb053d33b618080ff12960b4c14085510ac61cdc8d289a90d1619e437e8ef292bb1c04058430184da0c0236cc6991fd6201a180c0b10df20cdc3608ced10ea158c2a885590abe3e5c07f830105be1b64080898509ae132c4ae89930b7a118c38b46d98abe00844898275033e0a644588cbd21aa0894108430181fe158c2a885590abe3e5c18089290db20dfc1c284d724be148c252895d122619cc2de82cf0d711b66058837306de1a6c1a98ced10ea158c2a885590abe3e5c07f8985033e05e44588c3d132611ec8ac88371072406c39184b30242059c0ca807b017e114c077430181620cdc67688750ac615442ac855f1f2e03fc1bf83850bb21b6436984a5130a0404489830124a624a2676c0ff066a3dec294874f0026008413380b699d70ca48ad4cb18d8205bc2958fd2921319dc4844c7984d621623e8cf0d07fe3842180c27505ae0a720ebc4431f1906861bf81d71fa6346c1c08d31060205bc18481710fa206840b0816318f20dd41d983e5121b136417c41a186fe346c180816f061e05c41c2829d19621294171848d10d624fc0d088a48fa3075c7e983010dbe0dfc68d83850fa232c4252848d131e242633c89088fa30dfc68d83811a6205bc1848025002605840ab811f18f2135c1d9872683af0c44181802b0542075c0158cdb06fe34741c28cb3094a1f420ebc02b19b60e04699830b06fe05840ab816325b2340c144872709a2075a150c2a102c60a6a0ebc5590ac61a8c0eb890c99c30e0c1c28d711ae6140266fc699132533763758ccba0a614da5dbc38306fe2eda646c51d0d820e0c1c28c8c89570fb422384aa81bb03740708d7a991336040738de698fb403c63e8c889983157c2a8877f197f3e043004cb7818a114c71f4c8d82e2323265ac4331c8d32be45b80c311e5329e70b80dd1c8d329665289770bca2362652c5df0bc22322651c3ed0c220d64062902899271b0437d4c91835606944214c8d8a5e1402641c36523ad30ee10c8c3a990324e41c4893e98ff139c7bd4c478b3243b261dc3ff11911fce4c7867d12351fc62af85590aa2158c7cb89710bbe26a23e8c48d051a24223bfc51b23c912f625e877e8f3b15642a885c88f370efc8f9479586ca06623bfc5590ac61a8a3a8cf090a823c72390c53f0a763f4a355cd2701a51a7e2a585550c0519a61d6857b2005015602a86588ccb15c42df4659805e01fa319c6872289186e19685e10a121b3a2f3d10925410f960d183e48b6b00f43ce45b18a3a1fc22d7c16518f510be216842b193909562178c96809f095402745ab885e324a153cc730d5e0a9a2cdc6c10cbe339a2c6c7ef1a65162e3f78d688adf015c1c645499a821abc1178d42886310c43c344e58c3a15d2262c65f0fdd0ae636185b1057111fe34f912a87fb1b0437c43d98fde35821e4cd510d5e35ca1d1c5410d82196437c43a19902317c1d88c5a8717420c63183b91a410c5e6928d0f075e34d216ac5cb0c5a179a15ac6b318ad0a9e1178c7683b706dc33282b50a92176c0ed42978d8a16ac326861e84a3187459c402b83d200aa0fac4c30d864222015c1f5005508be361822e84631b0c90c422f8b5e12fc35142298ade0efc892410f8d5e014a086c3bf1a15013e36292bc805707e40158633021e1b1436181bb009e04341c085670b16353411484c50d4508a63588d4e821b07e4015804f256a339431981f71a4a4a240468d4f256608a2046c6c30d461a9425382a50119013e027802b03f2043c2ac854b045216bc2d48caf1a963494023822f03a204342198c96821b08bc023830309d606ec037808f021a4342114c02b03f2339402786331a9e0ab489387570efe08a41368d510d561b0c36086b11a9a135434442298d861b043588d511a9a1bec688836905020b520ebc6991aed03d634c808d8fe6423a027c02b03ee07e4633403789861a8a015c633021e07dc015804f18a600dc62d403b808e08bc85a403783ee00dc62f84c107921b0c2cd40378b2a07dc1d886b318ee00dc75186b50ea231cc261903f18dd00de2b783b100ca1acc63b83770b2a06dc61c81210ff61fe43fe90230c4a41c40eb81d9074208ec15282a7094e332c63784330862186c621912b00de42e4753847f187e) (ReplayFast.packedGroup 6 0x5841d081570e4d0db61b6805f083e1b042af855108d218041ec436d86da107c18184f3061613ac00d838306fe00842ec8427213a03447bd842f82ae066220fc36d00be107c00d80212271107e2af86c10aa2181c46f83d886db0db4279830b09d600a40d18013004202dc80b8f9510850db61c0805f06da107c32f8d32883f0e042c6436d80be0db420f87ef1941107e32f8ca086db09e4219805f0b160dfc13c84331a2a11a414a83b10cba352a14ac4f3061618fa108c55f0aa2195c300405f84f20e041088d3f1a420db402f837f0d82157c2a884eb0706107c30085590ac6008414a42118d82157c2a884eb06fe0e0c02f841f0c0215642b1802104220a5613286aa842309e4217829480bf09e41c086c10052068c2af85510c0e017c0098021016e00ac1bf84510006342c61d8c8481b30864464402984f2157c2a8838100521bdc37a853f0a76150413386010efe237c0208fd300bf34a46aa842b1a7100a613c8381005214f428f851b0a3a006c010826d00be099c13088df01a63cdc65a8f6a805300a4108882701b2017a1c2c3b5078236aa02fc55f0aa209b413389710c0500a610888270bb20cdc64686c10a723f4c184837509b207f417c816507020dfc014805f0f2d0846136821086db10cc64a429584f20e0469585ab1a4108462ac85510ac6133c26a84d90d461a242e481a10a7214bc36782f881b3157c2a883351ef608441b680d9197e17fa06cc385196214b464685510ac616c414a8a4906b6156435680d8870b157c2a8856306ba09745248601052a16c21b6c3351ef60e942a880130ac600841b68827042209e400d8383070a00840698c410c8223cc657861d208214e46608e3f088e25da320c01b0042034c62086110c82031c06288888c8309e4726436d86ba097452480b7052a217c3bf421184d6084206cc9250036008406c827907023ddc79f84331ca508460b786411fa60e940098021016e14b410883351ef615641c1856312be190c1b6835b0d5a1cdc4d7464382c62922320c3a500260084279826b0a8611ac05b42798abe1564901864904f2068c32084cf09aa46dc77788810c861e943a88953131e2674435891a8ea31d44440c64104f2068c8db84d909aa133c49989571202256c435c699229d1d4613c81a309aa19048db8eef0a3e190c3a8885f8a7206860d08ce08c87190413c81a30a3e05bc901838106fe190c3908303074205847bd475184f2068c26a8641236e3bbc1c0837f12123c747ac83af1e791b3e1bf89a3130a05944d74641a4061b3c13c81a308d619043bf46cfa4061b3c13c81a3002600843a8893910b202d405085590ac60dfc26784d509b225143518c150d3237ea3a8c75104f2068c0d5886509b2115c42f475184f2068c2a8856306fe324464681ab10ca135426c91b10d1221ac42f83890ea117de168913484f306c44408279035a216213cc2790947193408a91a50e6d09e6440827909da25b213cc5f704f2220422885f7094614da426c1ad109930566408932976f116c230895491e34b4c14c460b869a0d4c49044a38c161f9c3f48f8b0f721bb437382f5069a24e44a283ed094610d2440d2030d9f157c2ac86488c9b0dfc1c2811519e1192613286288bef480c1c1837f0bee192432090e48c93193490145f7a40617dc5db864911e117de0d6855f0ab217dc60a89a9213a18a40d8825d10b117de44085092406114463c8c5d0bb217dc424832d227a1b3a63cd2030a6a157c2ac8469108618a41b291d709b53176901837f084642740d88c78982b190490149af935e30547b386b11dc9305635786b51de926be7798f790d663d923f9c9090fe525f643d85e310c922f646f8f4e910b22142f088bc91bf32944d788df0bc625f24d4c38306fe4a52492c69b1249268e1c0837f13273c3479583b11e9126168e291c287430e84944496d836225b24b8c55f0aa20e0c1bf909d0842108c2938600908706b40d3884292db069c44b492987020dfc49491c70762252e1dc8dac92530e041bf8ef70f363c823f6c7b30fd9244e16986790d2a4a1a478c4f518b9234e29b903d0fd122662f9918e90eb031c21c47f182de14a47e943e585ae0dd2108ccfb2019068e10880b1034609b44a542118346252c108887507060dfc1f286f3135209ac132865f11a623c4407865521ca25c21f2c1a31296084443a83c7130a157c2a880250036004c01089a3113225b422e891313521cdc2ff87f107c9244e0d1894b042221d41e38335004214ac82f88d51dde482244cc9a30346252c1088875078e0cd480c90e31f0214a404d89131dde234c192889913521b8c2ec875f19fd22664d181a31296084443a8f8111a60f1c4c290e3122619f480c809b249a080c67f47378aa2158c345872b0d110f9633b84731e95072e345889883470f940d1891306d2072c2a885630e6e1cac82f81130dfa1a2473a43e587ca26a40d1891320be0da439b44ed870214c409e91e322390f960d1891306d21cdc3958d068347068c4d4867907ca21d40d189a90a2e072c1698ee705e23f5a1f2c1a3050215442b1837f070a0f9408a85250d1612921f2c369182a26140d189a90cfe143c0e582d30b5a455c41482730f8e24a47e891e31325068e1b481a319620d0c60a85311326061c34c914f1309068e1b481a309da0f9418e82d319be))) (q (q (ReplayFast.packedGroup 6 0x84c31585e10c0a35820a7c0e91a8d03060b2800480f3347400280771aa20efc2d7407783fa001203ac3a718f500160028d0300ea45cc6bb86b108d235ca03acd0300561b0c18186c10622354435a92c71ae61a94921854b0861001603a80771a6615cc0028d51097e4b1a002c07500ee34cc2d9800506160c448259197058501de03a807703e2354203bcd030056336c1ff8c7b005e0ee42b880771986015438d87490832072203bc075057a4b1a03ac2a51a0600ac66d83ff18f600bc185831119de0b0415f84f71a66388c3aa8749222e35cc20c84c303923f742b88d50800b340c0158cdb07fe31ec017830b06220014152807500f233bc15f814f00ee34cc71187550e92445c6b98fdd083249b46a8407983c2001203ac30b06220b0403a82c2800b340c1ff8c7b0d8a1b0c27984f9000a01e403a8d33198603046bb84c7055e12b45d981e325b20ee4693857f1aa103063619216800b00146bb80c1046234ca060c0051aee33bc68186c50b3e03043ac857521da08ec661806f194208fc95c8d68818333bc2cf80051aee340c0158cdb07fe31ec01786c30f3203046b991170e8e18942ba90ed198601bc2618ca10d5a08fc2d48d6881831b04921822722e6121c68e82291aa1001601583ff0d8a00140378077194234cc219842d1ad2351c1008645212d0016681802b19b60ffc63d802f19de014484a87550e92445c6b9875921ea1d5c87082ad198601540ce8d3300e6328406084a7018a00120cec22725b103066618cef00a200ac66d802f036a0c54279830b00e632840ce80e31a8e0a5c6b48259047e238452b8b2d0246030400440378d860c2c18882c1057e168c01b446980561b0c18186c1062215f4478927e8863433c2508298883300ac66d86c105020a241438d7307ae32ca1ffc1ff1aa207bc677802b19b6340c36183030d820c440b08cb3053241943a3862520a21ad46618d73258e130c95d90ce87cf18142c2842087a306d42bc803d0fb90e067c5918c83470d8c09d82db2225004e2ac8563070205bc25181a3099e147c8db8eef0d46004c884852f191a24947e987f31ad9004e00981a503460e048db84cf0946004c45288ab10d6223a1c1c6771edd068e0d181b100250e0600983810362068a1c0c013192213548848c8d0356214c8d885f6804b1f1c3d8401b88a20f62009c381002600944a2801b0706068c4b684511f6a139c7de83d1127e0f6634c83a087a315442b1818719fa19321d0c47b0a0a14dc3f38f8b0f9a1bac37384af05ea10c21c1c013128a05bc2ac8563236e135435188ff1dde24fc34c867d1ada1c847bc40258026133c276896d0345006e00989210ab2009400d8563128a1ab43508c51106a20ec7c7873f0f7e0e0c4b6889702a2068c7c8812701ca3a4c2a08e8a87070e04009801b0706068c22885370a12141c28291d112a50e0e00991b709aa323447f893f221a254a1c0c01310b206b41e881a3112e133c8848c8d09aa249430589531fde24fa1bfc6770a1e460210fc09b043d0db622f82d7999615da13cc2d7208d004e133801281b3332c6ed405f8a6e414c83040299bb600868299192802709b406c8013066a0984173805f087e00a40d186f923fe00840d3888518da2222010c1a7116d004e1e3833500be004c010900d0a56417c05b84191dde1b8a06cc0d904da4274130805f087e00a40d1838306fe21340d6884910f631b42ec901312f908461ab878881b300a40d1805f042209b484e82e7108630f437c85590aa2158c35180d907c6135c34489ae81b311dc4d484da81771424469405f81b202ec02f80290abe15642a88563004209e44b88529066a1fc47bd84d102ae098435590270a6509e606c838106fe171c04483e8843b11448c940d984da036405d805f005225c43f882f90a620f1c26d40d984da08743ce80d91251087605d826d12e2058482a40d9805211240d140bb8052068c05d8bb704f207fc1bf80d906da3c141c08f230176371c1d9821c86db157c07882798abe154413c826d0c0509e606c80bb07020dfc7918f051e820ec410ec955118e004c01080b72195036605d8029034609e400d8013004217641b683a107b203644948261016e056c806884306be08721ecc6f30cc10e8613688de86db02ec2ac855104da172206cc8c712aa178c4b140bb87020dfc1b683d907d202ec0fb80028177157c2a8826d0c060db41f380bb07b209b41b6827901b20e847a183ff0c2223621ffc0130042086405b8e06874303641b68279002600841d083ff043211a21ffc27906fe3c1c009802111920ffc234c0b71c150e8606c862d04da23641f3855f0aa2180c1b680290346004c01080b7201a0e8206cc55f0aa209b4301836d07b23d0402083e700be03647a586d51fa60dcc76d86b3097a014a1f3c26d06da00a437c83e681b31ad41b98eda8177004c1bf8021231e3d3c05d87d101b238421f3c55f0aa2180c45e43d98026008405b83e70abe1544136860306da0f6446f841f9c12039c6e343d98026008405b855f0aa209b4301836d0052068c80683a1035a21221d0c3a1035a21921d0c0a3035a25f4704436d805211440d141a186ae1874063902880bf13cc275855900be0db41f183a30cba3ecc0d0436d883e017c27586c107060dfc1b68211084e427418184f3061613ac1c0837f1ef6) (ReplayFast.packedGroup 6 0x4c10d419d80260e620b9c0130ed5053e0098f9a829b004c0b9414780261d320a2c013028d0436009902c81eb004c342408d80261a0202cc013213100ce0099056804f004c2b340078026009a002c6f9016100060028001000e00cc02c84c5011a4b14046830b06220afc11880f5029e04346a183bb1a31043608683bb259904360a792ca81eb02341858311057e08c496740c18056340466c82891ad90236188838b0b6e0234881830b02b60afc96786c30d4a1a9c2a584cb20fd016601980070b6e000401584f306161c9c0ad8200806707bc000810d01ea0304002800700b200cc0fa92ce80b33e9c262814f005613cc18582f923de079c02c8cc50d66336202cc14519ea318c6908d0b1952016462c414581da0ad463b410d81ea0304000802b060613cc18586c10622043414d84a11f5a0514038863e828b13cc8188fb505f104360008007018203d436083d709e60c2c17c91ef03ce4b3a07ac005000e3e9c0f784c50715030600280071f4e093c26281ef07160a5203dc47b00f3143c44e406b80860e5201cc63d1fda201a019c4f306161c9a003c00703fe00ca01bc03700722b4c2ef8ad8807317942f08b8a806f2e3456d85e3174100ce00380010066315c23481f118e600dc8b986b118ed00ce0038005000207c41d1803708d245cc01980ed1a8100ce01980ed1a8500ce35880ed19e9001e0158001000a00e410084f3061600cc3938c67006601ac0038d0f077a131469a400786160c440038d3501c6325c244824f079500ce01984c10ae500ce0158ccf18ce00bc67b86c11a4a0164035807f0e36408c3a491171a9a01e468785790066449203cc02b0d860c0c3608311226e162414c868a80d7131403c403982b6001426284f30616066401c864b00d6352c12a8d3480d734d40338263216e03ac64340398002001426284f306160664393806b1a1e32ec69a802b199e33dc18184eb06220584881829919563dec6a68039050e01ec692802b199e07bc6728627222d01ee65d807b19ee0c2c3608311073a0b1c1e28d4f05861e9c3d482af1f163e3c5348b6d16de27c48d1862f240101ae65d8d350056333c67b830306160c441c3808d058e05846a782c3053232ac157828708c62db2003c0e101ce325c64382a30a9601aa000c0050b360014015819d000215c42b580c118d2334a000c001000a07b4086819d01ea06dc02b82a50056051400387f90ffa41c487a814d0cb233620a6c057005608c435384a7211e196466440078b2a1b0400385be828b1a6c07ac001033a043400281ed01ea00ac360814519aa33a41b9859500ae076431286fb0ff218ac332414580020674086800500561b042c8814d00ae07640a2862500061fe41b9863118ca1bec32a8cd2836f03b4671414d83da338c0768000828b16440ec86250ff21b0433280078c56339a000c01303c60674086800503da03d4165802b18c6314c6378c4f18720dcc0db85950c6215c4332842b0ff61fe462f90230e92189410c8c4300e6071c04d808f0452001c000806103921f8c6258325042613dc63b822f03aa08f414b823b216e09bc0a68655075231ac2ad921d028a012462d429797461b9430c836b22561e343338646845f0c9400381b7056609cc23f85cd0b96357a114c02b189e165433287fb0e92071c03985710f420e320e3c02b189e1b1427e84eb0d8230fc01a81c70fc631ac109865507ce18020f1c10d03c5086611f805d0719078e279830b02b21c9a0cec1fd033904360fe810d033b34d40b280ed18cd04360b2819d029e04341e083bb18b504360868c62833b0e2c15383c10a91053e36186c10b1232e207ac3730c96324a060c02b0ae215b466b408da5860c5a03cc38b1a6a319c1db8d2480ef031452140338392121c019405b8c3a18445ac404f8b461a8a002c00500ee3542002c005018231ea002c00500b60ae4677804f1a66164c0158cdb09e60c2c01783b9011a152c2d48d6900f247dc25386a705761c9a03cc02b19b61b14360879f0f461d243fe87e30cca084c315862d0c02358202dc04f1a66030463d83b91aee016c6778079054a03d203cc04f1a660ee40158cdb005e164c2b8807901ea1a740a791f720e641ba0a7c2130b6e0f241dc802b19b600bc2c9857106f206d4360869d0d2e47dc3cf87a30e9244ac3fe81c90bba19941408d610c5637aa03cc6c10d362ee202dc1ed0009013e00986c50d86013c02d8d510b4a15fc69385671036004403ac4cb0e5d016e027822f1aee16dc03c805b1a8e0f0463d91030791016e027802b19b615c403a8cb300b61d2c401822f1aee0a5c6b4819d082a053c647419d8b6e13fc1e4414f8056336c2b883f50826358410c82d480eb00ac66d8571009e13f427583ab093e16146c98d6107ea01d464784250432071c3a5880305aa0a5c6b44075809e127c6c983ab0a9601e420a8d47078201d202dc02b19b600e436186c10392016c14090cd1ae501e600284f306160574393404f80f2013c0a788211985053e279830b02421c9a027cd47018231ec0a78c8f018231ec03c802b19b634742bc803d045e35dc00281ed03fa33bc6a8859d033a0fd40719011194218c40278d68833b08bc6bb800503da33bc2ce81fd1aa201e468e86c50d8206741fd8d61046a181c2c183c8833b00ac66d8579007a1b046918c012022)) (q (ReplayFast.packedGroup 6 0x83618a820c84f30d6c13c4559867a18ca2a4c5270bf110461178a0883ab10440ea430f859e3cd2178c2f1247909de187827687ff0c9436543d785d642a21c5c35715a1073617281cc86cf15241c591d706ce13e41eb91091282048448e82cf07fd0e2e1c584f9112512f636092ac87ff09cc81543cd816a1bea148c5610ab64282141c2d11ed102d61e68315050602d414883630ab10a4605a828307fe0f3418a84bd11f60a4441a855906ca43e447144bda0be0f32148c7730ac619cc05a83ff079a0c5414884bd0abe463a25ec0b505060ffc4a383cd097a0c52148c283123a09cc1e691a501fe159c7c088c3064a0b3c1484567879a0d0c295801f04d2354a2b1c3cd068614ac00f86e30ac648ac686456387fe0a0c1e68315016a251c29583430dc612f62ec84898ab22534232836509790ffe1e68315050602d42ac81b106ca0d8c82f890f11da249c18e82cd20f212243c643cd850602d41b3c75d03624722141c0b5003e0ffc1b382830ac60f32141c6f325020cdc29582831aa50d9e05a83ff0ace0c542b6835d068a14ac19b85530aca069c44388b30c2611940c3905f200e17641b3456d86de02c22b3c3ff016a0f341ff8563835a069c41f44bd91c631b44a643678d1e1b8a05ac01f0a3a02d41a1836722f61bc47dd88d486cf12f41b480b506860c54250836706ca48241374367897a02d48db8567097a02d41a184a10ac60c541b483670ac2156c310818705a6069445988871142184c33e82e11dd5158e05a831506c212f405a91b70686061c2b38563034a22822b3c1a51115158e25e80b5236e13f41a184a10a3a1b8c2ec91a501fe403404d867d034a1d849048882897b02d418a8343097a1bc437a91b7030e128447d893b0cfa158c449856706c2247416782730e7a133c4a04567912615842ad88e30c1e18841c680c31c91158e2b0855b0aca44241b2891d0d4a18841c68f72897b02d41a187a50943154c2b291b71a89126e280849b09710e364a6861311c50b2612c826e816b147436085610aca007c05a86f105920f240b8852f07ae150c23583f30a02135425c42c984da02d65e18019003e02d406881bd037e0b2412c835d07910b2605a83c9104e17641d187df2452221a05ac0b50a3a1b040df81c102e214bc1ff838d0a86128425e83190dc60d141b285d904de158c0d582c8897b02d41ff82fb06360d0425e438d871a0ffe0b886c107fd0e362a0843f07ae14bc05a856703563ed426c838d10b5159e5e1894d10aa18440ab8e1b02f239c22b1d227129912f619e8bc307ae14bc25e894d10aa230c3088fb50bce027c48e869b1c3112f60d58fb5027a13f425e44a182e21b040df81c103761b4c36b82391f4a0c621c6c4a1035621dc0c9c5bd24b902d61c68011003e02d405986f50682064c2a9856509aa1a3c1e483d7038206ec0ab91ea8abf0dbc38045598ab2224c0d888ac8ab3069c0d289468aa3212c30988768593176442a88770592460c2fe844510c1152627c88fa82370b8c08d453385a6241a27ec2d305a223e227cc1ab059113b600f8d08823707040dd811a897b3da443644a3867208e2164c87d0592214416884a3097a21b2262c50f0cee4a1a25ec3231ed112ae1cf8e02894721f416484cf10e2214425186770996219a251c50905a20d1c7eb411b8532046c7d542c990fa06f40e084a3107e1944884813b06c60b6c43882c9109e142448944a386d20e2a250c1ab10a1122691088ec88ff048425844698a5633ca219c919117224bc47a8431864a09cc0b58210885b19e448142bd857a26ac2f18978857b17942f0897285730af433c82b88833245433c89aa87ff0d7c19b8fe087f720ac41787630f2249ac179836a87af14bc00c801f1f6e06641b280d287930e2c1e488928797048481543c9835620fa1e2c3ab033e22e42f08882875721f42f08844874722cc0cf887681bb0374644439982d60d421c6c011003e02cc27a9278871706940cf885484ab143412a435187da44ba18bcbc304b10c560b786c106863f82188c0c7018a221a119c011003e02cc11980b685ab230433c88da857b246433e898a85770bec15f42b98cee241a15ac3351fc10ace2229148855f005400580b4824f049c167869d06a23ee214ec27505b60a72156c40309c61242154c3651d290a6e226839f087508be1178bad053606c45e742a79f0209ba009c36500250a6e1178bad236e133c5b6927517950a5e33e9180852b443480f9192845f0a5c5e7851f066a3dec07f822f15060d641e38bc5052a1bd45e9850f236e2db433f9181099e2f2a14bc22f034e2a0a14ac22f15060cd414a8f7b0a3e069c5e7429582c60cd41ba835d1662099c8ea8ae484ab05ac255422f925608bc114c3350a3e0aa41148f7a845f2f3c19a8187178a1414117823d8fd208c62288536845f3e3c3e28335030e2f14282835f125608bc5e9910d16da3ef48718fa109ce2efc7ca819920da023c57291ed033908be19a8187178a30f45e5847b20be46945b680ff0cfa124a114c70b04323102009c52f1d2a004c0cc421b867a1b7a043c0870106001a10cc08f008a004a106c51d0a5e0d0c7bd82a902963a540cc808f002507d62bc8055210e16d20f6c073206d079e6c3919c83c70124682839b0b121b8a0eac5d101260fca009c0131ed9071e009820c836f) (q (ReplayFast.packedGroup 6 0x21e21b3d01b106e45f21a4c6770a1e123a19cc37706fa0dec33b8eab0fb50b563e782d484b30cc4845406980d20962199c49509ba126218bc4df03410c461bd837d0f050b7626e82d58d3212ba158c6391fea468a0faca7b034e2eaa02ac59f0af200c40fa80550e361c6481187490c4a41c46268d490392388c2ba91f70a1a0c9410182730562162a15ec41321550ae62848d8a856b0d0c88542a1867e062210ccf9d08a63fda008c0110431021e0088086802700440094229802208a20cec011033905ce0088172829f00440a7414d802205320a2c01102890436008810c81eb004407a408d802202320a3c011028d00ce0088032804f004401340078022001a148c061223d08ce89686de838f0fb484241c189ce06620dfc527253106ee284844911a5066e1ab8fa2818313bc25240b584060d248e940798cb6194c8c74023867a1a3a00fc203243500668e189851e920efc6e74011802209b403c401180f2008c00881b104c615842ad8019003e238c31480d3018e4622008c07904c6004405a88cf23aa23b205ac26900f1008e00880b50df9004605a8011129e13e40d288b9221246dc267891909fa266418e8f68802302d42ad8553002200642b281c10376007c01191b709f22154060819b09aa136426786890e5e24c41d482a1067202cc461809f1bf238341d78e00833701e401180b5236e13e40608855037e06ec21f846b0cae24d493c83ed01421dd425188c2818319dc26a893a8047066c2678023038e135406041c7837a069445341bd8b5a0e04411419b804623ec44983290cf21354267893b1282143c08dcf4d22f9008e05a84d50572442401188fb123a033e1679134804702d401184f8818324ec2998323019d008e29781710aa6159403c85610ab6008c00f851f09aa13642678001090a140406085430cb6046c7bd819b04c61aaa08dc16302c24312067c93b1ed225fa060c0110032008c00f846b18c101e605a80c1135601e44a681b1035606944cf8877116646dc8848915125613f41a38ceb09aa261a03cc0b5018226ac03c899f019e21dc1d1852f0e163ed409e892b132a314441a8f8f0c7a1064198811a819f030405a89ab00f2267c0678e7b01fe0f1c8db8987122a143c33c8fe310521f1c7e884cf132901e60d681a710ee22cc0b78335187a0f1c1af8995130e3f8423d84eb20723ef407f80791229033e05a80c113560c6c194811b122903060e380b5018215842ad80cf046622e40de88f50c42184c4a785530aca06c44d284f9236e0cfc0c386910df60ae47ba41bd929e15842ad81bd037e0d9430f861124de096441c80bf0e260acc4bc8f8109f108ce0e380b5018206944a740cf838e02d4060894f04de236c7e480cf034a22e2067c94f069a114c8c1926f03620af441e89a509f206dc3c891b709fa0daa060c0b5038e033c4d282670aa6158430082b50ab6154c0de8565038206b40d3829110fa22e419a823305ce30f41e386511fc21a4448c89990d5a24bc35080c0856b0d7c0d388b8819f071c05a85610aa60984133860111b60a44067835b06be22e40cf887d236e10ca148c1710941033e05a81c704c223d413388db040623d42b0855b0aa6159430986210522033c45c80c3033e327415a887c85230d5c30981bd0382310405f921b0eda20e490286e9125e1a5416e82c08397136400041c7816a0a4437d82d5052202d42b0855b0aa615940e081cb09f20f240b8831106ca187c1b386111ad2071a188c5610ab6188c4718019003e0e340699186839702d414882d50ac2154c0b7833f1f0217fc0e580b1036202c449a85df1ac212247f041cb8aa615842ff91b70396147c7bd85530aca1a2c18885df120610b416981631de50c462a985650d163dbc0c382b88397154c2b289350bbe0c4439581ca8623154c2b2893b0d120e0a16ac291016a09bc188831706660b5446185e10aa6158430085650466072e0e588fa85ab0dc42f082330aa61594460868b05aa0b4c77981a511060d94297879286e3154c2b086010aca08cc3458f6f09aa0ae2199c317052202c428484650362230c19685e1218d0c5e14883cc86230a4405a85530ac21804008801f01660c4438184f9118621542f0809f08a61504704431189f2154c2b08601118621542f0809f1c2d0a4605a829106e20c441308333066a154c2b086010022007c059801901a6066c0588ca7035a0eaa188c0b505220ccc19a837104c2154c2b086010022007c059855b0aca033c1e28ca6852302d42b0855b0aa60a441888261062e3f8431082670c0213b4443923b110513b627984ec862f02d42b08553062e01041338600862f05c418885e104ce220a188c3110522063400c801f01a206f40df8316894305bc1e280408623063414880b50ac2156c2a98565019e0c442b0855b0c42030c0cf84a11fc205bc2a88c9a8943184c64e43118622069c4764311831a067c425816f1cf6046c08a84a11fc20ae41888c9e852315942a9856106be156c1ae80cf05220dbc05a82670c02166c44388830c2617847b5459b8b3622fc19691748b37030c3098e4c84670cec08982331f4116561698fd68b27149c37141c38d32070c8ac459198fe06622c6c55d0c05162e23d83ed0e6115b600590368acf142433c88192015158e1a191508abf48dc3f441018202346a18ac3bb0f35) (ReplayFast.packedGroup 6 0x7061af81c087371fb4201438d913e2254940846511690e0e37f80b083c7162c4a440db868614ac0f18469009a036c1cd85850ac50dc61af81c1207105f6752853682f702941c68948804b0ddc1be837b004902960528433078902961e2837102f60e0c26c885d014a0dec420847f18821f4c05f8713210905ee0bd851b06e20f141d18401014905ee1b883c5074605f405283ab088205ec431851f080308a42d9417b86e20f14052817b06ee0df4247816b08021eb43d887cd0f8e11fc28f903901fe124223fc0a506fa0de4420847f0e1510060be80a506ee0dec20084030bbe121a247c37102fa02941bb837b0b56154c3d684010806121e2f2809b074a13b2220c0a506ee0dec4bd887f074a08a404d88bb080605ac2d587ac87570f140be80a50b6219cc41385d902f60ddc1be837906f6123c3e187c90f9a16ac3d984b102d61004090870b113d0dc60bd850f0a1a02941bc837b075618ac220886312f608a41328371113e239c3e180c90c3a1ee421e4441814a05ec28783ab0a0605f41bd928108d621fc3868f8104ca22ec46e88f706b2031430e82030edd0eae0be80a506f20dec22087c30f7210dc21a80bf0c2231041d588b4888305ec287850d02fa02941bc837b08821f4c38984350c220dc44d64441878a0de416e43c582fa02940bd84cf06ee1104437851f045240e445480ff078a143c4cd85b1075619cc3dd87c506650f1626780a5045222a40b5817d078911060be80a502f6133c1bc837b02d2144418887bb086a184430e899704ca23aa1d1c0a502f6133c37a83a30b5e0e8c05286f502f610cc220887e886705ec28882d4874702941148495086605ec24384cf074622a224ac17b0866110628782d48867029437a84cf092a266a0bec0a502f6133c0be85110a1e10cc37a887f133608a424a443382f605f428784d9086611344b2443382fa05ec288850d014a1364219885d0b364a044314433814a16c4339833702fa140c0bd850d099e13641bb8379207203fc19987c30f9a10cc16e896a88673eec229844d12c105f621980a50dea05ec24384cf05aa266c27c83a302f90b5616a82f50ae910ce21f84cf09b210cc4ac84410a8614bc1c1889a888313640bd851d0a3e259427c885c886710fc21985430a5e11042d985b502d20b522dac383108116ce052817b06ee0df41bc9039066a03fc09484910f861f342d584af02d61a844484441814a05ec267837d06f622a4225844102d6265c4b587db25021f1c1a4899a886705ec267851d0a3e10cc2d7c86f09f2266a219c51b0a3e0b540b4844110c505ee26780a502f610cc1e38980886702940bd8433078e0e044514495870222ea0bdc43302f6133c4378381108110ce0bd80a5099e31043858229017e048443784950fa61c4c267886f09b221741bd9084814b029421988950b5e0d4c884891e8b5f02942678575128510ce26780a50702250a0bec86f045222a20bdc0a502f6135449e417b82f616bc2d9816906f20b540be8367113d05f62d7817b0b6a10cc0be45b582d2145c16a443382f616bc34c84d906fa0de437a85b1250219cc5b282f9095e1f5c3e6877d102a10744c488b5125a1f840938916883b16f435b417d8b5e05a41bc88bb06ce0b520bdc5af0d3216cc0b4870b024210cc28b835f0e160ddc2f3817d02f613540ab898d12ce37a472f841d104d16be26785ae8b6714540b484cf05aa16be26a89808b570df41bd87868b37112c43c40258a1a100c012849087870ddc1bc83c286930ddc1be834889ff0af427f86da8aa70ddc1be837b0a26177c6cc40a5899e02941a68575035621ba219c37d06f2154a1e4c58b10dd02962d58433014a0e342cd40a582ee02942d789ad234a16d42d983c88b6b0b4c8db89168b6702947c085af11ae26b48d280ff063e0d341bb836b0f1e46dc3e289170cfa0cca2d7c5af0de20d342ba84cf133516be235851f0a8614b444c858b1335029628f816f014a13641bb837912ea25ec1a685750de21b0480691a5231e25ac0ea85d70a5a140425b8f008b5713642c584cf12b110ce22584328ab701247d8443386f20dec2194397a1ce40dc2a5800b072d10b61be837b0ab5004e19f87ff014e3dec056801288270ddc1be910d0cfe42021fac43f03410296267842d07ea13641bb837d06f6162c4cb89590b36121c286838d133645ec46684410b5621bc0b480a5082516ae3788377236e46948ef890b02c60b4c76845a9872642ac2c486da8b3f43ac248459b89aa133c2c58980878716f41e1442d869a0de41bd8445085a3e722b6c56d0729162e1a6857586fa0de42b2c699248245622b0cf9d0f7a13721e6c7830799156e75690f88aa70c443e784b08aa341b42f2853390561ecc20344fd8f86123a27cc51706ee0df47bf8677210113b643c826b108d13761bc837b0c224a5a25ac52f0a3e150a251c7cd0f85128637a833706be1c2c0ae8374892b0df41bc8699096912263088453205111263089028886749bc216c6112209106649e915d10ad104e8948402879b20d48ac43c99312045443c43c586fa0dec3ec871307570de41bd80c5086d0e8e0b5833913010e361bb837d0cee143c84085ac86cf0d9c16e438382d60b561be837906f61e0c16a43398a1e0ce21c0c37d06f21a641b384ae86e30ddc2d88673066603fc73d88632502)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x940044491834a26fa247c0bf02423eda244c26b091d0ba662080bf0c220fb415984890f760ba4804447f8c2611fa247ce4513a911fe2ef845d20ba18dc17682e91f31117e53091d514990f1672283c48883026c150443da3aa2bb2219cf8106722f8a217cf8117c510b60a78ea88833101c7c0841398360ce619c8246880f47545864403865a4322200c46508b630721e9cb0f23aa2d621e2c25f15d90f0e7c7900b13ed0eae34d8a7e87471a6c1688f8287373e94106438d81ae3bb21c0c6790b290df6831831886f70b348b643798c3a02f2008d1a5002240321bbc61d088643f21a4c52b19150c467628fe285ab003c242423d88be458a111cf8f07fd078e28d846b0e1907068d28107201a052c1e480a9033902961a084f5072642ac2c486dc804b00940d680a5038225240d580248383029401281c10a2e269c28a896f03c6264461e88af06b20d220f1c0a5004a070428b89a70a2a25bc94089a10d3213743de8fe883830294012816906221eec26e89a1014a00940b4842d04ca23ba026c343009a088c0f18468831705040c540838106062e80680af815202bc00341898afa15ec2b1417b830e0bec8eb40bd8406066a012c025031205ec05e818b034e070461e91d705f6061c0d8850906ee0dec49e83c511fa3e84871809b047a0e6c49b423d88b624da0e0c50906ee0dec0d88895078e228c1e2888d21c63e8444f809b0929062e0c5896b0382242c1e289810a1240bc16a85468383062c4b5872b130214241bb837b06f2110c29b87e90f5e1f1420181c104790de60d8894285ab026c22088cc8317069c45486c721c6242c1e284331301013602691370f96158a05ec2d502f60624012837706fa02f44cd91a522ba03fc4c08505031502f61bd80bd01fe04540888107034e0de461e813d0792239422881a086f30ddc1be88bb1146141424887c50fd214dc22d838c817b0ddc1be837b234a254461e90390e9e22ec2818529013605ac4bd87870f5a02f216ac1b102f70094052837906f6264416a8949034a22bc8eb91db06ca02fc0bd88ee86731c4c41c90f885ab02940c480251322029461e88af02d60f1c4c183770672269c8d2905f01fe24441c09281134219f419987c31f16468416a4339814a30f4457816b06710e06052837706fa0dec4c184010b3d0ce61e3833913050d2605292810ac2268216ac26111dd08f61bb837d0a1e12420f1cd050ac5070604d8a5a8313062442b802510de029443981a7187a21020c4c0a5036221ca0bdc61d21f21ef421e402585aa009405288730a0a21a4284887f02f6215c2838863250221e4232837d06f21a6425787d30f560f0c26b885c82f70eac012c38102f60624012915d08010096052896f03c614ac052837706f60f1c81c9017130603fc0e0809b0f9200943d9845d080e26842ec8418838302941bb837d01fe0454248898283130e040bd8189234a0ddc1be80ff022a10044b3818b89221f1411e4189870205ec1bb837b08b6141c806809b073505ee0c481c1069205ec247837706f606c449b845b0a6e3e343f488c50f5e0cfc392840282f70d240e08189091e02944b780a5129205ec4c1852503160e8c2f2902f11a10e8e1bb837b0a664ada0c5c0a50136028c0c5833f11a10d260e08189091e02941bb837b0e9e026c1d1896f0692111c2014349814a0f1c1a48982874707043a783c70312123c1d1848f082611441e981a7113d0f4e81c84e706f20dec1b8835f1f2a048405f83d288271d3c04d837706f612521d1c09b06ee0df41bc837b12ce116c20187ad0f9a1e1c258816b02420e8a0e0c189091e0ddc1bd80ff022a044c21781c1013611fc2098967092b116c1cd441388fe123c1bb837d09221f143f484130a6e116c482447f814a260c4b78447004910be0898115014a10bc08a811308fe03fc2478495036224f224ac37706fa1244243c7c50fd2459a0e0c113022a06240e0847f92ce0f1448241c18226045405281c1085f121c4c141c1a02e139c08a845b0382069c94288a283830d7c2174189814a0ddc1be837912f6269c22d850708fe03fc08a898d092200943e1809b01461f3446e84b1067e04840d881a7031225440e088ba88ff02944d384950e9e11fa24ac0a5134e141c22d837706fa0de41bd809b08061eb43e684b1024206c40d3895106e222ea247c0a50a12144c4b74401814a10044c1850d12dd121e1e2891088830ddc1bd855086931ec43e3834888331bcc8c744018a0a141c4b34381870210641e3840108fe100428482d488670f1c052837706f2061c0c2854705fa0bec0549093033a001c0ca807300ce1bf47808dc3082a03b4795441988021064294843311463e040c288cb036224f481c9017020e02a40ce83c923aa23a2219c40108321104284852906ee0df41bc837b21c606140d883c511fa10cc446444191762634220847f83622542220c1850a0a14a41bb837d06f20dec219d039202e03fc0548491033a11443e190270f7202fc21b4419834e100605289a7014a438c48883c513060f1c0f143c986ca053c0ca43c58a1e104a1c0c3c9078e14a47de91a501fe100416a8575070214141a9835707891006052837706f2260c488867d05aa0b742518332879302940f1858b0832141416a43c59246228c0b988e88757129c1e443a386e2228a1cdc39b0a6d) (ReplayFast.packedGroup 6 0xce45ab4403815a001a1e2c029034e06c40d68a8d17ea284c2328403167209040e083c515da2f8c41c86110bc63fc21e2c1730789106605185e30441100630a90d6878b3ea45d443a38c2a0aca1bdc69b17510cae34d8bca85d306ac2484249836206ac51b424186ca082419f840703c60f240a7819d23f63e520f1c133020e1642014c02905d22c44124824106f6078c55b832b033e28ea195cab702d61bdc8db8265066a2e6c5ad8129045a0c941018355179a187439a41e3849209041bd86f700520ba4588822906be44240f184d51476469c5e6851518522e6c57d82730e661064195816924450dee0148bf706f6069455b437b80520ba4588831f049210048848bcd068e46dc1bd8b9a848309240148c35048228ec1e29109179a114c92e85bd09b2302a120c029186a09241748b11048208a455b8adf04c22d6a120c02905d22c4412491b7173630d45fb81a5156e44245e68347059a0902124c3a3049200a41748b1123aa10661328b5a874700a461983a300520ba45888c33186a47545ad84650492069c55b8575183e0c4430885e3179a0d4c80342e984ce0ba21e2c19f156d0ba60148bf705d20f140d581a51476004c55b43c580522fdc5ad83c5080306ac51d43c59f020ce460f42e9805230cc1748f81074706b451d424980520922174c029049209740148c1f06722d6a124cc3303622fda0dbc54f1ca900a60148261049100a61748029049206dc1d181e304d6067c22f43a385d200a41d183c501aa035c116805b08a60f4e71f85411c990e8e01482e90492310488480bf08020f4c26c84d50746208c4148f8b0ed21c4420c8b4f0aa22d0433b841c8833481400f8ae087473dfc7e58b04836f0ba412483a3036e09ac0cf84f8836f00a412486f705d205dc1af826b09aa469c05c8515036e182470e43a385d210641e283a308ba067c5514419849210645ac8c1d101e099c5874419805209241af85e72212100430284dd00a6154490885328803099c12443c5833e2ad21d1c32f033e29848588aa285d30924130802904920ba41e283a313d226fc06190f90c3a20d40cd8f8f05da3f8c26a8a2e87470f1c8db8e7b036e182406a822d074611ac720816101da36121e2c22903c6310488489e9147202fc502920510721db400f826713a90ba6014824905d20f142b089e8878b00a412483c7236e18248db83c7036e03541168e510dee0e8e06b805b1c910e062de8cac85d308a4513848905d228e2124c3c503560f14014824907020e8c2488f810802098c2d54401834a162a1d1c3230a5e0d948848f9503320d34065819d030a0e8a1c0c381069a12448db8553205e10bc2004381864644241a6838107470e8c5024381a21246dc26a842f07010f1601483c514261064220c19f151910668848ba91bb620d47c78f7f09aa2faa1e2c3c5005209248db8f8116ee2bb4194844104c62fd21e2c24917c60f145098e4504962bb412f8bf4878b2f8c014824908320f145fa45ab834a2ad22c5d1851499154e0d28aa31c8a2932220c5e11f0e3e2405f82a9151910668db8b770652147c28985df153e20ac3d98e45198e1104576424b865e145c2ef824b153d092620c81ab08320c8c014834d0aa627a42489109140a0b4412445618672289a2a9d1b70aa6158481781a508bd15861a684010a1e06945554401834a10022a9d1b7069a14bc88485530702143c2178b4f1f0247545824381836e3f5c1c082d116d1154e0c385470a4b0bec80a442f8a1e144c609441980522ce420c8a1309aa2fac4588f7e88332ce4201d1d5067210bc5764383896a1364238414d8c22100a014c14d06d2098401441b78cf219dc5c7414d829a14940db81a5156506de292814d08320e0c1a681ab146e097c5868e451836438c0c28b97036e33ac61381870a8e0bf405490930ac106de8718b97059a06dc5e4452583620532219c3c909de041c7ea414d829a10662928433035628dc20c8b568a4b06c42194407867e3032200c38114e50c4619a8524829b2fcc28481a7035a2a345098451029a2bb47228be3030a438c5bb900b057220b45d487bf0276464c1e48beb04f6424a0a6ca8d029a40bc2c58b76805310cc0148b570622101a1e1cfcb21b61fd2188c26b000900a60d381ad005227a42a989bf04d60d7c4f4850914721be42bb91a7078620d2014c1a7078e10040148a61149a2aac19682031fc613e441590190ec6026c3fa826d156900a620083c7062214a480c818521c640e40548107033a02bc813807108a200a45a78295164100a6284835700520b7c162869519b900a68ea802886230cd41e383110a4b3ed429291dc86230c44580845b00510c4619683110bca203c5a7910f16590c466098311177500a6582802915c1167e173925a8b3702bc80c459585ce080221ec45b0bbe31b2200cf8104d6100423986f901ae016c7aa4433967210cc21e458b852a2faa219cbf3035a284c2198b388aeb14a480c8185207202a40838561833a0f222a9d1d513a908b606280c714c10896112822d0631154634d92da8a671a6c5dd452589ce34da28ac515014602844ea45159602027c51344f994c22a8c4078a4c89db119487744dd8bbe178458044b1822202b43a743d18d864122009c51f00250b5616a872e804b00941e841db804a076a251c0250e0d125601286748013)) (q (ReplayFast.packedGroup 6 0x75619f8f7a838317bc0c0856283272ca41678b1a830743645be867716e905fe232845b17cd057e8e3831512963bda0a0c34d06ae491a07cc0a7080501663d285630bea1c02010c30723de0162008c021002214d4133873a8043008412e81a70362050419f81871f0200445488a8b1512119407c8a93234a403482f80ff013629ac33e85050a6a1c048c9918f0fd217648cf414184be008207cc4590a0e19dc2ef913d20ed03de33e80ce804303dc01091ed02260b8c2418fa1014e001c0a0808102cd00860d380f71f0200441e380f90692008452e8aa1154e05160af857680430f1c0d3845b0a0e008455782d714bd008622d81a7028a05fc52a80210aed05fe283845b234a03fc33e91930fd21f1424c838902f7134417c41458672299207ccf8101ee0f1c7cf81a7002203e45338aa908b614dc3f38f8b0aee09ac55e40f981ee0f1c0d38f81002203e45378aa1052a11941358aa681f303dc1e381a70022116c19c8a5f052a295207bc011034e3e040d88a8906722962008c1710a62478c07b833f1f0203e41b282091f2a06640658011028a02b48f681830542012c27582390632097c214827e81f330f407c415586a62e0a04cc0a7013213a415040f9a3b602fc8eb830501ee05ec8f18531036214d407c921305ca3e040aa82cb036205fc34d8ddb106e20ec38887bf0326436435d419396e62dd4098c45b232503e607c853504d204c20bfcba5174e2d8c5d7845b052904c67c0870102aa18240bf819321b204c20c9cb29175a2e9423f8bae82ff2dcc5bd8b7d08fe2c6a0aac1710a5640348c787a503aa17ec87d40f9867e05fa07bc267036206b48f189ff1bb620ec3df80f704d2285a07bc1ad036211948c984cb1421022e01480250dea03e40458261085d022e07c8025006606b44ea91d504c227a2019c02504da00a40aa87a5004a14ac8d58583078e3ef434791e1202e08dc19b91a5020e00cc0c981c11f7e45bc0578fff09b2058c0b085c906ea08041ae8071045a016c07b808a838300a40aa8c5483270f1c19b8129032602c20aac02504c200940e082df06b600a4295901702963ef407c81550de61bd48d28107006605bc19b86c1063a02bc0038091063209c41cd816b034e30c45cb8b57161a0c94108439b956a2934530923f15450c76040813f03c20afc1628201009f09f402741c181f200a401286f30dea14ac7de83c7006609840e042e99aa6024418c8251852609fc2b1854f0b1907060c98c31172e2d5c5598b0d08622f220c9c1a7156a47e4555815f88ca008207cc267004903de0768d828117016c06b8e3e806700a42958025066e0d7c81c814b03c600cc0ab83c88067022c0128229005214ac1af90390066405c02d80d701ee005404780a9238211cc0a980f881ef00a42958025202e052c7de80f702aa022c1af903901ae016c19b81e3030e08a4019819d000e409c039807100ce136c0b1805482ab45fc11b856280ab0eb410083e307ba34ec7838e871e4a3afc6e48055000503de01280290d8214ac1af903902960cdc0f181871f7a405c0b780a718aa067407b902706e648240af807123c2106c337922481f338fc0708dc881ef001c07b80f92382082425e408b805214ac012903906be0cdc94086f319160ad4031c37502aa409a019c45108a630c2012c193004a0ba42208a12804b064c0e08029234a403404d831d07361bc46898899231e1e94045808f012217648f38025034a2934551915d1556143466387b70ece46d41318a60804b1bc48c785eb0be217641a187a502962264853900d013605bc28e86c1151a2f8c0b58447018a0fb48db915d17d6143466387ad0e721ee421c84370b2e478434782510066198c11992650c2e0d84897806306f611f471a80251c4d0e6e18e819303820e6c0d28ab5149a46dc7f38a72873700a48d280ff032607045fa8a8d236e45745bb8beb0cfa0d641cd8453018a184491391772052176441a83eb09be138c8c787c50a82125c1c390e487370c740c98a8d06b22bb45f185e3244d0c760148193038245ec1cd81a5156a46dc539831d05a63f921cdc0291f0207048bd819317ea2a345f1845d1945064e01481c10a3a14bc1e7839b2212064c378846d0a86135423580b90a2a1a9c27f83c5035625a470f43c58d4e2f8c5ec8beb06f60e246fd419383820e6c88484d9078a06ac51c8a05032628721e2c1c109b244245fa8ba917b2064e229819287370704014900d078a02a41cd86f11a250e6e01481c1079e0e6a1e2c02903820f3c10683c504dd0f3e0e0802922f60f3c8848413035628e4502845309b2064c50e4413a21245ec5fa8ba908a613640c98bd8879f00a40e08f81201a029c9048c55234a14bc0b8851d0d821b4c3fb810707e6419c280915d09090f168bd91a5056a055c7db42498cfa1afa106c3650419070601483c5079e2fcc0d282491566104c7c081c1085f122458644138052417c8d28107068605bc0a5900d0d82104c5ab8365048205cc21780b688bf40841eb400980121d621e7c3c50052069c1e781b1035a2a34509845f1f02070457691d51671117e0148343234a041c82f900d0a561b045f18339167209041b281731aa610be0488319083646621e2c029078a2fcc61881a504922acc2178b0d08be0704244d1d516ad117e60d84ed232110be7c082411836) (ReplayFast.packedGroup 6 0x191680e91648abf0cb42af85368c87206491a460d8c1a464a0f4c1e9058111a65d7846917d118ee30882b08c1b4a0c31d415186760b940a8802b21190546172833b04ea1e2c0a891950c1a001a31fc4db0112059a318c5090a16276a26ec677142105460ba84dc825f43941e2812e803b3e84871801d24c60542317c6a70b15188694085fa8c333d9c79984ad1d1917062e085c5004d0f9619883e48c2f2abc30d8a4a89233e2c24844eb8e1e186a0a2c1ad0289113e2848616888b142c28289bc885314242828ab0828b05144de4231889e2a42112c2310353015422281a908da438c1e381a714ba297c22d928514c200447c68a42835f3ef4275811302de0b8c198835b04ea089484641a9888a015430c81a9035e26cc39590e314be10a452e4619834e2962222c055088a069c533446d834e10da222c1a720be10de0d689b287b3142c28289e6846301540d38a54845714242828b5482b3332c628405580aa06c4118822b036201541188b1b02b23e0458e845b078e2c7c61e83d9164105660d8805504620564115c1ad13b905660d8805504622c6c61e8b21078e2c7c2828abf0d3210dc0ac8b27065a16ac7f1812110520dc43e3844482b30cd461e835f25021bcc295822b1a6e496c81286a70cae409c0ac81e6886f06c402a8231163630f45908699078e2c7c5928465074108c6317861904ce06b41af91a7187a022c118843713ca271c22d86991f1a11b44f786f313d918663178b3508b6141c30c80d916520b6c05686208c3306b430c89e08c5f18bc1af91a70a6a48540d686308c3f4a9430f4631a5020d7c8d38c3d0116438c4f684650d3211b428289e709ae278c2de8ff88c5f438c310c1ad13c1167e283845b09d9087623283d880ab087402a81b104ce167a258c621107502662588099033a409a2cfc59f035a27ca2cfcf8106722dca188c9c913f605344fe40558c5e18fc318821d06be05c429a83350b3e1be436091a50a56012c0a5900d06e6015418882e880ab0d7c22880d7066a078c1e38c3d0a6a02a4057819d02a6409c038807309b6187402a4631843a06b431846418a9640c231fc26d0c5d18ce1ab837e8c6347544e4462f843a06c4316d1d5159d18a633b89f482a7054c313d171204d187e04a800686f71a641bd421d836206b430f821c8c431efc3da8f850a6d187e1af91a7187a022c18bd15310761efc22883170a6d08c61af8fbd09ce41aa10ec6270c42189c29a861f0022284c8a9883b0f7e08c42fd821d142108c6509915310761efc50c85090461189e82f90e31f820d5c30c8011004a114434c8cdc8c33044c63884e71f6a417c87186191f41188e07680e51bca43cc72946199f8211442fc91db004a186429b46218672283a30fd1d5139918663f387e91f163e3c628843188622e9230bc60721f1183e33991808c1703fc1bf460790761efc118460385a21312300cf8115a90cae34c832a898b1a7426245ff8ce617322fdc33d0d0e49dc3f045f98da242d22fbc6fd24c117d662889ca815b044c7d08c71015a029c273819d032e49f40b345ef8cf21aec40a88170f9a3e3c774428f84e60c943c785ef0ee60a3a2f8c127103a4a9a2f7c78d0f1e191c7c7925081fb0bf407e45eb801e002c0a845dd99a23bca15fc307061a0b8415f45d788f644cc8b2438b84060e2a0fdc325040607ea240c69b06a60ddc41a8e8e8577080c34c838a84f70bf415d410b84f6042c240432786b246ca05ec611017904060808715064d012e1a1852b152a012a2e8d16520b63e422e6c6991e6a454a2e3d1e1223516fe1f6917883f718740fd422b82de40348ae905f0686463c3d2822b07a217c434740c986ae03222dac34d10490c9e1939290822f042408b80068b6714ac7de915d231e3efc3d245af824216ae34c8fcf203a3f8a2c4c3ed0c3a16222cec35906fd165e33c85918652046a2c6c69923723f3a2c5c6991eb51626286869908f63ab4377448f817e071a176c3891bf90ade1689205107a1e4441c876d106e1de434d907905da0bac90d848f056d160e8ac8831216515d68be8699106e1c4420e45618d4e3d4a222c67708f6466a064c61307da1114064902885ff0bfc1078d52879b11ec1e645538146178c3af4235904e08d41d245518b7a1ae2299c09b074913fe34e856689f3113c20944ed8c22017a274c39f17451376107847c87af0f5c384446d8c2211b202cc67300b112f612f89e089531a7c81a449994f6473c3f342f58fce1fa47c587b907da18447f48f9d086a12a417a8782892f1a841d0449198a2454c52b44898fd214da241c5850b124a2a0eec1dd040111f61b0908a8887110c209446d99961b9a234c44301b111062f18f5c86ef0d5c73c431d865e0c72143d1771365076e1ab837683170d4c608406180c2076a09bc137031509661ad825882070a1c08143fb863e0fea0edc59d03b50d061a085f50dc5023619e808d0dbd10e62278a16886f142c28389e488632ebc8368adc885f49bc4f644298b5a407c098441386ae187466586ec80970744025804708d10f961ad83e4831306242e444038512395a1f1c6b30d6a3d5a1e7c67d15610f1627391108737153c800431d865227ea105c54b20d10266105809885af03140638a5885431194636427f85a2282a138c5090a16286211bc50b0a0a2842116c0431d39))) (q (q (ReplayFast.packedGroup 6 0x9ba05bc1ad01820d7c05b801b005a14d4228826100aa0fc4065813b23ba0b7c36890d1071e161c29084d7022211d40b38421000607bc88184031d8239a476f81031d11032e4e591d513bd030605b801b094e00b429a82a10e021a6408b813b1f6a477408580cd08a20f241c8813109ae11d485681ed1eb619a44c940b7835a02dc01680c106be0434065413187224abc1e240cb819609cc01684a7054a030429a86f90d4e46a411b869d063627bc52089db1aea0842086c0b7005a098406040cb805a0c42060c2b9054102de152801b02e200b429a86c1016e19cc060835f066e04341f891a90da60e3c6d191c10266032c20d92070339032e1af800d0722032c684410d805a02dc33982610181032e19b84d702ba11d48ff86d30789030615086a1061e314205bc4a7054a1a9c00d802d0a6a032c02a80b7019a0d7c19b90270d420fc4060854921a2074408681118a42135c24f84fa821b14d426b847508a239ac001828d1ead033693a8438816f032c02a82a5094e1a9c09080b706be0cdc2a480c103a21a840ab853509ae11d4228815d0006100c7ab40c18a42003408c839101823422065c5210a6a0d940888199032a13bc06680cb021a12941c8814f21260bf436f82610e0104460908261016f02dc15040cf95d21c2459a40b7859e09cc0c5401b803605cc107801b022205cc05b8ac7169239145aa40b782e6033c0b8802d0d8246940a5900d056a0d0c08380b723ba02440be835f026105f600d811102e605f4107c33923aa2bfa0bec1b1166d05ce0be80cf030a044402a801b08a205cc80c80a9033a409c05f820f16aa08ac469417d819e0614088801b201a02a40ce817d006630f40b9c1b102e505f60d8845102e64a0481380bf02fa083e87c861d096105f65a986990c2212c43734173966e475457541118036033c01680fd02e63e7c0be83a10036033c07e802d02e63e7c641803308a21a6406c8537178e1f9c09d842f1f1604448c5837117e105f656a8b871c8a2e520b9c0fd06ca05c436091a50a5605cc1a181071aa6083c098c3190836094200dc0cf02fa113c02a8433003600cc61e91e30a6a1bf4016860908d2443433f882d1ade1efc0d88131062d11a628281b108d110ce067817d056a476c01991a501fe10cc227c0cf190612020bec0cf01fa01540be8493187a06c42274493819e120600d8032889f114428282950887104c59f417d819e03f402a81850a0a00b48d2900d068603fc08380a9015e067422180330a6230f48ed91e300e619f4137922b251a131c23c845102fa124a221d1a501fe03f4219c05508a210b6282821c81fb061407e8133085a067207ec3650792066408381e309de03f210ec21d0a6d09463d285630caa0942217cfb5027610ca138d0bf166e110c5f0421d9d4a33b20acc67d04e1055662889fe819f033c10e8649035a28940ac8155146609948ea89e6843b06b40678a25036210bc00d8439187a00a40458a2708b60cdc10e4439939a47544f04431a3aa27ba217c0cf017214d4641801b08a20094045851504ca19ea1ecc357052d0c5e5d28ae909022cd2067c0cf0a1614140ac8c3d145e098418b83d8819f06b4067815902aa28cc9408a35005a27d41d0c45111a505562328c3d09da28ba067c0cf02aa4a0461e801b005105560678c3d02aa022c0148a39066e119410ec12901b228120aac0cf043a114409d82df23ba30f4016853502aa0b3636892a5023e18fa0aac2df0276477412782c50d2a0e82067c01b004a05548eb82fb23c600b41508117019e0ae615c827e819f48ac33980ce82ab006c0128c8302a90a860d889f284ff06c450c4271859e4a9a11bc2cf09fd040613982cf020106a687c831f069a0b347d7415582aa10e420989e082ab01541a68155237e20f20aad0f9085d00b601685070a0a142c2848503050214d47de81a702aa06a402a89bb138a26f492f86210bb20a844e14155805a140c7de81b10a0e142c11b8a252176283c92f855904ca17645018155145508de11b8261005a140c7de81b104e108de01685031f7a06c4130823684e314d42fd827083bf14dc3f48f8f01b210c20acc1ad03622842046c159022d00b60168281011a098c02a408d889e077c82f872b0119077e140844f239a0154934844f0502473402a836523ae009422781170c0e314208bc1b1214500b6227826f089e14d4380802d1f7a438c273811706ca475c7da845108e61a9c7ad81b106f5045e016872b20be113c046c1a708a206c45498a470abe2a2a016c44f239a49a422791cd06ca475c35380250a6a1c04172802d0d323bd404684d708a211d47ad408d892e06b413f8a18805b113c8e6836523ae1a9c01285350e0208ec19e87e1022e162c34c84db02ae056c1d68e771bca00b429386e10bda02342c781df10223b222c5c44f004a14d422884730b15045e172836523ae065406580cd022e18fa24bc6c7005217d432c81ad1466104422884968cb3186c595882c8c9306b44e9444f8c920a04130844f0351192617182810a6a192482f865900aa496492d46598c92069c82f828104c206a427c826d1579192e23284ec843b08740d6841108a20362324c64b0c9119360d689bc8c970a0413091d5035119261718331050219241af805523ae47fc0458e130beb181c0d685f48c93069c323c1ad1361) (ReplayFast.packedGroup 6 0x42c10ac2670035017e30985771072203402f823d21a611120edc69903cd04d61e382df058a171c904410b8216285c232801b00220094276850724e6283a085d1a501fe40340d38535003640bc82f81071f02004407c817f006604d410780d708e6040c070810b0c3a076a085c0811b91040e29a847301ae05fc85f810b020614dc27c87e7166a076c69d85be826b006c00881351511083e120801a84130d5c8d280ff068614ac0c381310a0a006c00883410c1e00ca015c24104120cfc0b7825d14d6044c16d908d005611f20f2c25d0035077e12f801a83bb114459f8295166d076e3088b3c83af09f42e041d1a3c600a20e3c69912d106ee0638a5e832b119422d8aa68317195c7214173834e06c452c4151a06e08540398194828b06740cb413f89c610d209bc61d0c222992085cb3d03b62f9a081cb3703b62f8207bc17d20f50366089815081830894591408d8c220862016c6c30465006e0d3808d005a0f1c00d8647034e006c046802d078e47541308436805b00b4060801b034e292a060c1a701b2006c0168a5108ca006c04691930fce3e2c2bb8261148500b606c808d0182006c01680f7034e29c42148aaf15620c9423285e11f26185408140f7834e03dc04691a5020e4034016804b0182006c538832504c2297c1018aaf08ca0d5c2bb86130aa620e4550876d101a02bc12186390102074c2db859481ef030400d81a70c99030606080d984da0232060c1a7011a03dc06080d90a0a006c0168137065a042c41687bf028a05cc09f807b052a03fc22d90390a522a9a0b9c01b026e00b41968505021620b43df814508ca0a520a2c50515fa29da09bc0c1005a023407b80d900362af453c826114ce080c09b813f89a200a209bc32508ca1414216853701fe1fa481c90210a52106455440c1811a09b406c808d003600b407b91a501fe0304282813709a200cc23d8ced0d321f0c7c587cd20c210ac2574137885a045e2688032818303040d38a76818311940d391930fce3e2c13080c081ef006c0be81a7003602340d68261028a26ca06cc01b05f2069c046826d005a0364230808d0316006c08b83350a6a1be4094829501ed045e2308a7914ee16f427540d9834e0234136808d0316469407f802d00961184282801b027e14dc3f480d90f8a33b401940d98a0a469407f900d0136045c09b867d0fd61c4406c4137954e05cc1308a5c81b34694083900d08c202bc09b80d905ce098404081bb045e078410082c50b4606220ddc173083a295c34a9160827f469407f900d0136045c08384610a0a29dc53785bd02e60364057860d0a6e089453485d90fd6079416f813f0ac61c4416286730d2a10720c5c01b05f2062c0d681a7003600b44e281bb1369062e0c5801b05f1062e046801b03161bcc94080b9038e06b40d390a505da26ea0e3d2810de6120c1c9418b811a006c0d381ad0a0a270c0b98261136505f60d3929282f70cb48368fe3170d05ce1b682f881ef2ac407b8a848207098452f40b7859e2ffa046c1b10036040c00d81b1016e047c04681d7029d02de04681b1016e403400d915d234a03fc0a7802d02e604c407f809b022e05ea0b9c131029e00940d381558a0e29ac2438cec829f069c544414d8cfa0b3c2f841358a0e29ac5468a911516116410e4131834e2a2a08fc1a7152504661688b6e822f141c22a838909121ebc3e282ac82231f1c1fb87da821b0b840ee408d803602340d88103834e291a046c1a7003606c404691d504c62962046c1a7003606c4548808d029a2a4a046c01b0362023454882d70205023605b900d234a041c05781b100364574545850501fe00b45488a6b0a6a023433e87e90fd61f143888fd1004a05ec33e85bd04921adc16582cf0d2a35e40fa410b805a186c36686170cfe29da081c0bd14b103360b384d7023d032e09a810a818329dc2bb8224816f006c8e6408d846214da00dc01b06be023461e808b00520cdc8d4401b803602342658024811b006c04683c722ba02dc2a39263030e0bf417d8451018204ec95591c0818306c47e081de816f006c046818705fa424c2a382fb022a0f1c8ae818501fa02a4057819d00aa06540338167059602dc34c856703622bca05bc0cd23aa06c459f82371651023622881ad011a030405b801b005a27444e485070196043446989da819706c44e6408d835a030405b801b011a032c08690bb11a6040a086c4a70a461bcc19b91ab0252195c317408d8182006c0d88a0f0a0e023429b91dd0fce02fc3dc81c709ae2832060c1ad018202dc228802d139206c44e6928113b618c446940c1835a114406080b7019602ec940810384ca10c2065c26500a90306228802d018202ec00d80b7035a14840d8827f0be6135c85680cb02763ed408584f108720f2408c8391084e00fc066c2e102cd032e0468155106e406c1cf82dc818306b415040b7803614d405b80c122ba0f1c30286ff08e6032c06681b115e1033630280cb019a116c7a781b10bca2ff2066c1b117cd032e2328f4f0362032c57485df15e5032e2328f4f0bc611947a781b10bc22fa2060c1ad016e114429a84730172006c0608a2b0a0e036429b84110fce135c8ee87b9091e2882060c0c10b3e2742060c0cb0182475413089e4819706c450789cd142e03062f180a30c2238242548e0a816f006c05b83c701fa)) (q (ReplayFast.packedGroup 6 0x2406f8a59078e39ec05e8a5e81bf0024054800701be0f1c73d80ff023e040c0038e7b01fe0f1c1ac807b158e45647f683fe8207040c003411f8b3a2d4a081cf81078e0ca4091812d1691037e00480a9000e09bc8178103166d002605480070012037c1e38e7b01fe04c408f8e7b01fe0f1c003857700f620d41118a4a823f39ec07f83c7000e047c098c633155d047e7c080071cf603fc1e3832906ae42bc1bf8aa081bf002405480071522044406f8a468223147c19f902f1ef602f454540098152047c1e380c3000e0024088812305762c22088c007001239ec08383a5013604c40578051022104c673d80ff078e030c0b5832900f6184c857819b15fe0bdc1084009878e0ca47c080090246305c096c679024b144c08d4123817a39ea004c14700a20e9404d84d90011047e054800704de0d5428f833f205e3dec07f811f06fe2fba08fcf81205e040c94e8be08207147c19f8f7b017b03fc03d40a98022001c043c6c70009001e93a800681071854063845308020e8c31b82450c72081c21d85b90ad617a4032880503b1001e043826d010e0f1c05e808301de001c5b08b5514ce19f42ba84d9168d001e1ab8087017a020c0778529207203fc80c809b1f020f1c0038abd1562040c5294007818605ac1ab8087017a020c07781850a5240e408390190152001c028809b1f0245f441a8837107220ec3bc876d0e7e049c9328121022208bc58b835b05be0bc438441118012119c06a80d7217903be29490390dea2d948b780d502c203ba085c6a125b503be25386a703b5020e0088087017a3e040418c3715762d7c56f8b14810700440c285292072041c80c80a9000e3e041e38281009603bc5ae8a6316a21a6433e814d22fa15d4597883716860b7c388808303c2483c35b40ef80220d5c2949039020e03fc80c809b1f020f1c0778aad1572293c081c5770cfa0a5c19288350b9a138422f821081df030c06783570d3219f414b917d09be0d9c41a8837073a1f1438883330d6e0e1c1d885b705f2020c1fa83e8817b021c1e380bd1cf603fc077810316aa299c1938b4c8207021c05e80ef1cf603fc1e3835702062aa48d98ab08207021c05e80ef078e0cd406181030252042c30e87c104aa2f02085cc2f025a2f1a081c0c3010e02f40778e7b020e0e9428f83c7066a05bc1338d531a6e024c0818c2f161648fc60c41038502182425386990cfa393c64f86711d2d03be37a8c550b6502f60088087017a308c61b8abb16be184c22e8359200e099c92b40bd80220f1c8d280ff017a2d2c531832716a102f600891a501fe0d5c05e8aa523662ab205ed1a501fe030c1338011019e042c61080bd1605033e0088c2b017a2c1a043c0871f020a9c06780db15262cfc57980c30575036e3788898819f004404382a71f022a3c5fd8b3b15de05ac1ac8343201a48ac04d917d0ce6173441a80c9a0420f5a043c087019e2a4c59f8be9019240bc9198af2819f457480691a501b6026c07f80cf22f61bc415a87a5231e03bc5448a592466291a077c5d905ae040c14084a723c2446c0774103966a016459b40ef81de0aec57440ef81de48cc57540ef82d611ec286869919da38d4088818a819f00448d280ff151e2f941938bec810f021c5498b3f019240bc13740c997d209545f84087a2ba40348d280ff020e026c06d811f02d60d6407781030186468430988351076066c39f82f70322049404380a70192033a08fca8915162964085c50d07b1021e1ac80ef0206030c8d08613001220ec0cd83ad010e1cfc0dc820501aa035c6c181911c66048c01884a282072cd48d98b368013030c30987c1001103be5f391b317dd002606183592342184c41c883b03360be4391876d101a1cfc0dc820508c603bc1228639032201f48788123001102ee5e8805f8186174202cc47b088e14341cc405580222f9459d8bed15de111c1f6850d064a080c3b2402b802202c200dc0590b9900460d881ad003600ac12e802b0216015422880110a12047a008c01b04ba006c13581a708da1b1c00d8011005205f4232805e80ab042c081820f00aa114405d41038056079400d8f810056042c0d3810304d60652081c1a700363e0481786c7002200a4284810315420a5429b8a6f0fce06bc2484103834e006c817810314be10f41358aae8207006c3638011250a00a2015c10303be1144085802b0a1214d408f873a80571b1c00d8011005214248178f8102e60904098814f034e116c015417380363e0481786c702e6015422881dd052a0ce45f0417380363e040d38a89067205ca0aac3f90d91040e08586c70036004401485090206192c50b411f91a60152081c6c7003600440148509205e3e040d3817f02060904098802b852a14dc01584988207006c7c0902f0d8e0044014811f00aa040c06381dc823f069c5488a89253a05ca085c10b003609ac00d810b023e12f422881a109be104a08fc155003609ac00d8f81205e3e7c08f8be9041e116c2214155a34a03fc0d3801b205e417c7c08349002200cc104824115120554098420980360044019902f06923e048d280ff04120154228842d04e1082610481728217042c10c82151431086600d902f1f0200447cf80330432079422885370fce08747c590f916c1087629b84f905ea2d3210cc01b1f0240bc7cf8bfd023e083c27c8b3e8217) (q (ReplayFast.packedGroup 6 0xb445b3407f80c6001c00d80512212147c8db81410121018e03180070036014488491b700fe02345b7868d0505023600d91b7016209ba03fc007003646dc7c0807f06722e3203fc01b028e014429787ff014e47bc1858017205e3e04253851f236e05bc0e0807e80c7004400d80512212001c0c691b702ee05045be8b6322ba02c40d98b7516f61d0c9028613100220dc41c901b0eda1c4c8dd81211f6e02fc86b8207244e023415985bb0bd1014600d91b7000e01440568063013102b628f91b714d60d54048c62d067e40bc7bd860b16e9014600d800700a2024400d91b7000e02660d291d51489024600d800700c73e048db81a5067229ba028d1b714d62df4061869900a20e2c5674051a36e45745ba8a6b06aa05ac7c0858916e500b68ec86cc803b004455d81a50121006e00880070036030482f8fa11f7a1cac5af84e716a200745318fb5165e180c9228b3a803b004482f8b5f0e562d4433b8fbd0a06438c5a58fa1013605ac0d28b3b003a2cbc2e885d722ca03943e792311f1e055200ec2e30e56417c089833b04ea42341ad866b03d1006e00d801d00221b1c05e401d894e001c00e80990d4e032400d86c70dfa00b487180510646018c05d808680c7438c0568063059616d2016c01116d60a145bc83230b69006e0088007003a026425383570192006c016905f017b09b4002402d8022031c016401b8022129c003801d01321a9c06480910036417c5e886fd01770b441728ef4803700440488b6b173e0a142da831f00362b5a04cc01123ba3ed405f84e71f7a1a641ab802d8c3a1bbc41c876d0e26435c1238b8915ad00760088007013200b41e380bd05c6044c05d86c7094e0014135801d0c7d02f600880bd172100b605d8111005e00b205dc011023e02f482f80bb15750266003811b0d8e026419a92150251026600880070236037c19d811305b60a7484680f90ce6001c06f83570a1e026486e91068133001c89880988237046c19a81290246417c90a41238022046c19a8129078e0d5c2538a75173e2e4434c915901861bcc41b8839173a406c3b686131f9e007c122812115ae074c09a41118022044208fc01102360f1c5c8905f1859046e04880090022069482f8aba8223037c19d80f981ea06940c38aac81eb004473740df802200245bc40bd80222dac02f8a74813300445778b79040619dc7e2409180222fec82f8b78805f00440d28a811f861312016c011151e017c5d5400980223632003c099005a0024003822900e2045493a8b36805b00bc048802c805f129c003802d00124424114802f0d8e0a043538699013201c408a860903062e9c5758d6b03f502660038009005a02f4038c51f0a5e20cc2928f7a805f001c01680090a3e08a4884852f0d8e0a0419f8147205e101c7bd8015027205140388073005e02461948682805f129c353860903061a647638e911e7613640b184e905563bc2004c011005e002493a8b3a80130044017802d078e2d440048ac901222cbc350850f0cfe0b3c3214091802200bc1e38b51005a001c09d80bd06e100260038281094e09ac00440638022018a043c011177a203c571402fa4ea00bc136805180220142017c011010e00b6003802d045200bc0489275167d0246003802d04524424017828122ba02c493a8281166e2ca40c98b3d0cfa1ae42de84d9166500b6008802f000e2d7c8ae8b5110d62cec04886f3005902460088007005e2d7c8ae8b5110d62cec34c8281094e002494f80d700961b9c04c8837165e1c440ac402fa4ea00bc003822922120a0434c8141012202c4063861d0dde20e43b6871321ae21d45798f8117d102c628f852f02de4574806814b0de245ec25a87a51532463a048c007005e44241148699094e1a9c14080a9054e0242054c6fb09aa18240c18f788123001c114826f234a041c806915d0a3e1b04253852f050205bc0e080a700ff0fcc28084850cda4822031c3391779014691c80111f020142017d275005d0156008895c805f001c031802e805b0a040b7852b0686457480688991a22344c3d2918f013602448f085d901ea00b41af805480c70044031826d17f5018e008807f00c64a0491c4063a34a03fc8ae83430a5634dc1ab80a906be1bcc03140a980222fb48d98be480ff00442958f811916014619c8be4805f0044003818d0502129c0bb80b123960ff40028701068646948ae900d03c64a7c06b80090096026435380c903663abc3a2871d0152166c02881531bbe00bc26d83ad00fd02a680683430a5605bc1744099a01a457409d91dd05be1d4c85c8627056a052410082bf07de075c26d4009802202c48e5800501ae4a7c1a181e3029640348d287011f02029c07c809908e606740a98071026a1a9c0648ddf01da3d4a003d27501be02a419a80090dee04a406a83c7000e1b1c14084a70c121a9c088811b037619e434c8e4e8237001c06f81230151044605480df00120f1c14080070d8e182406a80c50cf21bdc72840df81be296408891d5148d044600380df022202a206fc0a909aa037c08d8b3715ee2baa08dc0070207143c2cb40df800e3e0481780df17c2144c2cb40df800e143c81782810d8e060c2c840a9801209b405440c9802247d2054c01116762a3c1aa816b000e0ca433c9159023620d42878bed0a8e40bc04d8aef01921732004c0070152) (ReplayFast.packedGroup 6 0x2cec0d589ea815b004450381ab175502a6008840480db01b41d440138022099c009408d80220c82042c011042d01fe008834e80f717cc0df83c50ab6357203cc011184648cc5af407383060694038c07114e219dc53c40718cf20f3a026c0070066133c00440198bc62a22004c00903fe00240038033009a00642658011005618246688de30022334430480ed0cba3d62026c00922ba029c02687a523c201e40c4404d801201342b1864f0e01013600480a722ba478432d8188803349c4004c04d02ca001c01984cb00220064053804d059600240238007006618246688de31eca01c48f191d7068a039c0768e1d1eb2026478e83bf011a2f6a038c2cb05c2378c7b2807107820efc0738f591e3a026470e405980222bbc9278bfa809b001c01984cb0022029c02680190012001c019860919a201fc7b2828500b2050c042807302c212fc79e83b507623d6478e80991f9901ce008807f00a20a12026c011003200240038033099601cc8f1804c80e7004466886091bc6017c070826301aa3942026c28500fd006637e8009a34a058c8d28161008e00243d2918f0bb245748f08673014e0134806809b234a03fc015889924c611bc819807300320162039c01106022f6c57c8761170100268ae80a7009a46940838047201a0d0c00380330012478c8ed813d0e020ad42f9922b015e4a34039865f025d00268d28161001101460f782c48013001c0198047234a041c053915d002202a4380804d009640341008263001202bc7d3807b03c20142004d00d068614ac360816f1aa6024c082807b06020b4c00440a980221c0457782632459029e003811680e300445ed8af91702303c5da834b00e1026620a8416811b004457c8b81181e01c45da407f802218242ee407b80222be454d8af7168501660088bdb05a62e02028c285060100160088004808f099c023404f800e133c0194047800e00cc2678011002709a44ae40078026001c017826506ba469c82f91b70df100be00991b7000e08ec253804f00a200bc8718fa106ca3ef406c84e71f2a42d4879811d008e015431580c90d4e1bf43118f5b1e3e3794758846f0af20eb432e824f1ece15bc764402f802201440278013236e0a04003801d21c61cac06c802f034a03d45f28aef03ea19dc3228c48805f0044547802f155901460278013236e001c12f805e809f417c009c00704c201ec0288007002603f402c80b100b201440098f81000e03f403d915d201a036c025807f148a0c7c7b482d1009e29a203fc1a500b301440098f81000e03f403d8a6b00b21a345be835922b220d47c78fe309aa2dd202cc07b000e004c07e8a6b00a23e048ae900d01b6012c5ba8699100e20dc80d9165009e2d8a009c07b00a2004c02c807f0d1a06940468699231620d47c78fe309aa05ec56a408d94f2442408c8f6880ff001c028807b041a45748d280ff09b202a202cc01300f601fc03d8013159e2dcc051800700a20234106915d0de229ac5ba918f0bb20162046c07b00a2001c04c80a7015a1bec04680b189aa069453c81bd14e102b603d8051000e08348ae91a501fe02a2053c013013201ec0288007015a08348ae91a501fe029a056c68d16fa2dcc5bd838116e1004e04c807b00a2147c0038013067e40bc7bd80ff014e02a60d28a6f14e229b41a683890a1a160a053cb7314d62dc45ba83890a1a0d642c1409989b2014203fcb7d16e63914567407b80fe001c131807a811b03f41c1407ba4ea01ec34c84a70d4e014400380a9041a457404c8a8b011a29ea04cc0b722ba2e9c117867d0aea13645d1407ba4ea014426a80990d8e182437d81830652442428f80ad014e2a445458a470d3201ec2878fe30bc2190c07f882b253620cc3b1821e814f029c0818bee814f442405340ad86520cfc7c08f7b01fe01ec545812517c1026693a805109aa026405680b117f902b604c8051221202ec0568a928177026402880bb17e202b6056900c81770144884867d014d02c68068051015b012c027c007094e1e2c17080ad015e02048ca8d79009e0432056c0070f160d0c36083610a3e129c0b782ff1aa616cc1e88093090a3a5a053c5751219026612d8006811b0b3c33e911480a3014403fc261000d01c6194836b1fae138414740638bca028c1fd906c80bf1c0c01540518022001c131895c8037004455d81a517f5001e003801b236e014402f8229078e39ec52a8b1f01fe0d64031837f164d018e00d91b7000e014402f83c7163e08a452a8b65163203142e8405f800e006c8db80511636017c59381a514aa01c40de8b1e80bf014400d91b7000e2c6c1a6915d163e017c8848b1905a216d404682ef1f0246bc58e405f800e006c8db80511636069452a40518036001c028805f1cf603fc1e38229236e018c1ab915906fe20ec5388b670e7e030c7c840639cf603fc1e38335045246dc09486f706ae45641bf883914e22e4c3b680c308fe007c3008b8680bf001c00d805100c60f1c11491b700fe29e45b7805f172901fe253801b00a2001c03186a70d3239ec413807f0122036c15a865702c2079a048c01b0b62209c1e38229236e03bc7df407f803608d40284063866a08a48db82a516ca04a453c86f706b21a644038ba110721db4389880d0105014600d91b7000e0144884806300fe0244038c11500e1024619181bd1ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac51540c181de0b8c198819f154e1c2c8ff8c3d02421bd460e8c250b1a135460b409b81364562058c47b0ac9024628e821a80ef02c408d80c313b201dc26484d313aa273c04885bd0182070c1a689cc80ef274c06189d9016201dc4d8811b221213644e589cf059e19f42a840c3816201dc4d8811b2212135426789cb13a6275413686a1229e2732060c0771362046c3858121016213244ea84a101221a642f789da816303044ed811b01622754264810a816302c44e680c113b6046c0de80fc8183068405889cd069a272408d8077136214bc0b8851d0de227643088f9d1072203406083650552066405f8453244e45ac22485d9139e0fac26680c28217274c287810a8183271c0d080b1139a0d344e4811b00ee26c429786c1067a1bc44ec82b713960d8c8f18cbd018233e47ca41a1816227344e4811b00ee26c488484d51396274c168869b231620d441b8f8f0e2216b44ed851d067a1b7c339914c821702c44e6834d00ee26c40de867713aa3f5c16891e3139502c608d80771362272405889d50e16048434c810b13960f9437b89d91fd220dc0d0901b1f9e274a0d0c11b0a3201dc4d880b113aa1c2c0908331188214bc41b901b096611e40d084d3000106860b88cbd0a0209342ea8cf88217046c03b89b10162275434c870b0242314441b901b1f9e03f626a89d2816301dc61e89b0812301dc4d8811b059e44244e5407780ee06944e6407784da27641ac811b09b2273c04880768137356c8dd40918d3202c203bc4cf13a900e6096819f0235009e1368027000a09b4013826100560dbc07c8267007206ec03b843f0022035c23a84730a4e0fc461e808901fa1a648308839101a18dc2ec8f171b4642e48ee86a71c9603846ef407784c2009c136826700560dbc01c81bb034201dc07c801101ae114c7058da3202a42e429880fd23ba1a642b0403981f2066c01c801101aa035c65b40778136027c8068102807311d403f809109a203f2013c26103a2009c25088270dea0cdc0ee812914ae0d4c25d402783a200e41308a670a5e0d7c80a803903a20984533835f04da099c0ee807702160fc428d852f0e1605c40ed8425084206dc0ef83e7004e126a0edc1bb03b6150406b86111c35042e1af8b4d0c0a178c08541d1807209840e8819f13de001c267802883a3077441385d90fbd01de01c81dd04ce09b41308acd0dea035c30884a100ee0354726403984c2099c0f1826d03ba07a44e380390c22035c0cf8a430e1614bc1af90151c36056c0738de08073098413381e303ba114c0f489c70a2e0cbc363826d06de0dcc12580d7158a18447c985d903a216dc2de8ac30a82134c8618d3d0072078452141d18c22114c7fc82b124ba1a6452181d1158107a6130826703c6077413681bb00ee035406b84530c220f4a0f2c6110c6a41820f1c26103ba0cb42f0861108a63e1c9138ff30c6e02fc1798809101631047c59021050e14cc110410b8a5e30f47da85e70052042c02941e18a361c2c29790151a120fc4210848b036e077c2c284b9004e14020efc54b24910776133826d04c207745b081df094229920eecacb03ba29940efc19f13da001c2678b5883bb1b1c29781bb06be40548f789ed013e3ed461e8b3100521a8426c8b45206e179c25541db93de027c56641d79d7639f42568ec8838327442f08a2c837f27642208a2a83030a4c0c0837c830b06b43028184837730f4019418588e6061420f41b981ce38220d9c677025d069e063838a8067001c019419186e600aa0c2c453088e03ba043c0fb0366069c16881a5015a004c82f814f000e438c0c28033010e320c0c841b381f606cc00481ab05a604420d9c27501f60b2c02a81ab03621cec09d91dd0eb602fc134810306f2046a0d8c275000e044c19d872b20be00cc846866b02860b140f5816681f703ec09ac01301ea475409140fb84c60152021c3e100861cba061c6c122aa497c07d40c18d820cf465e83630a5e05c428e82750aba15542e985d50d46455492f80fb05b20b0a05ec135018229dc05e8ba1018612845bd40c386d206ac02689fa817b030453b8135018627ec05e81ab16f502f609a80c114ee030c18e80bd172630f438585af1731030e11480b68183030c060401180224a7a0d7c0110f0906b60089256834f004414241a180222b220cdc01114c506560088b5e83270044611419180222cba0c5c011140d06260088bb4830f00445d5418580222f420c1c011180505fe0088aac82fb00445f6417b802230220bbc011146d05ce0088bf282c700446184159802230ca0aac0111381054e0088aa4829f0044540414d802229d20a5c011157105260088bfa828f00445f2414580222f6a0a0c01117f104fe0088ad6827b00445bc413580222e72098c01115c504be0088b14825b0044527412580222c0a091c01115dd047e0088b12823b0044583411b8022275a08cc0111429045e0088a1e822b00445144111802227e2083c0111461040e00889ea81fb00445ab40f980222d7207ac011167503be0088c2081cb00445e740df80222aea06dc011181d03660088af8818700445ce8007099e2e62060c19f13f502f600884d5173900e635a86b3007102c6308839f089602c205dc01117f6067c50c80b78a3e3ef402640b18dde20dc41c901b0e2604fc25740278d861b1401340af8022) (ReplayFast.packedGroup 6 0x41c02c826d0042039405c802f010e115c2378dee80b3007c083862b05960b6c1718009005e02840318058820f008407280b90c0a06b423b81a91c11040e2de80208203478481940fd873e008204ac087012903de3638008819f071c0d5837a812b03242fb407f87d203f40104039a00a187a00fc33d0d8200e400f82db06c632f48ee813b012a40140f480d2803f007c01386c701f1007e3638009024e01fc36380090c5600ac04580c90d4e18ac2bb8839101a1db441b901b0c260b8c009823b22d6008404484d701ee033c00f8245237604c4155838c81ef02fc07081e7209a377a01cd05f0e76052c01c407fa0be03dc080807f0e76475401c41018d8e30f48f180f9824e002207bc23b1906009c39d40db8712008206cd017009902d601391d5025900b608180b500ed00860108115005a13540a2402d8042045406d8bdd01b22f6408f8a87026a03e45eb8511028a442407b810116e2041c5ef832f0059041e010811517ae03645ec847b028a047c543852f026a03e428881690a3a0cf43788fbb0a8640945ea85a1087e17641a840db8042045406c8bd9028a047c543852f026a03e45eb851102d2442407b835318a204041e68835106e20e45b883eb1f1e406c3b68f7f23762f7c090851d0e4e3edc172827706ca02fc5998613003e091457382ab0bfe071206cc021022a133c0a2402d8cee00b2010c021187a0be2010c159028e008407b8273059e056417c84a10e160f2c014402185f20564010813501f20d7c250870b09aa469c014812116fe16345c2402180421bd40ac402184da041c07b82f9187a00a401080db0e1604846288837203646ec26a8c0680430be461e8029020e03dc09a80f9065e145c06c870b02420d4c016858d0282057c01084d52281057e26a8af480430b8c19886730e1604cc1af8c410a5e30f40b88001039e06740108097063214fc26a8276828304d407c91590b1a20d47c78fcb09aa301206cc13501f230f408380f7010a03642e7817a81b3099c06c41078282051c083817a82b3099c06c814ba3aa009a083c14704ce009c34c8106828f442417c4135826a045405b81448283478c17c413583760be208ac1ab022a03e2092c36900a904561b4804d20be0da408a81178e56013208ac2f9022a03dc8f1910901b605ec0de8182822b0d34168811701b606ac07c81150e563ef414f8182822f045c0d580f8822f46dc08ac3690099041e0d380d881f30be408b910901ee041c511851d022a133c50e869d09422834168834701f229f418d8ee2822b045c0838a230942283488480f705a20d1c29786f102be320c1b28a1d033216d409082eb2055041e08f89b9020e283408b870b0242045450e910901ee1a64628883720363f3c26a8a1a823f063417c411585f2041c61e8a0c820f045c2678a1d022e0be42978fb501ee1b1c7e382d101f3045c17c852f1f6a16d407bc18901ee2e8c17c870b037604845008c3d176612845dc832f09aa16ac5d840f786d206ac50080b7031100e61338038815b0464056818a815f1a6c0c340ad864645b2050c0ad0245006e08381ab02f9002600d80850012098c05040ad835601da050c0a104d24a0405680af0d3607840d580c5a3aa01da051c0c5018e066a004c08500360024050826d0e75028613681a08013006c0048084805f051c0d58114801309b40178281014206ac0e88008814300bc136828100f30134056869b04c60782017c26d04d2021c03c905f05ca00bc05680b9028e028409a869b19061a9c6fa4079809a02a2017c1ab010e09a482f82e500ee045405c80a3088e37da00dc01b04da021200dc01b025e03dc0a481a5011a037c871824103260ce40ca401b803603dc046802f21c60564641807881ef013404640e58142028c09240bd8406009a042c0bd02c6001c07280270109039605e8163000e06c404240bd817a03e4641814b034a009c0a040bd81ca30f405e800481cb017c0f5905f010902f60a5816b0322039434d8807106a03dc82f8047017a0ddc08f4191832207ac01381b1a3aa099c08f4191832206c413a819101ee021432881a303a61a548a1802683d701340424191832201520f4c30d04ad078e11d802683c303d406382690716048a0b9c05f09ce05240f4811903c205cc39d8fb5030e021c34e81eb02fa14840f141eb8cee2a5a0f0c1e903d614840a3873b190607820f5c119029205f47bf88231f161cec8f18ddb030d07a6294805f03c7051c02c825f03c30ce407a41df8d320eaa0eec67d1469076e2a792ba83a3320c93a802482a7051c0d281528147028c04f81148387166466641a988ae118c06040a18142028c03b41a1a0be01320afc9e3056e2882004c0090222040c0c5805504d206a403b41278c56015208dc3d51ef9042e17d90de81fb03f40af831507090416082905881df04ac93380ee81fb057c07e83bd075e36ea07ecdaf076e3be2077c7cb072a3ec42c940c3a2f213f2060c0fd01de030c05e91b7018228aa07ec0ef018602f48db80fc818703bc0858369016e030a085c0ef099e03bc5f3811b177e2d946129109154e30740858a2b1cf60f1c07f859d182d042e0778be702362efc5b28c252212042c553411b983a09cc0938aa7059e046a093c1270ef61f548b28c17078e067c515411b81de0f2c385410b8db2307207ecbe70187)) (q (ReplayFast.packedGroup 6 0x1f601c8172808b067c05a403b8006400a008c4cf0072050c0b9826704da009c05a808508ea08ec09380d50022035c0c740319b8613540188f2b01be05dc79990f7009203a4702403189aa370c027803b08d600c4780809901ce3812018c53d09aa008401880451e663b5c00190030b923cfc2ab85a71d76449c3aa874901ce38140fc8c991d3e008c88b8fad1e79011601081fd1e6500ee26a807d1e56370c027803b1dae03840738e391c0a07f40bd8f3300423c0201dc04f09aa01f47958dc301c2039c71c8e0502f600ec84f80b91e023a7c0228213004239940b68f330e8e19740f886251d76449c00190031e7d01f66e180df00fa05da04bc47b018501f640f8f32807300e41b1807d0376478c065813b05be477404b808500560014045801f04c2004406b86d108a602a423a8151031102a604480cc813f0de409f409784da01f607d80390356045c0094039807201f402a403986c605c47da82df23ba13cc04b82750662096493481cd0071025e0dd91e323ba0b7c09d802704760b3203ec26d003701f4026801b009a004c0d580a904d2048c04f8afb0e661da400981ab04d2048c131921f01e901f60b9814f002606ac172807d06c6068c934813b23e21a5407a81d3228501f6131814f002606ac057406583220652030c51b0915017600185c880af049c09a80c0800707c4001403d83163722001c581032601f400181fd0afe15ec2be85c30b8a152c02b8edb1e0a3d2c75e803d222e1d1c3128061074e0a8c71e8ffd00b901860c9807d0af6015c2bf85c503fe065202bc5c31ffa16040c9807d000607f42bf857d0b8a152c2b48057074e0a8c89180ad00c2019402e8e2b1c7e311c71040659d663b04622816280bb01746e48edd224e31147a940618eaa1d240e480651dbe3acc76e8e2b1cfe172c11f8061188a3b82032c2891b96038472040578b02064c0fe857f0afa171402b87550e9207fc04b405783fa064c2bf85c503fe019402b808e80cb066c6cd405780ca36e47928057224e16640ec817f21da0a940ce8e8480cb01943f28e23212a0a940bf86a90986363c07b8e80833b130c35441638d623b0a04bc003015a01dc88b808f9d9a3b4c07b8da480fb01f404b808f03fe07c46cf80e11c51025e2e185c508ea15040ff85c5012e152c151807d03e23aec07b8d9e812f01f42bf808f03e23ada047c5c30b8a43a203ec5c30b8a11d42a0807c80df146c0378097011e109a03ec54b0b8a058c15185c31d3215f40fe85810afe01f40ce81ff1b5237846db8d971b8600f488b87470c4a13920cec1ff1bc501f603e819d1e3a03dc79e419d80ae06747688e9b1e02445c3a38625212a388c78f82a50735067602b80f71e723b5c74f8599222e44643a341638b8a170c74c857b0afa07f42c0857f0ad207fc0ce80e11bc2378c6ee8db702c6365a0cecd891c5e38dc72880f70d6238e46228e5282c700f40b14195832a3c120cdceb501ee3ae20c5c18b1e0d065679180f71b8d064e2e2802e8323064407281071b61064677d811f1b79063e71f818f1d0d062e07b811f1e49062607e8f2482fb1a647b3401995222a3400c81e482ef05dc07281071b6d05de6e1811f1e0101de03b8f271b9603dc78441419e82047c6e84119822a00846e3411183ba27f207ccdc100423bfa062cddd1e6e03dc78c4019948e006454840bf9e623c4c07b8dd2815b000c92a803d1b5901de03b8efd020e36ca03bc11f02f9017e0df80770bc60702016c1f104f1004e016801300ed00b60628119042602b40c580f90222007c02f873b23ba02fc131802c81f3031408c80ad031649d40bb91e3018a050408c40ad818a0a9407c80c502320b440628119068e0a9405641879db23b340778ed2818b009c13380c4830b03f47904169813e080c1e14087810e06940b441839b6a03946e0417f9e163ca407b8dcc82fb36fc0728dca82f7012420a909e82e71cec0a7c047009a001e8718006828f051c0a7415f858e057a0b5c83918a105a60d589c282c706d42cc805d0b961d542ed84950e5901be06a80d300de1c2a0afc57305890566005872e82ab15fc2a24147833e051a031c1ab00c5054e03181a51375053e50881a5137902ee0cf81a509ba02ea0a6c0ff01de3c220a3c1ab1515051600f805e815f02bc0f04141834a0552010c3bf004101f603e8020826b115c010412788c6008208fc3bd004104561dd802082270ee40104107876e008207fc3b5004103de1d9802081df0ec401040e5875e008206fc3c10041036619e80ee81630d34058405987ba016205ecc7501b1026e1a6809a80bb01740e140438afe010a048c091003d02860508e3b01c23712050c0ed1afd008e81280230db502360458025235600a2043ca17033e2a42031ca89033e283a004c14d029e018c133812d064a385400440638e021bf431580f68013053c0a682cf04e61dc4411800909c206bc80580df009a0d0c29583c71ef605fc07f928e8013208c0a7814d153a00243638fd91fc61bf40aa83c702fd0026004862b0e02099c05e812c80b3135440f402f889a008200ec29b0041001e003826d003e0012003c02f000e044c638801f050205cc0d2801d02a604b40438062800f007c00380291f42476c64185f8805f0164050801f00b20234722802e80b309b402c80b9003e02240c24059803e) (q (ReplayFast.packedGroup 6 0x46c07e8f2a8083027c13680250066006c051802b010a015408d808300f600bc02080910ce6018c0a383ed01fa143406d8d1f012d0106042802b0036028c02a807b0b52027c08d816504da00940ad80410d4e01260ff80ce8083046c04280510092171c02040499fba07cc13d80e88083003451f80768053027c014869900f2023404f80290022006c051801f00821a9c13680b5028e03f401780b11e4e02ec33b8a92808301e4013811d003a43dc32d86530092010200fc01b013e04f400f408d803601e4046826d013e028c7d6911b21ce009c0128699023a00747d8808f0106196c02a408f8d7a079a046c01b014601e40138085011701ec02a40758812004a032c137033e18447b8406180c21af41ca40618d7a426c06887cb00c1007600e8f471ba6041c79840538246023a00fd27b0e82007a01ac08b00fd008608e804f01ed00360c3800d01ca045476a400d9d9e03fc7654007801a00d40108065000e43dc0248075005e06e2003c08d012a001c029408d80ea008400680ed1e4501d6010800d00ca00d46de8dc71bba05542158dd68083357402a4035801a008401a8dbd1b8e03fc6e84035806a037c0838f2c806b3d040898f22801b0084020803500ea03d40068045082a027c04680fd01ce37fa007c079001b0114053809f01460e4c1ca854f0a9a003400783f3090a004a03ac021018a00d407383db009e385a029c0fd011900d60278ddc804300d40298075009e3774010804f1ebd01d6029803502320502029c5a500a6196c02e4053a4f602b42d282a32076010406e8053096e015402e80530016004c134840c80a700e401382ae806b04f401a8f0f0b4a01d408f80351e1e16941518e3100a6038c7824075806a04b4787809f24f5014e01a8db11ba215fc93d903b001601d201ac1251b6204b40878007025636542b884c11b2212fc02984b7015a31ac020840f1af63e9c01a8d9d05221d543a481c905021abc6ec82270201043e098849d021e3762092c13d0249043e622810e827b027c0518131818640dc2a58158825b028c04f856c802f40dc87380172085049606f8f05009e3c6207ac0f51e1e36c40898efa81eb03d401080ef1b7901ae1ef806a8247048c07f81151cb1048e73180e51cb903e607c80ef022636d200ec01d1b82037c794411f80f2017207bcf1f1e7e03dc6f2411d82fe060c08f81071dfd031602780c481eb3cb407b8dd08117013c04540d58b4a0172045c08b1e663c040108dc28117022c07781131b6d001607e80048027004c280408b9baa03dc78a40198caa0064027809f0146056c8558057011604c405190ab02b61e0427b8122819f1a6409d40198caa0062054c0cf1e363d8c08a8f5680ef01dc054811501ca3cba054cefd01fe3c42047c0f51ccd01de7a2814d1e4d0066092804f00ae04b400c80a90af6400c349805d04161b4c06a817f00ee1ac40fe808e81ab3a7412d86d0815301fc05190aa803304b402b81250152013c2ec822d03fe04f430282b500fa03541298199023a018c043809f237a18ec00c413d845a049409681ff02c2015c026804f03aa096c06ac0d50196027c05a80cf0d4e04ee7948f4701de3c2a096c057024a013c04f80a3011642ac096813180fe15ec801869902fd04b604f808b006602a40cb8057024a013c0ff812f00fa04b4302412f822e0612096c09f011600cc054819704ce015c08b8717010d0496622804f013e022c1cb8f7d24f6048e34c801e823b01f405b81178206021a07dc577100e462c52c40f59cc203bc72d40b38c22021a049c0b30172024c07a4031804e05d47ef400580620012030c061000901be037800480b3016400240f5a09e0012074d169000903862508004816f02dc00240cd8bce0012065c70b000903262d88004818f310400240c3a4160012060cb65000902f64138004816b442400240af9f6e0012056c52d000902a629d8004814f14e400240a389aa001204fc4cf0009025628c8004810b1bc400240838a5e001203ec6f5000901e6235800480ab150c002404f8a820012026c53f0009011629e80048073147c002402b8a3a0012013c51b0009007e00f80271b9a04546e940278042047c7a3401f9e2636d406f8f0a803b03fc0898dcc80371364002401383960012008c04f000900267418f13095a3be2003c4c9000b001c002801b09960024172801f02e600e404a4009801201f403c8004801306ac0268012800f09b4002c055000a012c009803904ce0112002c00500aa0984013802b06e60044009800705020214363835701ae18440cf8009187a1a9c0648eed21f220e43b68713101a0b3c0414007813e051404f80a30056021413380070026067c0138169025a00e461e8131011605ac389809f04ce001c009819f004e028c0428169025a00ac61e808b0d8e029c411863d018e185400e84d703660472053c09f04ce001c009819f004e028c0428169025a00e4098802b187a473c04540a3813e049400f814904ce009c8ea812e813f049409e8267029604fa008c02b00221c02025c04f0095004600886f880970044136800480230044136804f005500460088027047606ec06a401183c61bd43798085003e14ac3608335037605bc051861101ae011c0258e25078e00cc05e802706e60dbc8d2809f1c5a0a247248181014e0042031c06302a5) (ReplayFast.packedGroup 5 0x28c004803500ba3a6401685a71f5a005400b804f011a01947a84035806a013c0204035807e00d4173804b03c6002404680d700ca3d0c3598edc808300f4051804b00660f9400a860903c6002406b80651ee900fe01e803305ce012c0f1801b0146027c004871f0076076c3bb808d00ca00fc02783e5002a3dd201fcf431dba1ad47a8403d8096027c01f809f0d4e00d602581e30012023406b80651ea6013c7bb40338096078c00d809f00120304070803f006600d401e403380fa0b9c19b83750612030404f86a7006602f4064802b0036028c004805d0aae15542d291e104ce07e40ff80f101b20a6408e8109090a004a01ec04b01c201f40f18009007900fe0e3819f03bd00f606b80651ec100d603e80e1006a1a9c06b80651eed00d6081832a803f007c00e400f807a003c08e4013814e102c009403385fa47f2014c0b50d4d005e1ad82c105fa04a200ac071033e044433c8628801f1a6402d400d801a383c6be400d81d6039c6e640098012003403c8029010a00fa006c0090036028c04f800d04da009400a8017072a0e4c20b800b0d32076c00e8c7d001d005e00d8034802b027c01280330036028c96280c3027a40dc3a081ed002e155400a80af0d320fcc0318147003e036c05380451a2e004a010c0f9017d0036136809f004a1a6400d927b00b2002401980a300421a9c05a802f00c6051c07e80db001a013c77b40218036008201fc0090036028c013808b0051003601f80628013027c004811b014601e403580a7009e09b4012815b0066006c006819900c6051c01fc0db01fa3c02006c09f0012046c051807900d60114027816504da00940b0803300360c1417d803f0d4e076c05a800d204a19ac3bb8063028e01cc06d80fd1df900fe17d800901460114027816502c20034812865d05f60c140fb82990c1226ba006c65700130234020816504da058404f80330036028c00482c70d4e076c05a907f001900260048051013e0594136802501461a64770803f2206010c03b403f8036027c13680250d3200cc08d813b0c9e108c134803f01250026020809f02ca09b4012801b01460024029804900da02747d686991dc201de1f18f468093028c035809f004a006c02440538012028c0358041013e059413681610066006c16386a703b602d4006c77703fe014c0068077028e1ad42468f02801309b404f80330036002435380b500f50026051801b013e01040b2826d004a056c019808f0d3201ac0ff809101fe039400440919dfe0454798408f80d601b40af809d1f5a02a409a806301d602bc3828df080a30144046c01b005d01ee09a806280a3006c04f826d004a)))) (q (q (ReplayFast.packedGroup 4 0x1c04f80250036003c34c801e802b00a400a400f82b6003a00ac007016e027c0128009022e005408d81ed014100460278007013e00940028007004a002405b81170e8205f2007c01b013e3df4007804f0022001c01280b703fe005a008c0830f2a001c004826f0032020c05780670f2a034c05580830f2a001c00480190332003c00885fd0df50066057808303320bec00c8039008e34da00cc0830f2a02bc0cc800f011200643828011800e002413781f70215003e008800f01061e52007c01b013e3df40074017800e002400ac02f025d004604f811b02ca0584051809f0102022400380250022063405a86a70d3239dc77a8e931e7e03cc0ff861901de204c78f81d70c8241fa008c09f0112003e003802501fa001c0088009022e009434c8f3f00763cca003c1e30036028c04f8009002a032c063835f027204cc0ad80cd000e013c0268001002e015c06b86d103da0e540074017810605c41f88501097204142a7855700ba1b44397807e800f0024051801b03c60054065835f018e020c0b8803305ce0dd41338303000e009c1f885010da212e42a781b70e5e01ba003c009002a0d7c17382670066028c00d80cb02b61814003804b00be469c01b80b900ae18240ab84711cda28f40bc828b1c19005601f803d00660b9c02581e30036) (ReplayFast.packedGroup 3 0xd84034400d800e027c01286990146006c004804f002e00ec890800f0019005e004801b01aa00ec003809f004a003c34c811c802b001c00486fb000b006c003809f004a00540078004802b004400d92c48023006c004801100763a6404f8007016e009434c801502e202cc6b24015800e027c012869900360024008805d0aae0354001803b001e028c00a8045009e029c23880f705aa01d200ac007013e009434c801b0012004406a803b001e047439481fd02cd0046003809f002a0094053800f0036004405a80af0f2a066434c86a703da0bec18380210036028c003800902560af404c823904dd005600d809f002a)) (q (ReplayFast.packedGroup 2 0x406c41b917d01f648bc4db825b021a02840938d57228d000600580a7002a006c004805d0aae00ac00180a3001a008c00884b90b4e3a64003800108e213d4018801302e20c241898fdb0591002e006801b001201742d3803b1d320054015801102ba028c04f8007002e015405290f7010609bc00585eb00c2) (q (ReplayFast.packedGroup 1 0x940008005009e1a6400180b50d4e4b1400e4003800e027c0128015000a0024051801b001e0044000804f0d32055c8d28121010e051c08b809b2376) (ReplayFast.packedGroup 0 0x22003c00d809f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31190 : (runProg 6 (evenMask 217) (s31190,get4 s31190 0) p31190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h63 h64 h72 h76 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31190 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1039 84),Z5128,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1945,Z5759,Z1945,Z1945⟩,⟨Z2782,Z7006,Z2782,Z2782⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z4184,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1307,Z5253,Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z6052,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2979,Z7354,Z2979,Z2979⟩⟩,⟨⟨Z478,Z4432,Z478,Z478⟩,⟨(R u93 Z1487 93),Z5475,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z6528,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7740 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z714,Z4651,Z714,Z714⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5612,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z6743,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1119 u24 24),Z5153,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1972,Z5807,Z1972,Z1972⟩,⟨(R Z2835 u127 127),Z7060,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u8 Z262 8),Z4226,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1358,Z5278,Z1358,Z1358⟩,⟨(R u108 Z2178 108),(R Z6168 u64 64),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3018 63),Z7540,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z512,Z4472,Z512,Z512⟩,⟨(R u29 Z1503 29),Z5515,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),Z6572,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3359,Z7770,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z780 16),Z4695,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1789,Z5648,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6829,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4123,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1169 u24 24),Z5188,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z2031 39),Z5958,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u88 Z2870 88),Z7149,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u8 Z302 8),Z4318,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1408,Z5419,Z1408,Z1408⟩,⟨(R u108 Z2224 108),Z6288,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7609,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z547 76),Z4530,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1535 93),Z5545,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2478 108),Z6620,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3467,Z7803,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5068,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z5678,Z1837,Z1837⟩,⟨(R u84 Z2664 84),Z6854,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4154,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5229,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u8 Z2048 8),Z5998,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2887,Z7257,Z2887,Z2887⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4375,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5448,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u45 Z2301 45),Z6416,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3208,Z7710,Z3208,Z3208⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4575,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u93 Z1590 93),Z5582,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R Z6688 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3530,(R Z7839 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u84 Z970 84),Z5104,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1860,Z5718,Z1860,Z1860⟩,⟨Z2749,(R Z6880 u64 64),Z2749,Z2749⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z5134,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1951,Z5774,Z1951,Z1951⟩,⟨Z2786,Z7011,Z2786,Z2786⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4200,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1322,Z5259,Z1322,Z1322⟩,⟨Z2145,Z6082,Z2145,Z2145⟩,⟨(R Z2993 u124 124),Z7374,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z488 76),Z4444,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1491 93),Z5490,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z6538,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3325,Z7745,Z3325,Z3325⟩⟩,⟨⟨(R Z721 u80 80),Z4659,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1723,Z5620,Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R Z6747 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z1127,Z5160,Z1127,Z1127⟩,⟨Z1976,Z5841,Z1976,Z1976⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7106 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z282,Z4231,Z282,Z282⟩,⟨Z1365,Z5283,Z1365,Z1365⟩,⟨Z2203,Z6204,Z2203,Z2203⟩,⟨(R Z3049 u124 124),Z7544,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z533 u12 12),Z4496,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1507 29),Z5521,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z6584,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3413,Z7774,Z3413,Z3413⟩⟩,⟨⟨(R u16 Z787 16),Z4704,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1815,Z5657,Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R Z6838 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1173 u24 24),Z5212,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z2035 39),Z5966,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2874,Z7167,Z2874,Z2874⟩⟩,⟨⟨(R u39 Z320 39),Z4336,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1412,Z5426,Z1412,Z1412⟩,⟨(R u108 Z2269 108),Z6368,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7632 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z555,Z4535,Z555,Z555⟩,⟨(R u29 Z1555 29),Z5552,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z6654,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,(R Z7807 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z907 u20 20),Z5089,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u108 Z1846 108),Z5693,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2675 u124 124),Z6859,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4163,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5235,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2068,Z6010,Z2068,Z2068⟩,⟨(R Z2916 u61 61),Z7269,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u8 Z366 8),Z4395,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1468 29),Z5455,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z6436,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7726 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4596,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,Z5592,Z1606,Z1606⟩,⟨Z2522,(R Z6700 u64 64),Z2522,Z2522⟩,⟨Z3536,Z7844,Z3536,Z3536⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z5109,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1867,Z5723,Z1867,Z1867⟩,⟨Z2759,Z6915,Z2759,Z2759⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,Z5141,Z1091,Z1091⟩,⟨Z1960,Z5784,Z1960,Z1960⟩,⟨(R u63 (R u39 Z2795 39) 63),(R Z7015 u64 64),(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4207,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,Z5264,Z1330,Z1330⟩,⟨(R Z2158 u44 44),Z6128,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2997,Z7395,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z496 76),Z4451,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1495 93),Z5497,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z6550,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3333,Z7756,Z3333,Z3333⟩⟩,⟨⟨(R Z750 u47 47),Z4675,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1756,Z5633,Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z6774,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1134 88),Z5173,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u39 Z1989 39),Z5853,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2846,Z7132,Z2846,Z2846⟩⟩,⟨⟨Z293,Z4236,Z293,Z293⟩,⟨Z1377,Z5296,Z1377,Z1377⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6230 u64 64),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u60 Z3056 60),(R Z7566 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z537 u12 12),Z4514,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1527 93),Z5528,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),(R Z6598 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3427,Z7785,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5058,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1821,Z5665,Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z6843,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3674⟩⟩,⟨⟨⟨Z88,Z4142,Z88,Z88⟩,⟨(R u88 Z1181 88),Z5218,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5978,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2878,(R Z7171 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4351,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u60 Z1420 60),Z5433,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6382,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R Z3183 u61 61),(R Z7696 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z564,Z4547,Z564,Z564⟩,⟨(R u29 Z1565 29),Z5567,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),(R Z6672 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,Z7812,Z3496,Z3496⟩⟩,⟨⟨Z934,Z5093,Z934,Z934⟩,⟨Z1850,Z5700,Z1850,Z1850⟩,⟨(R u113 Z2713 113),Z6869,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4170,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,Z5240,Z1254,Z1254⟩,⟨(R (R Z2079 u72 72) u103 103),Z6018,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2933 113),(R Z7289 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z406,Z4404,Z406,Z406⟩,⟨(R u29 Z1473 29),Z5460,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6496,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3304,Z7730,Z3304,Z3304⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4604,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u88 Z1647 88),Z5598,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2526 49),(R Z6706 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3563,(R Z7848 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z5115,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u109 Z1906 109),Z5736,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,Z6986,Z2771,Z2771⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z5146,Z1114,Z1114⟩,⟨Z1966,Z5800,Z1966,Z1966⟩,⟨(R u63 Z2802 63),Z7032,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z244,Z4214,Z244,Z244⟩,⟨Z1354,Z5271,Z1354,Z1354⟩,⟨(R Z2162 u44 44),Z6150,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7523,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u76 Z500 76),Z4462,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1499 93),Z5509,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z6564,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,(R Z7762 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z773 u80 80),Z4686,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1762,Z5639,Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z6809,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,Z5179,Z1146,Z1146⟩,⟨(R (R u39 Z2001 39) u47 47),Z5874,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7144 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z297 u72 72),Z4246,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1395,Z5303,Z1395,Z1395⟩,⟨(R u108 Z2219 108),Z6260,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7597,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z543 76),Z4520,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1531 93),Z5536,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 Z2466 108),Z6612,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3460,(R Z7793 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5063,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1828,Z5670,Z1828,Z1828⟩,⟨(R u60 Z2633 60),Z6848,(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4148,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,Z5224,Z1200,Z1200⟩,⟨Z2044,Z5990,Z2044,Z2044⟩,⟨Z2883,Z7248,Z2883,Z2883⟩⟩,⟨⟨(R Z352 u103 103),Z4356,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u84 Z1441 84),Z5439,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6396,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3198,Z7706,Z3198,Z3198⟩⟩,⟨⟨(R u76 Z599 76),Z4567,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5573,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2513 113),Z6680,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,(R Z7816 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z960 u20 20),Z5098,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u108 Z1855 108),Z5711,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2734,Z6875,Z2734,Z2734⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4175,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),Z5245,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R Z6026 u64 64),Z2083,Z2083⟩,⟨(R u60 Z2959 60),Z7312,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4422,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5468,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2323 109),Z6514,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7735,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z682 16),Z4614,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5603,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z6720,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3575,(R Z7852 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z5122,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1930,Z5743,Z1930,Z1930⟩,⟨Z2777,Z6998,Z2777,Z2777⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1044 29),Z5129,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1946,Z5769,Z1946,Z1946⟩,⟨Z2783,Z7007,Z2783,Z2783⟩⟩,⟨⟨(R u76 Z176 76),Z4194,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1309,Z5254,Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z6060,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2989,Z7356,Z2989,Z2989⟩⟩,⟨⟨(R Z480 u12 12),Z4434,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1488 93),Z5476,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z6532 u64 64),Z2329,Z2329⟩,⟨(R Z3316 u124 124),Z7742,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4655,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5613,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z6744,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1121 u24 24),Z5155,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1973,Z5809,Z1973,Z1973⟩,⟨(R Z2836 u103 103),Z7087,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z263 8),Z4227,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1359,Z5279,Z1359,Z1359⟩,⟨Z2182,Z6184,Z2182,Z2182⟩,⟨(R (R Z3046 u124 124) u127 127),Z7541,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z525,Z4487,Z525,Z525⟩,⟨(R u29 Z1504 29),Z5516,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z6578,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3395,Z7771,Z3395,Z3395⟩⟩,⟨⟨(R u16 Z781 16),Z4696,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1812 u103 103),Z5653,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),Z6830,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1170 u24 24),Z5208,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z2032 39),Z5960,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2871,Z7150,Z2871,Z2871⟩⟩,⟨⟨(R u8 Z308 8),Z4326,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1409,Z5421,Z1409,Z1409⟩,⟨(R u108 Z2225 108),(R Z6292 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7610,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z548 76),Z4531,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1536 93),Z5546,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2485 u80 80),Z6624,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3470,Z7804,Z3470,Z3470⟩⟩,⟨⟨Z883,Z5069,Z883,Z883⟩,⟨(R Z1839 u44 44),Z5688,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u84 Z2667 84),(R Z6855 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4155,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z5230,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u8 Z2049 8),Z6000,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2893,Z7259,Z2893,Z2893⟩⟩,⟨⟨(R u8 Z360 8),Z4378,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u76 Z1451 76),Z5449,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2306 45),Z6420,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3209,(R Z7711 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4576,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u93 Z1591 93),Z5587,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),Z6692,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3531,Z7840,Z3531,Z3531⟩⟩,⟨⟨(R u84 Z972 84),Z5105,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u108 Z1861 108),Z5719,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2750,(R Z6882 u64 64),Z2750,Z2750⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z5136,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1953,Z5777,Z1953,Z1953⟩,⟨Z2787,Z7012,Z2787,Z2787⟩⟩,⟨⟨Z194,Z4202,Z194,Z194⟩,⟨Z1323,Z5261,Z1323,Z1323⟩,⟨Z2154,Z6088,Z2154,Z2154⟩,⟨(R Z2994 u124 124),Z7375,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z489 76),Z4447,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1492 93),Z5492,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z6540,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3326,Z7746,Z3326,Z3326⟩⟩,⟨⟨Z722,Z4666,Z722,Z722⟩,⟨Z1735,Z5621,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z6766,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,Z5161,Z1131,Z1131⟩,⟨(R u39 Z1983 39),Z5843,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2840,Z7120,Z2840,Z2840⟩⟩,⟨⟨Z283,Z4232,Z283,Z283⟩,⟨Z1368,Z5292,Z1368,Z1368⟩,⟨Z2205,Z6212,Z2205,Z2205⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7545 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z534 u12 12),Z4498,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1508 29),Z5522,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6588,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3417,(R Z7775 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4714,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R Z1817 u103 103),Z5658,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),Z6839,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1175 88),Z5215,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u39 Z2036 39),Z5968,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u88 Z2875 88),Z7168,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z340,Z4343,Z340,Z340⟩,⟨Z1413,Z5427,Z1413,Z1413⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6370,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7688,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z556,Z4536,Z556,Z556⟩,⟨(R u29 Z1556 29),Z5554,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z6660,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,Z7809,Z3491,Z3491⟩⟩,⟨⟨(R u84 Z920 84),Z5090,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1847,Z5694,Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6860,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4164,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1242 88),Z5236,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2070,Z6012,Z2070,Z2070⟩,⟨(R u113 Z2921 113),Z7270,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4399,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u29 Z1469 29),Z5457,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z6440,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7727,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4599,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5593,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z6701,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3538,(R Z7845 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u84 Z1018 84),Z5110,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1871,Z5732,Z1871,Z1871⟩,⟨Z2762,Z6951,Z2762,Z2762⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z5142,Z1095,Z1095⟩,⟨Z1962,Z5796,Z1962,Z1962⟩,⟨(R u63 Z2796 63),Z7025,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4210,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,Z5266,Z1343,Z1343⟩,⟨(R Z2159 u44 44),Z6136,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2998 u124 124),(R Z7397 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z497 76),Z4452,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1496 93),Z5499,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z6552,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3335,Z7757,Z3335,Z3335⟩⟩,⟨⟨Z767,Z4676,Z767,Z767⟩,⟨Z1759,Z5634,Z1759,Z1759⟩,⟨(R u49 Z2578 49),Z6798,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1135 88),Z5174,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u39 Z1996 39),Z5855,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2852,Z7133,Z2852,Z2852⟩⟩,⟨⟨(R Z294 u72 72),Z4238,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1378,Z5298,Z1378,Z1378⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6232 u64 64),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u60 Z3061 60),Z7580,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z539 76),Z4516,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1528 93),Z5532,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6600 u64 64),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3451,(R Z7786 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u16 (R Z800 u12 12) 16),Z5059,(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,⟨Z1822,Z5666,Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z6845,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4144,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1182 88),Z5220,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u39 (R u8 Z2040 8) 39),Z5980,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨(R u88 Z2879 88),(R Z7172 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4352,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u60 Z1426 60),Z5434,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2279 108),Z6384,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3195,Z7697,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z593 76),Z4548,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5568,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2510 113),Z6674,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,Z7813,Z3498,Z3498⟩⟩,⟨⟨Z936,Z5095,Z936,Z936⟩,⟨(R u108 Z1852 108),Z5703,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2714 113),Z6872,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4171,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z5241,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6020,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2946,Z7290,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),Z4408,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1474 29),Z5462,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6500,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3305,(R Z7731 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4606,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 Z1650 88),Z5599,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2529 49),(R Z6708 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3564,Z7849,Z3564,Z3564⟩⟩,⟨⟨(R u84 Z1025 84),Z5116,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1920 u103 103),Z5738,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2774,Z6988,Z2774,Z2774⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1116 u24 24),Z5150,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1968,Z5802,Z1968,Z1968⟩,⟨(R u39 Z2803 39),(R Z7033 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z247,Z4215,Z247,Z247⟩,⟨Z1355,Z5272,Z1355,Z1355⟩,⟨(R u108 Z2164 108),Z6154,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7530 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u76 Z501 76),Z4464,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1500,Z5510,Z1500,Z1500⟩,⟨(R u109 Z2357 109),(R Z6566 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,Z7766,Z3352,Z3352⟩⟩,⟨⟨(R Z774 u80 80),Z4687,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1763,Z5641,Z1763,Z1763⟩,⟨(R u49 Z2589 49),Z6810,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z5181,Z1148,Z1148⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z5950 u64 64),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7146,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z298,Z4247,Z298,Z298⟩,⟨Z1396,Z5305,Z1396,Z1396⟩,⟨(R u108 Z2220 108),Z6272,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7604 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z544 76),Z4526,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1532 93),Z5537,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u108 Z2467 108),Z6613,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3462,Z7794,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5064,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1830,Z5674,Z1830,Z1830⟩,⟨(R u60 Z2639 60),Z6850,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4150,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5225,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u8 Z2045 8),Z5992,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u88 Z2884 88),Z7249,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u8 Z354 8),Z4362,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u76 Z1442 76),Z5441,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z6400 u64 64),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3205,Z7707,Z3205,Z3205⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4568,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u93 Z1580 93),Z5575,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6681,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,(R Z7817 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z962,Z5100,Z962,Z962⟩,⟨Z1856,Z5712,Z1856,Z1856⟩,⟨Z2737,Z6876,Z2737,Z2737⟩,Z3735⟩⟩,⟨⟨⟨Z141,Z4176,Z141,Z141⟩,⟨(R u93 Z1292 93),Z5247,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R Z6028 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2961 60),Z7323,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),Z5469,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6516,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7736,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z684 16),Z4615,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5604,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),Z6726,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3578⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z5123,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1936,Z5745,Z1936,Z1936⟩,⟨Z2778,Z6999,Z2778,Z2778⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1056 29),Z5132,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1948,Z5770,Z1948,Z1948⟩,⟨Z2784,(R Z7008 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4196,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1310,Z5256,Z1310,Z1310⟩,⟨Z2133,Z6072,Z2133,Z2133⟩,⟨Z2990,Z7362,Z2990,Z2990⟩⟩,⟨⟨(R Z483 u12 12),Z4435,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1489 93),Z5488,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6534,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,Z7743,Z3319,Z3319⟩⟩,⟨⟨(R Z719 u80 80),Z4656,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5615,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z6745,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1122 88),Z5158,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1974,Z5812,Z1974,Z1974⟩,⟨(R (R Z2837 u103 103) u127 127),Z7091,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z267,Z4228,Z267,Z267⟩,⟨Z1360,Z5280,Z1360,Z1360⟩,⟨Z2187,Z6192,Z2187,Z2187⟩,⟨(R (R Z3047 u124 124) u127 127),Z7542,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z530,Z4492,Z530,Z530⟩,⟨(R u29 Z1505 29),Z5517,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6580,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3410,Z7772,Z3410,Z3410⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4702,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R Z1813 u103 103),Z5654,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),Z6831,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4130,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1171 u24 24),Z5209,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z2033 39),Z5962,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2872,Z7165,Z2872,Z2872⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4327,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1410,Z5422,Z1410,Z1410⟩,⟨Z2235,Z6360,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7625,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z550,Z4532,Z550,Z550⟩,⟨Z1553,Z5547,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z6625 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3471,Z7805,Z3471,Z3471⟩⟩,⟨⟨(R Z904 u20 20),Z5071,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1842 u44 44),Z5689,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u84 Z2670 84),Z6857,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4156,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1236 88),Z5231,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u8 Z2050 8),Z6006,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u49 Z2895 49),(R Z7264 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4379,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5450,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6428,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R u63 Z3229 63),(R Z7722 u64 64),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4583,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u93 Z1593 93),Z5588,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z6694,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3533,(R Z7841 u64 64),Z3533,Z3533⟩⟩,⟨⟨Z979,Z5106,Z979,Z979⟩,⟨(R u108 Z1862 108),Z5720,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2754,(R Z6883 u64 64),Z2754,Z2754⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z5138,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1954,Z5779,Z1954,Z1954⟩,⟨Z2791,Z7013,Z2791,Z2791⟩⟩,⟨⟨(R u1 Z195 1),Z4203,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z5262,Z1327,Z1327⟩,⟨Z2156,Z6096,Z2156,Z2156⟩,⟨(R Z2995 u124 124),(R Z7387 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z491,Z4448,Z491,Z491⟩,⟨(R u93 Z1493 93),Z5494,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z6546,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3328,(R Z7747 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z724,Z4667,Z724,Z724⟩,⟨Z1736,Z5623,Z1736,Z1736⟩,⟨(R u113 Z2558 113),Z6770,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1132 88),Z5163,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u39 Z1984 39),Z5845,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2841,Z7124,Z2841,Z2841⟩⟩,⟨⟨Z290,Z4234,Z290,Z290⟩,⟨Z1369,Z5293,Z1369,Z1369⟩,⟨Z2209,Z6214,Z2209,Z2209⟩,⟨(R Z3051 u127 127),Z7559,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z535 u12 12),Z4499,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1509 29),Z5526,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),Z6592,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3418,Z7782,Z3418,Z3418⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4715,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1818,Z5659,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z6840,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4136,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1177 88),Z5216,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5974,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u88 Z2876 88),(R Z7169 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z343,Z4347,Z343,Z343⟩,⟨Z1414,Z5429,Z1414,Z1414⟩,⟨(R u108 Z2273 108),Z6372,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7689,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z557,Z4538,Z557,Z557⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5557,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2507 113),Z6664,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,Z7810,Z3493,Z3493⟩⟩,⟨⟨(R u84 Z923 84),Z5091,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1848,Z5696,Z1848,Z1848⟩,⟨(R u49 Z2694 49),Z6861,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4166,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5237,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2073,Z6014,Z2073,Z2073⟩,⟨(R u113 Z2927 113),(R Z7271 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4402,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u29 Z1470 29),Z5458,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z6444,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7728,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4602,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u88 Z1637 88),Z5594,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2524 49),Z6704,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3540,Z7846,Z3540,Z3540⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z5111,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5733,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2768,Z6955,Z2768,Z2768⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,Z5143,Z1101,Z1101⟩,⟨Z1963,Z5797,Z1963,Z1963⟩,⟨(R u39 Z2797 39),Z7029,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u65 Z232 65),Z4211,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,Z5268,Z1349,Z1349⟩,⟨(R Z2160 u44 44),Z6140,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2999,Z7493,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z498 76),Z4454,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1497 93),Z5501,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z6556,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3339,(R Z7758 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z771 u80 80),Z4678,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1760,Z5636,Z1760,Z1760⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1137 88),Z5176,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R u39 Z1998 39) u47 47),Z5858,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7135,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z295 u72 72),Z4239,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1380,Z5299,Z1380,Z1380⟩,⟨(R Z2215 u47 47),Z6252,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u60 Z3067 60),Z7589,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z541 76),Z4518,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1529 93),Z5533,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z6608,Z2435,Z2435⟩,⟨Z3452,Z7789,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5060,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,Z5667,Z1824,Z1824⟩,⟨Z2626,Z6846,Z2626,Z2626⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4146,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1184 88),Z5222,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2041,Z5986,Z2041,Z2041⟩,⟨(R u88 Z2881 88),Z7207,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4354,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5436,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6388,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3196,Z7699,Z3196,Z3196⟩⟩,⟨⟨(R u76 Z594 76),Z4556,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1567 29),Z5570,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6676,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,(R Z7814 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R Z958 u20 20),Z5096,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u108 Z1853 108),Z5708,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2726 113),(R Z6873 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4172,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),Z5242,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6022,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u60 Z2950 60),(R Z7291 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z429,Z4414,Z429,Z429⟩,⟨(R u29 Z1475 29),Z5466,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),Z6504,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3306,(R Z7732 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4607,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1655 u80 80),Z5601,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),(R Z6709 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3566,(R Z7850 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z5120,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1924,Z5739,Z1924,Z1924⟩,⟨Z2775,Z6990,Z2775,Z2775⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1117 u24 24),Z5151,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1969,Z5803,Z1969,Z1969⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7035 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u8 Z251 8),Z4216,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1356,Z5273,Z1356,Z1356⟩,⟨(R u108 Z2176 108),Z6156,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z3009 60),Z7531,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z502,Z4470,Z502,Z502⟩,⟨(R u29 Z1501 29),Z5512,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),(R Z6568 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3353,(R Z7767 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z776,Z4688,Z776,Z776⟩,⟨Z1765,Z5643,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6813,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1161,Z5183,Z1161,Z1161⟩,⟨(R (R u39 Z2003 39) u47 47),Z5954,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2867,Z7147,Z2867,Z2867⟩⟩,⟨⟨(R Z299 u72 72),Z4248,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1406,Z5308,Z1406,Z1406⟩,⟨(R u108 Z2221 108),Z6274,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7607,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z545 76),Z4527,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1533 93),Z5538,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 Z2472 108),Z6614,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3463,(R Z7795 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5066,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1831,Z5675,Z1831,Z1831⟩,⟨(R u60 Z2645 60),Z6851,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4151,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1229 88),Z5226,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u8 Z2046 8),Z5994,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u88 Z2885 88),Z7251,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4363,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u84 Z1444 84),Z5443,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2298 45),Z6408,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3206,Z7708,Z3206,Z3206⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4572,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u93 Z1581 93),Z5577,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6682,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3527,Z7835,Z3527,Z3527⟩⟩,⟨⟨(R u84 Z967 84),Z5102,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u108 Z1858 108),Z5713,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2743,(R Z6877 u64 64),Z2743,Z2743⟩,Z3737⟩⟩,⟨⟨⟨(R u8 Z154 8),Z4182,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u93 Z1293 93),Z5248,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2090 45),Z6030,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z2962 60),(R Z7331 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z455,Z4427,Z455,Z455⟩,⟨(R u93 Z1485 93),Z5471,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6520,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7738,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z686 16),Z4616,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5606,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z6729,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3579⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z5125,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1937,Z5748,Z1937,Z1937⟩,⟨Z2780,(R Z7000 u64 64),Z2780,Z2780⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1057 29),Z5133,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1949,Z5772,Z1949,Z1949⟩,⟨Z2785,Z7010,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z182 76),Z4198,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1321,Z5258,Z1321,Z1321⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,⟨Z2991,Z7373,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z486 76),Z4442,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1490 93),Z5489,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6536,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,Z7744,Z3320,Z3320⟩⟩,⟨⟨(R Z720 u80 80),Z4658,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1712,Z5618,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6746,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1124 88),Z5159,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1975,Z5838,Z1975,Z1975⟩,⟨(R (R Z2838 u103 103) u127 127),Z7093,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z281,Z4230,Z281,Z281⟩,⟨Z1362,Z5281,Z1362,Z1362⟩,⟨Z2189,Z6200,Z2189,Z2189⟩,⟨(R (R Z3048 u124 124) u127 127),Z7543,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z531,Z4494,Z531,Z531⟩,⟨(R u29 Z1506 29),Z5519,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z6582,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3412,Z7773,Z3412,Z3412⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4703,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1814 u103 103),Z5656,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),Z6833,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1172 u24 24),Z5211,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5964,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u88 Z2873 88),(R Z7166 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4332,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1411,Z5424,Z1411,Z1411⟩,⟨Z2241,Z6362,Z2241,Z2241⟩,⟨Z3158,Z7630,Z3158,Z3158⟩⟩,⟨⟨Z551,Z4534,Z551,Z551⟩,⟨(R u29 Z1554 29),Z5549,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2494 49),(R Z6628 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3488,Z7806,Z3488,Z3488⟩⟩,⟨⟨(R Z906 u20 20),Z5088,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1845,Z5691,Z1845,Z1845⟩,⟨(R u84 Z2673 84),Z6858,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4162,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5233,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2067,Z6008,Z2067,Z2067⟩,⟨(R u49 Z2908 49),Z7266,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4387,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5454,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2313 109),Z6430,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7725,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4595,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1604 u127 127),Z5591,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2521 113),Z6696,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3534,(R Z7842 u64 64),Z3534,Z3534⟩⟩,⟨⟨Z988,Z5108,Z988,Z988⟩,⟨(R u108 Z1864 108),Z5721,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2757,Z6896,Z2757,Z2757⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z5139,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨Z2794,Z7014,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z221 65),Z4204,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,Z5263,Z1329,Z1329⟩,⟨(R Z2157 u44 44),(R Z6100 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2996 u124 124),Z7390,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z492,Z4450,Z492,Z492⟩,⟨(R u93 Z1494 93),Z5495,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z6548,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3331,Z7754,Z3331,Z3331⟩⟩,⟨⟨(R u16 Z729 16),Z4668,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1749,Z5632,Z1749,Z1749⟩,⟨Z2575,Z6771,Z2575,Z2575⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1133 88),Z5172,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u39 Z1987 39),Z5848,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2843,(R Z7127 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z291,Z4235,Z291,Z291⟩,⟨Z1370,Z5294,Z1370,Z1370⟩,⟨(R (R Z2210 u44 44) u47 47),Z6228,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u60 Z3054 60),Z7562,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4506,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1510 29),Z5527,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2412 109),Z6596,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3422,Z7784,Z3422,Z3422⟩⟩,⟨⟨(R u16 Z793 16),Z4716,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1819,Z5661,Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z6842,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4138,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1180 88),Z5217,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u39 Z2038 39),Z5976,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2877,Z7170,Z2877,Z2877⟩⟩,⟨⟨(R Z347 u72 72),Z4350,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u60 Z1417 60),Z5432,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6380,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7691,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z558,Z4546,Z558,Z558⟩,⟨(R u29 Z1564 29),Z5566,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6668,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R Z7811 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z926,Z5092,Z926,Z926⟩,⟨(R u108 Z1849 108),Z5698,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2708 113),(R Z6862 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5238,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6016,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2928 113),Z7285,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4403,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨(R u29 Z1471 29),Z5459,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),(R Z6448 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7729 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4603,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u88 Z1641 88),Z5596,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2525 49),(R Z6705 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3543,(R Z7847 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z5113,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u109 Z1905 109),Z5734,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,Z6984,Z2769,Z2769⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1102,Z5144,Z1102,Z1102⟩,⟨Z1965,Z5798,Z1965,Z1965⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z7030 u64 64),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4212,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,Z5270,Z1353,Z1353⟩,⟨Z2161,Z6148,Z2161,Z2161⟩,⟨(R u60 Z3003 60),Z7514,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4455,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1498 93),Z5504,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z6562,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3341,Z7761,Z3341,Z3341⟩⟩,⟨⟨(R Z772 u80 80),Z4679,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1761,Z5638,Z1761,Z1761⟩,⟨(R u49 Z2587 49),(R Z6805 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,Z5178,Z1140,Z1140⟩,⟨(R (R u39 Z1999 39) u47 47),Z5864,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7136 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),Z4240,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1383,Z5301,Z1383,Z1383⟩,⟨(R u108 Z2217 108),Z6256,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7596 u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),Z4519,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1530 93),Z5535,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6610,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3455,(R Z7790 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5062,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,Z5668,Z1825,Z1825⟩,⟨Z2628,(R Z6847 u64 64),Z2628,Z2628⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4147,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1186,Z5223,Z1186,Z1186⟩,⟨(R u8 Z2043 8),Z5988,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u88 Z2882 88),Z7240,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4355,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1440,Z5438,Z1440,Z1440⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6392,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3197,(R Z7704 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4564,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5572,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2512 113),Z6678,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,Z7815,Z3503,Z3503⟩⟩,⟨⟨(R Z959 u20 20),Z5097,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1854,Z5710,Z1854,Z1854⟩,⟨Z2731,Z6874,Z2731,Z2731⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4174,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z5243,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2082 u72 72),Z6024,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u60 Z2958 60),(R Z7292 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4415,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),Z5467,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6512,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3310,Z7733,Z3310,Z3310⟩⟩,⟨⟨Z671,Z4608,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5602,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6712 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3570,(R Z7851 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z5121,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1925,Z5741,Z1925,Z1925⟩,⟨Z2776,(R Z6991 u64 64),Z2776,Z2776⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1118 u24 24),Z5152,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1971,Z5805,Z1971,Z1971⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7036 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z261 8),Z4219,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1357,Z5275,Z1357,Z1357⟩,⟨(R u108 Z2177 108),Z6160,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3012 63),(R Z7538 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z510,Z4471,Z510,Z510⟩,⟨(R u29 Z1502 29),Z5514,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6569,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3357,(R Z7768 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4694,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u39 Z1770 39),Z5645,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2591 49),(R Z6817 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4122,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,Z5185,Z1167,Z1167⟩,⟨Z2030,Z5956,Z2030,Z2030⟩,⟨Z2868,Z7148,Z2868,Z2868⟩⟩,⟨⟨Z300,Z4314,Z300,Z300⟩,⟨Z1407,Z5418,Z1407,Z1407⟩,⟨(R u108 Z2223 108),Z6284,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7608,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z546 76),Z4528,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1534 93),Z5540,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u108 Z2473 108),Z6616,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3465,(R Z7796 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5067,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1834,Z5676,Z1834,Z1834⟩,⟨(R Z2651 u20 20),Z6853,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4152,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1231 88),Z5228,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2047,Z5996,Z2047,Z2047⟩,⟨(R u88 Z2886 88),Z7255,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u8 Z357 8),Z4364,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u76 Z1445 76),Z5444,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2299 45),Z6412,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3207,Z7709,Z3207,Z3207⟩⟩,⟨⟨(R u76 Z605 76),Z4574,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1582 93),Z5579,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z6684,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,(R Z7836 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u84 Z969 84),Z5103,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u108 Z1859 108),Z5715,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2748,Z6879,Z2748,Z2748⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4183,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1304,Z5252,Z1304,Z1304⟩,⟨(R u45 Z2095 45),Z6036,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2965,Z7345,Z2965,Z2965⟩⟩,⟨⟨Z459,Z4428,Z459,Z459⟩,⟨(R u93 Z1486 93),Z5474,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6524,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3314 u127 127),Z7739,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z696,Z4650,Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5610,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z6742,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3585⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z5127,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1943,Z5757,Z1943,Z1943⟩,⟨Z2781,Z7004,Z2781,Z2781⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31190 ok31190)
