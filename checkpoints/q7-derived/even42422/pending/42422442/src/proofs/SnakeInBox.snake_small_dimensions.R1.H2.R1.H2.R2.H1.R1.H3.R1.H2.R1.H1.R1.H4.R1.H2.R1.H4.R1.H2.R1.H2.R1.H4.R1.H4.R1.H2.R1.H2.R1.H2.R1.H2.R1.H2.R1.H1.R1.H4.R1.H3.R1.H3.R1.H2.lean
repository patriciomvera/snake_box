import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s30938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 1026915284114751620) (lf 1135030264486920288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940561512599404548) (lf 1135024762163740744) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241445) (lf 91268994875406) (lf 15638241445) (lf 15638241445))) (node (node (lf 22541129293831) (lf 3506557) (lf 22541129293831) (lf 22541129293831)) (node (lf 61026049777679) (lf 774702701744554008) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 1130517865746268182) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413527748780) (lf 118759604551736) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11745222795) (lf 107214061027368) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 819754091852234792) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269451923604) (lf 936856485035114564) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7047159865) (lf 8707691956389057855526) (lf 7047159865) (lf 7047159865))) (node (node (lf 963870386017198226) (lf 98960878764067) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 499763) (lf 7896017207143898185774) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 17180983304) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 8781713156148537688168) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 79169669365776) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 828747552714588168) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 107762072190996) (lf 6912794663) (lf 6912794663))) (node (node (lf 684626317392527492) (lf 878296495001272336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745468561) (lf 7895981166252251250712) (lf 11745468561) (lf 11745468561)) (node (lf 16040648847) (lf 15570526312) (lf 16040648847) (lf 16040648847)) (node (lf 202317388120144) (lf 114362497499206) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 14026940559) (lf 123158389325864) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091735) (lf 112155286896680) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 1130531063778312272) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224522429) (lf 8707908139066776682552) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 84122774184073) (lf 963870381587324982) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 1135002771931070510) (lf 1400987) (lf 1400987)) (node (lf 53332555800657) (lf 7969876220142187741192) (lf 53332555800657) (lf 53332555800657)) (lf 3473695))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 783705504831881232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 1130484879725854732) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 108861718052886) (lf 7047028777) (lf 7047028777))) (node (node (lf 5167489035) (lf 1008885487810928656) (lf 5167489035) (lf 5167489035)) (node (lf 12282388627) (lf 9297969744653746339864) (lf 12282388627) (lf 12282388627)) (node (lf 5436416017) (lf 1044925283906158628) (lf 5436416017) (lf 5436416017)) (node (lf 16980549875) (lf 130856380121176) (lf 16980549875) (lf 16980549875))) (node (node (lf 3556941843) (lf 918841537910636588) (lf 3556941843) (lf 3556941843)) (node (lf 1515577) (lf 8264925065921484406828) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 1130537662458789992) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 8560262135479863541828) (lf 3162371) (lf 3162371))) (node (node (lf 156134677839884) (lf 1008911876090257472) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953559213) (lf 1135006070465953844) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 8707908112678497615880) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424553))) (node (node (node (lf 4764852231) (lf 3539313) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856010252) (lf 9297978747454954586128) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928820162573) (lf 10403086356) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 118758262374436) (lf 7315693613) (lf 7315693613))) (node (node (lf 774698310208405636) (lf 864780748853870616) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593222676) (lf 9298077831044803428376) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564352149) (lf 1130534359494672422) (lf 14564352149) (lf 14564352149)) (node (lf 7986667575) (lf 17181868148) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 864786790262095907) (lf 3691192343) (lf 3691192343)) (node (lf 3825639449) (lf 7896071249239915102252) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 81372987424776) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 8560262142076933308496) (lf 3326217) (lf 3326217))) (node (node (lf 1400995) (lf 963882476215304227) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 8265060179407863906358) (lf 17248559295) (lf 17248559295)) (node (lf 1990851) (lf 130851279847436) (lf 1990851) (lf 1990851)) (lf 3408183)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 6641512492847125954576) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026932878448541828) (lf 9298167931624653324364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 118756785979406) (lf 16443547845) (lf 16443547845))) (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745452199) (lf 864774695634141208) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132620) (lf 11141341222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909359) (lf 134152767569976) (lf 909359) (lf 909359))) (node (node (lf 9346855575561) (lf 105564055535656) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 1008905279020367912) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 1130533261996294212) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338057388088) (lf 1153040263003439142) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 13745439023113) (lf 963869287243235380) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 7527091332868290822190) (lf 1564861) (lf 1564861)) (node (lf 761933) (lf 8707601867903835865096) (lf 761933) (lf 761933)) (node (lf 3277079) (lf 9076897090125446414440) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 1134986279256391696) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453641) (lf 936833943771676680) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 129752305074196) (lf 15638257831) (lf 15638257831))) (node (node (lf 83572548509830) (lf 819744752043212816) (lf 83572548509830) (lf 83572548509830)) (node (lf 12886327468) (lf 6715398552731947221016) (lf 12886327468) (lf 12886327468)) (node (lf 1071978771065159822) (lf 15973179502) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7718199347) (lf 130855172161606) (lf 7718199347) (lf 7718199347))) (node (node (lf 14026940553) (lf 783720904101576748) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669463) (lf 963882476215304232) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1130538760359821392) (lf 118211661586583) (lf 118211661586583)) (node (lf 9335178535360133824700) (lf 1153049060304551992) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101715094446217) (lf 1008913531129298998) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 8265105211006091182126) (lf 1548349) (lf 1548349)) (node (lf 193520556802128) (lf 7674737322161552801800) (lf 193520556802128) (lf 193520556802128)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 9297942718657935556624) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485861384) (lf 882790748511567884) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638249700) (lf 129752439291926) (lf 15638249700) (lf 15638249700))) (node (node (lf 42334217707533) (lf 1134986279256350736) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579237) (lf 9297978751853001097240) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432081) (lf 1130537657895387172) (lf 14027432081) (lf 14027432081)) (node (lf 139104664461493) (lf 129757942218856) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182836929063844724740) (lf 963877534184423468) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825655861) (lf 7527082324569524437036) (lf 3825655861) (lf 3825655861)) (node (lf 53332287234073) (lf 1130534364192292972) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 1153049061109858372) (lf 3227907) (lf 3227907))) (node (node (lf 1279072875734794252) (lf 112155286896675) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 16980091053) (lf 8265105214304626065460) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 1153051256106614792) (lf 1892581) (lf 1892581)) (lf 3326251))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 8265006115321614434320) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827885064449117683724) (lf 1130504671472320532) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 17181212708) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 107212584845336) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573461) (lf 810742494416699432) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443482329) (lf 1130512370469748792) (lf 16443482329) (lf 16443482329)) (node (lf 135805928128694) (lf 8707610890496253411364) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 47832446984211) (lf 918829992434565166) (lf 47832446984211) (lf 47832446984211)) (node (lf 3825541145) (lf 963864884029227052) (lf 3825541145) (lf 3825541145)) (node (lf 1810587) (lf 1153003977105915912) (lf 1810587) (lf 1810587)) (node (lf 3162383) (lf 1153049061915164752) (lf 3162383) (lf 3162383))) (node (node (lf 24741763391493) (lf 1008918473160097859) (lf 24741763391493) (lf 24741763391493)) (node (lf 1153027620231151800) (lf 963875879145504832) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 1153029266142167052) (lf 7315726437) (lf 7315726437)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 7526956208386795044880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 1130481580922486792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 17181032462) (lf 7449944167) (lf 7449944167))) (node (node (lf 79790579942186610048679940) (lf 3539327) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745419407) (lf 1008889885857480728) (lf 11745419407) (lf 11745419407)) (node (lf 14966988999) (lf 13154607172) (lf 14966988999) (lf 14966988999)) (node (lf 7449976937) (lf 114362363281476) (lf 7449976937) (lf 7449976937))) (node (node (lf 1224988445433233416) (lf 112155286634531) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633159703) (lf 963870381587218472) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419557713788998) (lf 1130517868967493702) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056427) (lf 1153052357631524902) (lf 2056427) (lf 2056427))) (node (node (lf 48929945346057) (lf 1008905279020490804) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056381) (lf 864786790799114286) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 8560036922513145774088) (lf 16980386013) (lf 16980386013)) (node (lf 3391773) (lf 1153056760509939822) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 7084324422609508073488) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852101) (lf 1130531058946473992) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 1153035863748902932) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 878307490117713936) (lf 9597722763) (lf 9597722763)) (node (lf 12886311056) (lf 7895990173451506008088) (lf 12886311056) (lf 12886311056)) (node (lf 53331750395977) (lf 16510050422) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 118761215164496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 819749701120606252) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 1135024762163740712) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 1130533263338471512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 25636552814) (lf 7674737355146901635140) (lf 25636552814) (lf 25636552814))) (node (node (lf 828746454143238280) (lf 105557948653632) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389140541) (lf 864790089333997620) (lf 8389140541) (lf 8389140541)) (node (lf 141302345490641) (lf 1153030365385375752) (lf 141302345490641) (lf 141302345490641)) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 7896017190651223769104) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 1130533258238197772) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 8707800033984021921814) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017446539126980612) (lf 89620398538776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412501) (lf 8265006119719660945432) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512451469747699730) (lf 1130504672680280102) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023543) (lf 17181769832) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 1008913530458210348) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 7084369473998944649260) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272279) (lf 1130538762775740532) (lf 15101272279) (lf 15101272279)) (node (lf 3350935) (lf 8707800060372300988486) (lf 3350935) (lf 3350935))) (node (node (lf 19193315342) (lf 117653516124195) (lf 19193315342) (lf 19193315342)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 90169349013516) (lf 1876131) (lf 1876131)) (lf 3522861))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 12684992653) (lf 1008885487811231760) (lf 12684992653) (lf 12684992653)) (node (lf 130306155323595) (lf 1130531059751780372) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 118758396592166) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1140973575) (lf 963853888912908312) (lf 1140973575) (lf 1140973575)) (node (lf 134702591025301) (lf 918828887084204072) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443449493) (lf 1130531062167699512) (lf 16443449493) (lf 16443449493)) (node (lf 7986913369) (lf 8707836070477622345764) (lf 7986913369) (lf 7986913369))) (node (node (lf 84023517546404981246148614) (lf 1008901980485435427) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 8265060173910305767468) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 107761266884616) (lf 1826971) (lf 1826971)) (node (lf 3375377) (lf 9003056061838852423768) (lf 3375377) (lf 3375377))) (node (node (lf 55528894341157) (lf 1135019269370642508) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 8265060184905422045248) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1153035863212032012) (lf 7315693637) (lf 7315693637)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652258) (lf 774698303698042896) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503777927) (lf 738675560167014408) (lf 15503777927) (lf 15503777927)) (node (lf 7449927751) (lf 8707908115977032499214) (lf 7449927751) (lf 7449927751))) (node (node (lf 79791760605869320014209030) (lf 89619861667856) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040452239) (lf 6715389545532692463640) (lf 16040452239) (lf 16040452239)) (node (lf 16040681671) (lf 13959913552) (lf 16040681671) (lf 16040681671)) (node (lf 1657385143260479568) (lf 130855037943876) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 79724190736521) (lf 117660831105064) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 918839882200645672) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 1130534361642156102) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436585126035516) (lf 1153035866164822072) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 48932092846089) (lf 100060390408227) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056383) (lf 9298023799943902789678) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 8707691939896383438856) (lf 15101321431) (lf 15101321431)) (lf 3522845))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786378424328) (lf 8264916043329066860560) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48933166948361) (lf 1130538755527983112) (lf 48933166948361) (lf 48933166948361)) (node (lf 860263) (lf 1153051256911921172) (lf 860263) (lf 860263))) (node (node (lf 7453250302387237781643) (lf 918813493921603600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 810731500642664472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395921) (lf 747687708499165220) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566517) (lf 135253889826896) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 94562832375852) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 7084333445201925619756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 140751985139800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304157438144) (lf 7969930296323065118788) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 972878684850667656) (lf 963875879145439267) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499757) (lf 9298023803242437673012) (lf 499757) (lf 499757)) (node (lf 141302345441489) (lf 1153035862943596552) (lf 141302345441489) (lf 141302345441489)) (lf 3260711))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 11068316684945203691532) (lf 819734301850910736) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679437) (lf 16845488142) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1153051257046138902) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 783709901133471768) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987297813) (lf 1008889885857742872) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1044926383417786406) (lf 16309215443) (lf 16309215443)) (node (lf 974903) (lf 134156391448686) (lf 974903) (lf 974903))) (node (node (lf 810731505810817156) (lf 810743593928343587) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953542169) (lf 8264961094718503436332) (lf 35737953542169) (lf 35737953542169)) (node (lf 123159866687640) (lf 76974940848136) (lf 123159866687640) (lf 123159866687640)) (node (lf 3547567) (lf 1153040265150922822) (lf 3547567) (lf 3547567))) (node (node (lf 352291) (lf 123151745351747) (lf 352291) (lf 352291)) (node (lf 21475369020) (lf 963870381587365942) (lf 21475369020) (lf 21475369020)) (node (lf 1892515) (lf 114358605185036) (lf 1892515) (lf 1892515)) (lf 3506479))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 9298077826646756917264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 10403102742) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598572) (lf 17181229094) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961448974183116652550) (lf 94560953106467) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 864786790262095912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854691524) (lf 1130537659237564472) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986683961) (lf 1153051257985663012) (lf 7986683961) (lf 7986683961))) (node (node (lf 118207768879239) (lf 819754099167117364) (lf 118207768879239) (lf 118207768879239)) (node (lf 864792845495992472) (lf 6715425586424339398702) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056395) (lf 127552476479496) (lf 2056395) (lf 2056395)) (node (lf 3522833) (lf 1153052360986968152) (lf 3522833) (lf 3522833))) (node (node (lf 99517413499013) (lf 1135024762163740707) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 9298167925027583557696) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1153051256375050252) (lf 6778560549) (lf 6778560549)) (lf 3506497))))) (node (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 1026919682161262724) (lf 684626310882066448) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15369609413) (lf 1135030259721961544) (lf 15369609413) (lf 15369609413)) (node (lf 16443613413) (lf 101164599672846) (lf 16443613413) (lf 16443613413))) (node (node (lf 40133315338247) (lf 3539325) (lf 40133315338247) (lf 40133315338247)) (node (lf 1360112928808026126) (lf 783709901133512728) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 130305886822541) (lf 1130522263792844822) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 127555697705016) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 98966985670696) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 864790088797028392) (lf 1499191) (lf 1499191)) (node (lf 1098999269854576788) (lf 1130517868833275972) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1693418338862825560) (lf 1153022670817132582) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 963870386017198214) (lf 107214463893556) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 499755) (lf 8264952088618760306734) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 6125057697579801018376) (lf 8389402717) (lf 8389402717)) (node (lf 3162391) (lf 9003074085033454960744) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 918813493921382416) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 1130504670667014152) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 114359142055956) (lf 16040927463) (lf 16040927463))) (node (node (lf 684626317392527492) (lf 783715955024183312) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12953444497) (lf 8264916047727113371672) (lf 12953444497) (lf 12953444497)) (node (lf 1071978771065159878) (lf 16846225512) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7986913395) (lf 118760544075846) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731940489) (lf 138549404860456) (lf 9731940489) (lf 9731940489)) (node (lf 135802505339063) (lf 117653516124200) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441649815) (lf 1130533262801600592) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131196) (lf 8781695115361749106744) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101715094462601) (lf 1008906378532012067) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056363) (lf 7896125293534955274286) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 8560172030501967134728) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490079))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 7527055287578597376016) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 10403020812) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047028777) (lf 114359276273686) (lf 7047028777) (lf 7047028777))) (node (node (lf 1140957189) (lf 1008895936393117712) (lf 1140957189) (lf 1140957189)) (node (lf 16308953267) (lf 7084369463003828371480) (lf 16308953267) (lf 16308953267)) (node (lf 6510223377) (lf 1130533259848810532) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576181) (lf 134154915053656) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1677893637) (lf 963864884028997667) (lf 1677893637) (lf 1677893637)) (node (lf 35737953558581) (lf 9297942734051098345516) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401673) (lf 1130538761970434152) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 8707836088069808390212) (lf 3187075) (lf 3187075))) (node (node (lf 156136825323532) (lf 1008913531800387648) (lf 156136825323532) (lf 156136825323532)) (node (lf 16980123837) (lf 7896125296833490157620) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564909264) (lf 1153049057083326472) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3457321))) (node (node (node (lf 2617434119) (lf 3391859) (lf 2617434119) (lf 2617434119)) (node (lf 11611234469) (lf 864770298124697616) (lf 11611234469) (lf 11611234469)) (node (lf 59928551661581) (lf 16845537300) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501005) (lf 127554355527716) (lf 8389501005) (lf 8389501005))) (node (node (lf 918813498284261508) (lf 878307490654584856) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740197) (lf 8265105198911463276568) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443400389) (lf 1130538757541249062) (lf 16443400389) (lf 16443400389)) (node (lf 135805189939383) (lf 17181884534) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5838675991) (lf 864786796906020910) (lf 5838675991) (lf 5838675991)) (node (lf 35737953443865) (lf 8265006130714777223212) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 8707529810309797806088) (lf 1810643) (lf 1810643)) (node (lf 3178765) (lf 8707836094666878156880) (lf 3178765) (lf 3178765))) (node (node (lf 1466531) (lf 963882481382768716) (lf 1466531) (lf 1466531)) (node (lf 12953559225) (lf 8265105215404137693238) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 134149814779916) (lf 1990819) (lf 1990819)) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 6715299469142098378768) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 9298167937122211463254) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 127552879132686) (lf 16443547813) (lf 16443547813))) (node (node (lf 40133852274697) (lf 3441023) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452175) (lf 83567715876888) (lf 11745452175) (lf 11745452175)) (node (lf 8707854107422429315212) (lf 16845684774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 135252279214136) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898509) (lf 10939334696) (lf 44531361898509) (lf 44531361898509)) (node (lf 30239992635415) (lf 864791188308672552) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 1130537660042870852) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693417238545760312) (lf 8707908129171172032550) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 31337759301653) (lf 963869282075697204) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548467) (lf 7896026214343152943150) (lf 1548467) (lf 1548467)) (node (lf 1024093) (lf 8781388844198808289288) (lf 1024093) (lf 1024093)) (node (lf 3375385) (lf 1153055660595642472) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 6420241635954756255760) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745223) (lf 1130517864806744072) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 135249863294996) (lf 16577847527) (lf 16577847527))) (node (node (lf 83572548509828) (lf 864770297587589136) (lf 83572548509828) (lf 83572548509828)) (node (lf 11678351504) (lf 7084333434206809341976) (lf 11678351504) (lf 11678351504)) (node (lf 1071978771065127054) (lf 16846274670) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13651122103080490516530) (lf 134153707094086) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 936828446616682632) (lf 810742494416699427) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 100617327796375) (lf 1008918473160097832) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 140751448268880) (lf 135804653068487) (lf 135804653068487)) (node (lf 25636552814) (lf 1153051259327840312) (lf 25636552814) (lf 25636552814))) (node (node (lf 119307280490633) (lf 1135007172595253302) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575925) (lf 9298122879135705120814) (lf 4362575925) (lf 4362575925)) (node (lf 193520556769360) (lf 7969885227341442498568) (lf 193520556769360) (lf 193520556769360)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 7084360451406527102992) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 936833944040112140) (lf 1663051) (lf 1663051)) (node (lf 15638249700) (lf 130851950936086) (lf 15638249700) (lf 15638249700))) (node (node (lf 3020005381) (lf 1134996725959720976) (lf 3020005381) (lf 3020005381)) (node (lf 64325255864371) (lf 864774696171208728) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206673) (lf 1107975678689460260) (lf 15101206673) (lf 15101206673)) (node (lf 16980549813) (lf 130857453863016) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516071190675) (lf 1008900880973791267) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558569) (lf 7896017206044386557996) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 1130537662727225452) (lf 6510288921) (lf 6510288921)) (node (lf 3260675) (lf 1153051260133146692) (lf 3260675) (lf 3260675))) (node (node (lf 19193315342) (lf 112161125400648) (lf 19193315342) (lf 19193315342)) (node (lf 12953575607) (lf 9298167918430513791028) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 1153055654153191432) (lf 1925349) (lf 1925349)) (lf 3375405))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 12684992677) (lf 9298023783451228373008) (lf 12684992677) (lf 12684992677)) (node (lf 100344827939109294114947084) (lf 1130512368053829652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 101166210285606) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828891648401540) (lf 918817891967852568) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103916265447589) (lf 819749693805658152) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832836757) (lf 1130517868027969592) (lf 14832836757) (lf 14832836757)) (node (lf 1112522164304265398) (lf 1153012775078117412) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3691175943) (lf 963865983540641827) (lf 3691175943) (lf 3691175943)) (node (lf 94298575369917379513745432) (lf 1008900880974020652) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1827027) (lf 90169080578056) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 8781713142954398154832) (lf 3244303) (lf 3244303))) (node (node (lf 55528357437477) (lf 1008918479804039244) (lf 55528357437477) (lf 55528357437477)) (node (lf 565315) (lf 1008911876090298432) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 7969930265536739541004) (lf 7047258181) (lf 7047258181)) (lf 3473723)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 7895891089861657165840) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 1130485978969063432) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 8707800029585975410702) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760533807327459983364) (lf 98966985793588) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 1134990677302902808) (lf 16040452263) (lf 16040452263)) (node (lf 16040730823) (lf 16845930564) (lf 16040730823) (lf 16040730823)) (node (lf 7449976913) (lf 118760409858116) (lf 7449976913) (lf 7449976913))) (node (node (lf 1225023080250851340) (lf 112161125400616) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11437233557518980268054) (lf 1008906378532012072) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 12617969311018801217558) (lf 1130522267014070342) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2072701) (lf 1153056755678101542) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 1008913530995081268) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 7527136368864564609070) (lf 1564851) (lf 1564851)) (node (lf 1810637) (lf 8707610875103090622472) (lf 1810637) (lf 1810637)) (node (lf 3440925) (lf 1153056760912593012) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 774698305577123856) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 1130533257969762312) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1153040261795479572) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 89619861930000) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 8264925054926368129048) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 16846340214) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 127557308317776) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 878301994438541356) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 1135030259721961512) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 1130534362850115672) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224555201) (lf 7969885260326791331908) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 972861642219094152) (lf 107215269199936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074925) (lf 7527136372163099492404) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961617) (lf 7969930263337716285448) (lf 123709890961617) (lf 123709890961617)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 8264952072126085890064) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 1130537656284774412) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 1153035863883120662) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 774702701744513048) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638464533) (lf 9298023787849274884120) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761491) (lf 1130511269750145062) (lf 1761491) (lf 1761491)) (node (lf 974963) (lf 130857722298476) (lf 974963) (lf 974963))) (node (node (lf 10268876933) (lf 1135001672419213347) (lf 10268876933) (lf 10268876933)) (node (lf 3825655849) (lf 819749695013699628) (lf 3825655849) (lf 3825655849)) (node (lf 14564384921) (lf 140754334679156) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 1153035867104346182) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 117653516124227) (lf 1335331) (lf 1335331)) (node (lf 175926223011896) (lf 8265006136212335362102) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925351) (lf 91268860657676) (lf 1925351) (lf 1925351)) (lf 3359023))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 15906349229) (lf 1134986279256653840) (lf 15906349229) (lf 15906349229)) (node (lf 114912724082829) (lf 1130533258775068692) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590573) (lf 127554489745446) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3154255887) (lf 1008889885857701912) (lf 3154255887) (lf 3154255887)) (node (lf 134702859460757) (lf 963864884028997672) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443482309) (lf 1130533261190987832) (lf 16443482309) (lf 16443482309)) (node (lf 7986913337) (lf 1153040262869221412) (lf 7986913337) (lf 7986913337))) (node (node (lf 100615582834835) (lf 1008901984982138926) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703129) (lf 8265105209906579554348) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 108860778528776) (lf 1728715) (lf 1728715)) (node (lf 3408145) (lf 9076843038133824847960) (lf 3408145) (lf 3408145))) (node (node (lf 88255274378863047984037892) (lf 1008923975214694486) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 9298077853035035983936) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 8707836057283482812428) (lf 7315693605) (lf 7315693605)) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 783705503087001616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 1130493675550572552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 82473304375316) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760605869320014209028) (lf 107212047712272) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 96218744414351) (lf 7084324427007554584600) (lf 96218744414351) (lf 96218744414351)) (node (lf 13624729743) (lf 16846028880) (lf 13624729743) (lf 13624729743)) (node (lf 202317522370664) (lf 134153572876356) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 9731956877) (lf 123151745089571) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 963875879145439272) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881991) (lf 1130537660177088582) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224719085) (lf 8560262128882793775160) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330573028832560988180) (lf 107214598111286) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 918829986596061230) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 1153022668803866632) (lf 1843423) (lf 1843423)) (lf 3359007))) (node (node (node (lf 4630683653) (lf 3539291) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 9297933711458680799248) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 140747891343368) (lf 57729259970569) (lf 57729259970569)) (node (lf 860261) (lf 91269531746326) (lf 860261) (lf 860261))) (node (node (lf 1155085) (lf 963849490866135056) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 7527082313574408159256) (lf 12282405043) (lf 12282405043)) (node (lf 5436448785) (lf 1130494776941264932) (lf 5436448785) (lf 5436448785)) (node (lf 7852564533) (lf 17181573200) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 107213927022636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 783720897994670124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 140754334449752) (lf 1777753) (lf 1777753)) (node (lf 141304157438144) (lf 8560226106682844512324) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 972878684850651272) (lf 963875879145463872) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8389107757) (lf 918833285130944564) (lf 8389107757) (lf 8389107757)) (node (lf 9445746397716005191888) (lf 8560262102494514708488) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3408241) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865973856059428) (lf 7527091316375616405520) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162629) (lf 936833944174329870) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501035) (lf 91270471270436) (lf 8389501035) (lf 8389501035))) (node (node (lf 112709673787525) (lf 810737553325326360) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025198314593337380) (lf 1134990677303164952) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1130531060959739942) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 135255903092846) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 810743601377476654) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 9297978762848117375020) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 1152998479547695112) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 8707908146763358076998) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 123158389325896) (lf 417827) (lf 417827)) (node (lf 21475369016) (lf 1008906378532159542) (lf 21475369016) (lf 21475369016)) (node (lf 1990891) (lf 118756651761676) (lf 1990891) (lf 1990891)) (lf 3277107))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 8265105194513416765456) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 16845553686) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 107764488110136) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731956875) (lf 94568939094056) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424759956) (lf 95662343831592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990910679371776148) (lf 1130538758749208632) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7852597337) (lf 1153052357497307172) (lf 7852597337) (lf 7852597337))) (node (node (lf 118209782161559) (lf 878301994975412276) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717040857240) (lf 7084360467899201519662) (lf 101717040857240) (lf 101717040857240)) (node (lf 1663131) (lf 129751499767816) (lf 1663131) (lf 1663131)) (node (lf 3178773) (lf 9076897081329353392216) (lf 3178773) (lf 3178773))) (node (node (lf 125906229502117) (lf 1135024764781297750) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 963882476215304264) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1153052355886694412) (lf 15906709733) (lf 15906709733)) (lf 3522881))))) (node (node (node (node (node (lf 548875) (lf 3260741) (lf 548875) (lf 548875)) (node (lf 8412526040113556504708) (lf 6346364587667236257808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931077) (lf 8265105227498765598796) (lf 13758931077) (lf 13758931077)) (node (lf 15906676933) (lf 108861181181966) (lf 15906676933) (lf 15906676933))) (node (node (lf 22541129293829) (lf 3359103) (lf 22541129293829) (lf 22541129293829)) (node (lf 1360147563759878182) (lf 810731499300388888) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 8707854109071898132676) (lf 1107970730551590934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909419) (lf 129754720993336) (lf 909419) (lf 909419))) (node (node (lf 783705509597364358) (lf 100066497314856) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772698647) (lf 98960878764072) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1130522266879852612) (lf 1761367) (lf 1761367)) (node (lf 1693418338862825528) (lf 8707800042780114944038) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 963870385950048390) (lf 918833290969448500) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 417835) (lf 9297969756748374245422) (lf 417835) (lf 417835)) (node (lf 794717) (lf 6789140484234552836104) (lf 794717) (lf 794717)) (node (lf 3211543) (lf 1153051262549065832) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 963849490866176016) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852103) (lf 1130511267736879112) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 118757188632596) (lf 16577798375) (lf 16577798375))) (node (node (lf 79174032212100) (lf 810737552788455440) (lf 79174032212100) (lf 79174032212100)) (node (lf 12953428113) (lf 9297933715856727310360) (lf 12953428113) (lf 12953428113)) (node (lf 999913480043151502) (lf 15838961772) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7852679219) (lf 127556637229126) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697043081) (lf 138551552344104) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107859607) (lf 123151745351720) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 1130534362313244752) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345000124) (lf 9003056044246666379320) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119307280507017) (lf 1008906383028650038) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056347) (lf 8265060175009817395246) (lf 2056347) (lf 2056347)) (node (lf 1585320401323098192) (lf 8707745983091911983112) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 7895990169053459496976) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485877828) (lf 16845471756) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638249700) (lf 118757322850326) (lf 15638249700) (lf 15638249700))) (node (node (lf 3020038157) (lf 1008885487811190800) (lf 3020038157) (lf 3020038157)) (node (lf 8929043885775664726162) (lf 7527091320773662916632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396644407632368042000) (lf 1071946881670430756) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443662517) (lf 135254426697816) (lf 16443662517) (lf 16443662517))) (node (node (lf 3556974613) (lf 963864889196724268) (lf 3556974613) (lf 3556974613)) (node (lf 31339772813353) (lf 7084360466799689891884) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401625) (lf 140753058881640) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 1153040265016705092) (lf 3195139) (lf 3195139))) (node (node (lf 156136825651220) (lf 1135012667535679552) (lf 156136825651220) (lf 156136825651220)) (node (lf 12685058221) (lf 8265060178308352278580) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214430691536) (lf 8781713103371979554824) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3244331))) (node (node (node (lf 4764917767) (lf 3424627) (lf 4764917767) (lf 4764917767)) (node (lf 11611234445) (lf 7527136352371890192400) (lf 11611234445) (lf 11611234445)) (node (lf 100344827939109294114947140) (lf 1130493676355878932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389500973) (lf 130852890460196) (lf 8389500973) (lf 8389500973))) (node (node (lf 7527046280383705464964) (lf 83567715835928) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740181) (lf 9298122867041077215256) (lf 101716973740181) (lf 101716973740181)) (node (lf 14161584277) (lf 140754334040102) (lf 14161584277) (lf 14161584277)) (node (lf 135805928259798) (lf 6789149506826970382372) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3691175955) (lf 107214061240366) (lf 3691175955) (lf 3691175955)) (node (lf 4362543145) (lf 9298023798844391161900) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 1153002877594271752) (lf 1810635) (lf 1810635)) (node (lf 3195149) (lf 1153040265822011472) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 963882476215304259) (lf 1351717) (lf 1351717)) (node (lf 17248559293) (lf 9298167919530025418806) (lf 17248559293) (lf 17248559293)) (node (lf 8929278100447367282850) (lf 135249326424076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277113)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 7084234350616960499728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664485213765386246) (lf 698134917183275016) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 130851414065166) (lf 15369543845) (lf 15369543845))) (node (node (lf 40134926016521) (lf 3473791) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452267) (lf 918817891967893528) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898083468) (lf 12349300792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 17181376568) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898505) (lf 4832387112) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258023) (lf 100060390408232) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 1130538759554515012) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072827) (lf 1153049059096592422) (lf 2072827) (lf 2072827))) (node (node (lf 48929945346069) (lf 1008905279020367907) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548459) (lf 8264961095818015064110) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 1153011673687425032) (lf 1843421) (lf 1843421)) (node (lf 3424537) (lf 1153056760107286632) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 6641602564839673528336) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964745) (lf 1130522262853320712) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 17181081620) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 864780748316999696) (lf 1006739467) (lf 1006739467)) (node (lf 105564794618000) (lf 783709902878392344) (lf 105564794618000) (lf 105564794618000)) (node (lf 1071978770662473870) (lf 16375832692) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577896691) (lf 135253218738246) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 810742501865848876) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 1135019264605519912) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 1044953871208480856) (lf 135804116066455) (lf 135804116066455)) (node (lf 3129462) (lf 1153052358839484472) (lf 3129462) (lf 3129462))) (node (node (lf 119309428007061) (lf 105557948629027) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575917) (lf 9298167915131978907694) (lf 4362575917) (lf 4362575917)) (node (lf 123710025179345) (lf 8560181037701221892104) (lf 123710025179345) (lf 123710025179345)) (lf 3260709))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 810727102596153360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175328511995280900106) (lf 1130517865075179532) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1908966) (lf 135249997512726) (lf 1908966) (lf 1908966))) (node (node (lf 5167489029) (lf 1134986279256612880) (lf 5167489029) (lf 5167489029)) (node (lf 29140480991253) (lf 7527136356769936703512) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556881) (lf 140754334023716) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443547829) (lf 134155988795496) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268876947) (lf 1008900885470511148) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558553) (lf 8264952087519248678956) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 140754334613612) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 7969930297422576746566) (lf 3293443) (lf 3293443))) (node (node (lf 2342934) (lf 112155286896707) (lf 2342934) (lf 2342934)) (node (lf 12953575599) (lf 864791188845625398) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 78074720927756) (lf 1990885) (lf 1990885)) (lf 3391789))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 11611185293) (lf 918813493921644560) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939109294114897932) (lf 1130517865612050452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 108862791794726) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 918823944382414872) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 864785690750451752) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443449541) (lf 1130522266074546232) (lf 16443449541) (lf 16443449541)) (node (lf 135805122822326) (lf 8560118002699601379364) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 5838659591) (lf 963865988708352046) (lf 5838659591) (lf 5838659591)) (node (lf 106115288719541) (lf 1135001672419442732) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 91268592222216) (lf 1827019) (lf 1827019)) (node (lf 3293455) (lf 9003074071839315427408) (lf 3293455) (lf 3293455))) (node (node (lf 55528894308389) (lf 1135019267223158860) (lf 55528894308389) (lf 55528894308389)) (node (lf 581699) (lf 1135012667535720512) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 8560226075896518934540) (lf 7047258149) (lf 7047258149)) (lf 3522875)))) (node (node (node (node (lf 1138823) (lf 3375433) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 8264825971336519286800) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909063) (lf 10402988040) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 8707836058382994440206) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605864921497911300) (lf 734170311808974864) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226767) (lf 6420241640352802766872) (lf 12819226767) (lf 12819226767)) (node (lf 14027382927) (lf 13288824902) (lf 14027382927) (lf 14027382927)) (node (lf 7449944145) (lf 127556503011396) (lf 7449944145) (lf 7449944145))) (node (node (lf 1225023080250851336) (lf 112163272884264) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11437512781245968695334) (lf 1135007169977434152) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12618104419557713788950) (lf 1130531063107223622) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436585663037500) (lf 1153029269094957112) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 48929945329673) (lf 1135006073083625524) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564843) (lf 7896071250339426730030) (lf 1564843) (lf 1564843)) (node (lf 2072797) (lf 1153012773199069192) (lf 2072797) (lf 2072797)) (lf 3473693))) (node (node (node (lf 2483134469) (lf 3440987) (lf 2483134469) (lf 2483134469)) (node (lf 10920940896786378440740) (lf 7527046280379342618640) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120437257) (lf 1130534357481406472) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 8707908119275567382548) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 107212047974416) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 9297942723055982067736) (lf 3691421747) (lf 3691421747)) (node (lf 44535388905489) (lf 2097307) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679221) (lf 129756331606096) (lf 7852679221) (lf 7852679221))) (node (node (lf 14161191059) (lf 864785690750451747) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 6641611587432091074604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1130537661385048152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249042656) (lf 8707755023276515573828) (lf 17249042656) (lf 17249042656))) (node (node (lf 972878684850667668) (lf 918839888039215168) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499765) (lf 7896071253637961613364) (lf 499765) (lf 499765)) (node (lf 141302345474265) (lf 8560226073697495678984) (lf 141302345474265) (lf 141302345474265)) (lf 3211559))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 9297969740255699828752) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925323) (lf 140747891376140) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 1153040261929697302) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787531) (lf 774708756306296856) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864357) (lf 918817891968155672) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990867) (lf 1130512369261789222) (lf 1990867) (lf 1990867)) (node (lf 974951) (lf 135255768875116) (lf 974951) (lf 974951))) (node (node (lf 12147957909) (lf 1135001675037114412) (lf 12147957909) (lf 12147957909)) (node (lf 3825655833) (lf 7527091331768779194412) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509721) (lf 140753998405750) (lf 123709622509721) (lf 123709622509721)) (node (lf 3482023) (lf 8560262136579375169606) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 117660831105096) (lf 303139) (lf 303139)) (node (lf 175926223011896) (lf 9298023804341949300790) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990887) (lf 101164465455116) (lf 1990887) (lf 1990887)) (lf 3408175))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 15906218125) (lf 7896125277042280857616) (lf 15906218125) (lf 15906218125)) (node (lf 112713566560397) (lf 1130537656821645332) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 130853024677926) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3154239499) (lf 1008913529116033048) (lf 3154239499) (lf 3154239499)) (node (lf 134702322458773) (lf 1008900880973791272) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832672917) (lf 1071957876786708536) (lf 14832672917) (lf 14832672917)) (node (lf 7986815065) (lf 8707908128071660404772) (lf 7986815065) (lf 7986815065))) (node (node (lf 118207768879251) (lf 1008901980485607470) (lf 118207768879251) (lf 118207768879251)) (node (lf 864792845495992472) (lf 9298122878036193493036) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056403) (lf 114358336749576) (lf 2056403) (lf 2056403)) (node (lf 3440913) (lf 1153049062452035672) (lf 3440913) (lf 3440913))) (node (node (lf 88255274414891845003001860) (lf 1008923970718318659) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 8265105220901695832128) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1153040261258608652) (lf 7852564549) (lf 7852564549)) (lf 3440961)))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 819734300642836496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 747682759421771784) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 1153003977911222292) (lf 7986798663) (lf 7986798663))) (node (node (lf 84122371432583) (lf 774698303698001936) (lf 84122371432583) (lf 84122371432583)) (node (lf 8781505959233624260750) (lf 774702703623634968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681615) (lf 14496784472) (lf 16040681615) (lf 16040681615)) (node (lf 202317522370640) (lf 135253084520516) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 9731956873) (lf 123156241842216) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 1008911876090232872) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653084887) (lf 1130538759688732742) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304224653533) (lf 9002983986652628320312) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330573028832560988168) (lf 918834390481076278) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466523) (lf 963865983540854830) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 7305793433487435923464) (lf 1827031) (lf 1827031)) (lf 3408159))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 3154485291) (lf 6641611572038928285712) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 140754333794312) (lf 57730333810761) (lf 57730333810761)) (node (lf 860233) (lf 101165136543766) (lf 860233) (lf 860233))) (node (node (lf 1140957195) (lf 963849490866397200) (lf 1140957195) (lf 1140957195)) (node (lf 12148170899) (lf 7896017195049270280216) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 828752501791981604) (lf 6510223433) (lf 6510223433)) (node (lf 68727329300533) (lf 127557845188696) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1220629) (lf 918828887084204067) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 7527055302971760164908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1130533264412213352) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248813248) (lf 8707800059272789360708) (lf 17248813248) (lf 17248813248))) (node (node (lf 1269907) (lf 963877535526600768) (lf 1269907) (lf 1269907)) (node (lf 1024061) (lf 963869282075738164) (lf 1024061) (lf 1024061)) (node (lf 1013431976714764496) (lf 8707836055084459556872) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326247))) (node (node (node (lf 1543626759) (lf 3457393) (lf 1543626759) (lf 1543626759)) (node (lf 11068532857727317475340) (lf 7896026197850478526480) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 1130531059349127182) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 101166076067876) (lf 8389501029) (lf 8389501029))) (node (node (lf 112711552868493) (lf 878300893584719896) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337364) (lf 7896125281440327368728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564352197) (lf 1130533259983028262) (lf 14564352197) (lf 14564352197)) (node (lf 7986896983) (lf 17181818990) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677910035) (lf 819750793317302307) (lf 1677910035) (lf 1677910035)) (node (lf 31339638497305) (lf 864785691287486508) (lf 31339638497305) (lf 31339638497305)) (node (lf 761931) (lf 78074452492296) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 1153049061244076102) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 138546787188803) (lf 1351843) (lf 1351843)) (node (lf 12953575609) (lf 1135007169977581622) (lf 12953575609) (lf 12953575609)) (node (lf 1925315) (lf 127552744914956) (lf 1925315) (lf 1925315)) (lf 3375413))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 9298122862643030704144) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 1130494776001740822) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 108863999754296) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731956871) (lf 107213926793256) (lf 9731956871) (lf 9731956871)) (node (lf 9002839869819446395028) (lf 1008901980485435432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269854691476) (lf 140754334187576) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7852597305) (lf 1153056755543883812) (lf 7852597305) (lf 7852597305))) (node (node (lf 819738705199775878) (lf 864790095440904244) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105565532897432) (lf 810743595270570030) (lf 105565532897432) (lf 105565532897432)) (node (lf 9224371956932425629850) (lf 130851011411976) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195157) (lf 1153055659521900632) (lf 3195157) (lf 3195157))) (node (node (lf 810742502000967812) (lf 1135024762163740739) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 1008918473160097864) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 82472901722126) (lf 16443580645) (lf 16443580645)) (lf 3547567))))) (node (node (node (node (node (lf 548883) (lf 3293509) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 6420151563962208682000) (lf 1368103) (lf 1368103)) (node (lf 15369543813) (lf 9298122895628379537484) (lf 15369543813) (lf 15369543813)) (node (lf 15906676901) (lf 114358739402766) (lf 15906676901) (lf 15906676901))) (node (node (lf 40133852209157) (lf 3383707) (lf 40133852209157) (lf 40133852209157)) (node (lf 1360147563759878158) (lf 819738698689347608) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 8117504253868195217548) (lf 11007123492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909415) (lf 130854232637496) (lf 909415) (lf 909415))) (node (node (lf 1187857) (lf 107214597963816) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 963869282075574312) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 1130531062973005892) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862694456) (lf 8707836071577133973542) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1253401) (lf 918841538447507508) (lf 1253401) (lf 1253401)) (node (lf 172627352502314) (lf 819750794525327406) (lf 172627352502314) (lf 172627352502314)) (node (lf 8389369933) (lf 8560027915313891016712) (lf 8389369933) (lf 8389369933)) (node (lf 3227927) (lf 1153052362060709992) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 1008885487810969616) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874311) (lf 1130512367248523272) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 127553281785876) (lf 15638257863) (lf 15638257863))) (node (node (lf 83572078723204) (lf 878300893047848976) (lf 83572078723204) (lf 83572078723204)) (node (lf 105564794618000) (lf 6641611576436974796824) (lf 105564794618000) (lf 105564794618000)) (node (lf 1071971074081079438) (lf 16846258284) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7986896979) (lf 129755660517446) (lf 7986896979) (lf 7986896979))) (node (node (lf 14026940557) (lf 783720896249823267) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669479) (lf 138546787188776) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1130537660848177232) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513899808129212) (lf 9076843020541638803512) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119309428007063) (lf 1008906378532118582) (lf 119309428007063) (lf 119309428007063)) (node (lf 9224227824150015983770) (lf 9298077843139431333934) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556802136) (lf 1153029265873731592) (lf 193520556802136) (lf 193520556802136)) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 8264925050528321617936) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877768) (lf 1130504670935449612) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638249700) (lf 127553416003606) (lf 15638249700) (lf 15638249700))) (node (node (lf 5167521805) (lf 1008913528579162128) (lf 5167521805) (lf 5167521805)) (node (lf 1482805) (lf 8264961083723387158552) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 1130534359360454692) (lf 15101206733) (lf 15101206733)) (node (lf 16980549861) (lf 17181638744) (lf 16980549861) (lf 16980549861))) (node (node (lf 3556941829) (lf 963864884029186092) (lf 3556941829) (lf 3556941829)) (node (lf 31339772813337) (lf 810742495758942252) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 140754334580840) (lf 6510288969) (lf 6510288969)) (node (lf 3219847) (lf 8707908145663846449220) (lf 3219847) (lf 3219847))) (node (node (lf 156136825651212) (lf 1135014321366990912) (lf 156136825651212) (lf 156136825651212)) (node (lf 16980091061) (lf 9298077846437966217268) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 9003074032256896827400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309867))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 15906218155) (lf 7896071233846752313360) (lf 15906218155) (lf 15906218155)) (node (lf 100344237589254090412032012) (lf 1130494775867523092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 135250937036836) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891648401546) (lf 83567716098072) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702591025331) (lf 9298167903037351002136) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832836805) (lf 1130511270958104632) (lf 14832836805) (lf 14832836805)) (node (lf 135805928259766) (lf 8560036937906308562980) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5838659603) (lf 918829986595848227) (lf 5838659603) (lf 5838659603)) (node (lf 4362543129) (lf 918828887084433452) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 82472499068936) (lf 2056413) (lf 2056413)) (node (lf 3244301) (lf 8707908152260916215888) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 1008918477656555596) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559289) (lf 918839882200711232) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 17181016076) (lf 1876069) (lf 1876069)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 684626313029550096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736542807803314182) (lf 698136016694919176) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 135249460641806) (lf 1892455) (lf 1892455))) (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226791) (lf 963853888912687128) (lf 12819226791) (lf 12819226791)) (node (lf 14027415751) (lf 16845832248) (lf 14027415751) (lf 14027415751)) (node (lf 131407344877742) (lf 108864805060676) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44531361882121) (lf 13086818344) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258007) (lf 918834384642424872) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 140754334285892) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 1153051258119880742) (lf 2056435) (lf 2056435))) (node (node (lf 31337759301641) (lf 1008905283517022260) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548443) (lf 9297978763947629002798) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 6789149491433807593480) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 1153055660864077932) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3211609) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 6715389541134645952528) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 1044920334828765192) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 8707800032884510294036) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033287691) (lf 864770297789153296) (lf 5033287691) (lf 5033287691)) (node (lf 12886327440) (lf 7527055291976643887128) (lf 12886327440) (lf 12886327440)) (node (lf 1712209) (lf 16846323828) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 17181491270) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422740499) (lf 878300894926897196) (lf 3422740499) (lf 3422740499)) (node (lf 105015642742935) (lf 1008923970718318632) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 1130531064315183192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3129454) (lf 9076897063737167347768) (lf 3129454) (lf 3129454))) (node (node (lf 119309428007049) (lf 105564055601216) (lf 119309428007049) (lf 119309428007049)) (node (lf 532541) (lf 8264961099116549947444) (lf 532541) (lf 532541)) (node (lf 141302345490649) (lf 8707754990291166740488) (lf 141302345490649) (lf 141302345490649)) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 7527082309176361648144) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 1130531059214909452) (lf 1679563) (lf 1679563)) (node (lf 1908964) (lf 17181098006) (lf 1908964) (lf 1908964))) (node (node (lf 5167751181) (lf 1135014318145765392) (lf 5167751181) (lf 5167751181)) (node (lf 64324987412517) (lf 7896071238244798824472) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329734800) (lf 828753601303609382) (lf 123159329734800) (lf 123159329734800)) (node (lf 1135041812513980596) (lf 135255500439656) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12147925139) (lf 1008900880973979692) (lf 12147925139) (lf 12147925139)) (node (lf 4362543159) (lf 9297969755648862617644) (lf 4362543159) (lf 4362543159)) (node (lf 12691792317210438467608) (lf 1130538762373087342) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326211) (lf 8560226107782356140102) (lf 3326211) (lf 3326211))) (node (node (lf 2342926) (lf 112163272884296) (lf 2342926) (lf 2342926)) (node (lf 12819292335) (lf 7527136373262611120182) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 82472767504396) (lf 1876163) (lf 1876163)) (lf 3457325))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 15906218149) (lf 963849490866438160) (lf 15906218149) (lf 15906218149)) (node (lf 114912724082885) (lf 1130522263658627092) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 114360350015526) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973579) (lf 918841536568459288) (lf 1140973579) (lf 1140973579)) (node (lf 134702591025317) (lf 94562832187432) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564237461) (lf 1044936279022436408) (lf 14564237461) (lf 14564237461)) (node (lf 7986913385) (lf 1153022670682914852) (lf 7986913385) (lf 7986913385))) (node (node (lf 5838921751) (lf 963877534318641198) (lf 5838921751) (lf 5838921751)) (node (lf 101717107974297) (lf 7896125292435443646508) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 101164197019656) (lf 2056415) (lf 2056415)) (node (lf 3326223) (lf 8707908156658962727000) (lf 3326223) (lf 3326223))) (node (node (lf 29140078338053) (lf 1135019264605519939) (lf 29140078338053) (lf 29140078338053)) (node (lf 614467) (lf 7896125303430559924288) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 8707800028486463782924) (lf 7852630117) (lf 7852630117)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 9297843639466133225488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430036103) (lf 16845438984) (lf 14430036103) (lf 14430036103)) (node (lf 7986864231) (lf 1153040261392826382) (lf 7986864231) (lf 7986864231))) (node (node (lf 79791760605869319544422404) (lf 878285499884830736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040583343) (lf 6641602569237720039448) (lf 16040583343) (lf 16040583343)) (node (lf 16040845521) (lf 16845946950) (lf 16040845521) (lf 16040845521)) (node (lf 7315726417) (lf 129755526299716) (lf 7315726417) (lf 7315726417))) (node (node (lf 1225023080250834952) (lf 117658683621416) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11437512781245968695318) (lf 105557948629032) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 119311441748167) (lf 1130533262130511942) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436585662906428) (lf 1153030368606601272) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 48932092846101) (lf 864791194952532022) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564827) (lf 8265006131814288850990) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 8560117987306438590472) (lf 16980353229) (lf 16980353229)) (lf 3490077))) (node (node (node (lf 4630618117) (lf 3473755) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786378440712) (lf 7895981161854204739600) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57730333745221) (lf 1130537656016338952) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1153049057888632852) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 918813493921341456) (lf 13624500363) (lf 13624500363)) (node (lf 3557187603) (lf 7084360455804573614104) (lf 3557187603) (lf 3557187603)) (node (lf 6510223437) (lf 2097403) (lf 6510223437) (lf 6510223437)) (node (lf 8389566565) (lf 130855843250256) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 864785697394393132) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 6715398563727063498796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 1130538760896692312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249042624) (lf 1153030369411907652) (lf 17249042624) (lf 17249042624))) (node (node (lf 7969822186296669536392) (lf 918839882200670272) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389107765) (lf 8265006135112823734324) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474257) (lf 8707800026287440527368) (lf 141302345474257) (lf 141302345474257)) (lf 3227943))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 7084369458605781860368) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 10403037198) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 1153049058022850582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835723) (lf 878296495538143256) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 963853888912949272) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728659) (lf 1130522264866586662) (lf 1728659) (lf 1728659)) (node (lf 974935) (lf 17181802604) (lf 974935) (lf 974935))) (node (node (lf 12147925125) (lf 1135014320024813612) (lf 12147925125) (lf 12147925125)) (node (lf 35737953542185) (lf 7896026213243641315372) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272217) (lf 140754334695542) (lf 15101272217) (lf 15101272217)) (node (lf 3514795) (lf 8707836089169320017990) (lf 3514795) (lf 3514795))) (node (node (lf 319523) (lf 123151745351715) (lf 319523) (lf 319523)) (node (lf 175926223011896) (lf 918834384642572342) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892547) (lf 107761535320076) (lf 1892547) (lf 1892547)) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 8265060158517142978576) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 140754333892628) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930598604) (lf 135251071254566) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3154239495) (lf 1135014318682636312) (lf 3154239495) (lf 3154239495)) (node (lf 6936804533563976614036) (lf 1135001672419213352) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443285653) (lf 1130534360702631992) (lf 16443285653) (lf 16443285653)) (node (lf 7986815033) (lf 1153049058962374692) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615582834823) (lf 1008913530592428078) (lf 100615582834823) (lf 100615582834823)) (node (lf 105565532897460) (lf 9298167914032467279916) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728667) (lf 118756383326216) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 8781713147352444665944) (lf 3457297) (lf 3457297))) (node (node (lf 88255274414894044026257412) (lf 1008923977362178134) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 9298122889031309770816) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1153049057351761932) (lf 7852564517) (lf 7852564517)) (lf 3473729)))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 864770297587630096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 1130494775062216712) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 101165002326036) (lf 7986798631) (lf 7986798631))) (node (node (lf 84122371432581) (lf 774708755769425936) (lf 84122371432581) (lf 84122371432581)) (node (lf 12953444525) (lf 7527046284777389129752) (lf 12953444525) (lf 12953444525)) (node (lf 14966907023) (lf 16846094424) (lf 14966907023) (lf 14966907023)) (node (lf 202317522337872) (lf 17181474884) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 114908697059465) (lf 123151745310760) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015777091751) (lf 1135012667535654952) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 1130522267685158992) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304224653501) (lf 9076770962947600744504) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330573028832560971784) (lf 963870386754863158) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056371) (lf 1008901980485648430) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 7674728314962298044424) (lf 1843297) (lf 1843297)) (lf 3440927))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 7181017131) (lf 6715398548333900709904) (lf 7181017131) (lf 7181017131)) (node (lf 48933703852041) (lf 698136016963354636) (lf 48933703852041) (lf 48933703852041)) (node (lf 860201) (lf 107762206408726) (lf 860201) (lf 860201))) (node (node (lf 3020005387) (lf 963877532305375248) (lf 3020005387) (lf 3020005387)) (node (lf 16308936883) (lf 8264952076524132401176) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 1130504672546062372) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936101522781798452) (lf 129756868477016) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1677893651) (lf 918828892922937388) (lf 1677893651) (lf 1677893651)) (node (lf 9076653868811560468630) (lf 7895990184446622285868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 1130534363923857512) (lf 6510288983) (lf 6510288983)) (node (lf 141304157438144) (lf 1153035866970128452) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1269899) (lf 1008911880586788928) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 1008905279020531764) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942040) (lf 1153040260990173192) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375401))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 8264961079325340647440) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59929625501773) (lf 1130533258372415502) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315693645) (lf 114360215797796) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835717) (lf 819744752580083736) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025196665124454420) (lf 8265060162915189489688) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443449555) (lf 1071947981182058534) (lf 16443449555) (lf 16443449555)) (node (lf 7986896951) (lf 135256305746036) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677910023) (lf 819750800632234030) (lf 1677910023) (lf 1677910023)) (node (lf 3825639465) (lf 7527136367765052981292) (lf 3825639465) (lf 3825639465)) (node (lf 190221686292554) (lf 8707502788712033533960) (lf 190221686292554) (lf 190221686292554)) (node (lf 3293449) (lf 1153051260267364422) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 138551552344136) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 7896125297933001785398) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 129751768203276) (lf 1925283) (lf 1925283)) (lf 3424565))) (node (node (node (lf 13745036271623) (lf 3473789) (lf 13745036271623) (lf 13745036271623)) (node (lf 61026049810447) (lf 9298167898639304491024) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629957) (lf 1130511268676403222) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 114361557975096) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745239183) (lf 95668450738216) (lf 11745239183) (lf 11745239183)) (node (lf 9002857884217955877012) (lf 1135002771930857512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070428668052) (lf 1130512371275055172) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7852466233) (lf 8560118003799113007142) (lf 7852466233) (lf 7852466233))) (node (node (lf 963853893275631750) (lf 878307492533633076) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105565532881048) (lf 7527082325669036064814) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810525) (lf 135249057988616) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 1153056759033544792) (lf 3227925) (lf 3227925))) (node (node (lf 1026919682631049378) (lf 1135030259721961539) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940559313576148996) (lf 1135019264605519944) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241477) (lf 90169483231246) (lf 15638241477) (lf 15638241477)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p30938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143c208475f907a1d7a853c1a500d6029a19ec63100de106a19dc33b07260cf2852c5fd0c9540be0ea902e8f6f1edc3b5c8690ed5428e007800b02f94286005817ea13f075c096818b060a083c84ec1710f721e2642b87888603132c81942fd86020e2c17e509b8e5a42667d181cca12f16342cc85bca00b01ec80250958b361702849d09317720eec5a2509387620eac1d68b4e8307060c70f81951d01060e0c981991c4906060c180170301424684890931cc608b47415093846208cc72e50919af235bc1178d6aa11f077402481fca11b0da41b28ab6a117113c25246818262056233ec6810b9619f2844c25f210f21fc3e7c85f0f9d1f463fe87d0840b183410244e589ca15f2842c6530d1d420e05880e086471ab4367431d86460c741d350818b1a16f26f7c0c91bdd41fe1e78334a0fb172483dc5cb0d1d41e62b784a49f6b3ed414341f383aa00d412b81f2a0ef1ab444250758b3a15f2827c0b101c91bb638687388dd31ba42ea86ec8b8b0e1c82788768b8717142b085c2a0e722443f6c3870ffa1fb2838c31711161f8e43887e286671b9c37283330a610ca61948530a0df0f34347506d8162038a172c2e502b141ae0f08245004d415e02d905687bf0f7c39e480b860e083a3a1c75b0e86202c20746b189aa1ac27bdc0190bc93cbe310840f87da103a14bc2970d1d3c7e79786fd0df63c7a797cf2f0e023dea433c3ed00ce104235fc6bf0f5a215c433506985760e9a833c2ff06fd3c6e37986f11e3541960ef862f0bc9418e3d9875aa0c30e3c2be505f8b36129282ec0950f531ea482dc8750eb9416626e857c9047412c411505787da103c04a9055901621cc3ad503f8882109c6134c7599f20b4c63a50358bca1c3c357857c88ff180c38d8677207e11fc2769034a0a7188c323505180121e9c4398740a09f221c3f34ffd83aa3ff40fb504d9082169a437c3af07ad1d4e3a9886e87fb0fac1fe504b90e6202a824c5690af6121a823c307161941160ea81f2a08701ac05144df89be15f2820c06f094940fe301871b0cf219dc38d873504ea405281ec2e7074d40ee6588c9d0dea328281cc3eb0bd610cc1fe47ab8ece1eaa81bc44f090d40d639a90338b3616f2817c2d30bda00e40fa40b5848602d408240eb8d961c92073c0e7001a03aa2aec55d0b4d408e0b081cca0431b1c36085e48cd30eec33487189cdb16a42aec3d908db211c42487f888d311a42ae846c8a2b1454702cfff0f3d1c9e2cb872681570774021860b05de080a054c0ab001602a23a3c06b01511d1600487470e8937f6059847301c91ec62d4878d8e5e087e7d0883e810721c43c6407f80ae016402d805500a601fc7028e411cda0a440ef902f1d4a020c3198ead0dee39f41928216810740bc75281df2062087c73e83330dee3ab2040c5ed03e501fe087805700aa01fc72184951bf901fe087805900aa014c03f8e071cde0a4431a902f201a40c475983331cfe1bdc75c407f810201fc041805900aa014c81086350f6240c48118495205e40cc70550238c6a40c43d88291204640ce70487011c0540c60ef90308f630fd43d8502383be18d41488e0b204640a2818c3250439408e811821c89e7134c29944e389c613cc2be502f83be18a410d429b816a0a6c082502d85860e9a815c593091140a61fa86270835409e15d8336a04b0ec41ec502382f62a2a3f2c8570fc9408624a8e00a03f0fcc0ee8051004d4076269857c8efb164c2be452990ea1df2248c48f092214a42be501b8c1a01442044807907a201a80cc8750f511ec6291841a8dd7148437547518ea21ec205cc1bf0171405e1478289074d40562c7844f098e121a3acc7a50b521d64425479ba02a1e6a09bc13702f94056443883e82a705340a98026a027176c36750118b2613ea807d0010b5140360ef8635043d1d9e4348766900b0524402878190ae1e02805c58f090d40263868726a00f21d440050058c6a0872801c79110811f3643d87cca00321e4420482d909220b27ffc75310553ff6403883d0f5d3fee2cb848a905f200443a882e9ff31ae41db87169fef194c33c485d90ba1a727fac6250c893fce36c8eda9fe317f436785d50c893b362e486e68c9f193c37d86fd1d01193e74186ff1d79193632685c90c9d3b0e7448ec30e023b327f7c7571101221631586e690bb221444388588eab1d5442e4fcd87723f327f6cfa110ed3fae4448fe990f23f6e1da8fda9fcf0cfc1cd829c9fcb07840f183a69fc705ec0d94fe18e1a0f2433a87289fbf18fc34f4fdd844a399a7edc58b0d721c5a7ecc7550eee044a7ebc7f30f2321ec3c84fd59f820f527e9c3f707f215f27e8c0df03f209e27d6cfad0d413f3e09e86b309f93f362c586650e313f2e15d8fc984860f141d34fc78b1607127e2c35b0d720f547e1c7151f8321e43f94fbf8b161c5a7dec15503753eee3d387b390e61eca7dccf9d07b53ede44883d50ff71d643fd484d8e8621342e34fb58e5e22343ebc85f0fad3ece1e687368fa7221c3e94fb18262009a7d7c4d309f93eb642d887990f621e27d5c3d91f53073c7d3c7f11f4b221c3cd4fa3911e1e8e42487a29f43221c4424f9f87b23e7644288870fe11e5e1d783d9018a1fe40e387578eae1e5a7cdc0c5038e044c3b9c79110f61dca7ccc585075e07127cbc34d07b53e5632b83a10af9) (ReplayFast.packedGroup 6 0x5547d7417582ea04ea8b7c06b0346029a8b6c601040145662fa803b22b141d62699074a2d720243a881f4a2d3135c09d47ad8f5a1e040a45167a18a086c1018fcb040145963068202a2c71834100516184da08028afc06b034602828aec04303f9456e03680a0a2b3026c1ff5157808a02928aac47b099d454e01e83fea2a31854115820c8fc31d743ad90190f6607d4822820d041e0ecc166823d0f8e1f8418b514f8b3e1cf2275c059045643b2270c4eb09c143a603290e8a29b169c3e48840a2970aec17b51498c66086a8a3c4f705f1451612585e4a28715ac2b984a8a28315c42bd84a4a27f174c33b513d8ad613ea89dc6231069208e7978823098944e613d82aaa26f0f9c15851358f760842868c06321a144ce2c684faa263412c797512f8b1e1212896c14f0275218e01b8862a2571ab487f512987120cfa854d0a901f1449e02291258bfe1022891c03b0a6d447e254844f016702cc071510f80da0292869c62521b942a63b58748a07342cc2084fe78ada16f27cdc06d10a93e56204860909f93c6e05687449d871814880488780de40a243dc4a71017188c405445388a602e243ac3cf1fcd21ce80383fe90e3166c2ac48698a7e152c56b48658c5a106a408c811216d218e22e903890bf181420447b781f21edc1064857a066166c8884855852618bc10d48538b36422a428c7810011212631a841a908f063486943338c660cca41ec3b91f3513d631584f488ff194c23f483b8e223e52327c64f1d8520e61f9911e906f01a488748358bf6191a172c3ed215104ce09982e490671bbc78d408183aa0202075c70d01d507de0ea81f683eb07540fa440187d61002108c1d7042110461f68410841b075c106420b83ae082a209c3ed08251ff621b88348f4b1ff43d247998ffa1e623bcc7fd0ef11f6e42487da9043212442347ef909220823a5c7ef0e951d3e3f7874e8edf1fbc3b747618fde1d823a6c83d0e991db641e876c903f217c40f481790be205a3e1c85f0f851dde42f87768d5721c435547df90e21f7a3e0c8710f8120c643d88308f9321ec3e447c790f61f1a40ec87b10391fa644387e88573215c15c444d90d211323e2c8690f89209643488248ecb21d43b2474190e61d02355c8650d5520c643186aa8b8f21542e3482790a6171a40cc8510b8d157e41d855e8fd720dc2af47e99062157a3edc8390abd1f26419855e89a3209c268444d903211321c3c7eb070d1f1e3f4838685731f6c15c42418f8e09023e2c7c504811d2e3e4824080131d2c00447498e9200223a0c74100111d363a680088e9f1d3c00451218bb619e230cc0610c31425e2a89096a16f019c85b433d87ea0cf230ec42d0c3908160ee82048d631c3c35841f38be607ca797c0671e5d1c9e3868726a05f08bc817429b80e60a6a09dc1bd027509360f0824c8437077c10d421983be0862101c1dd040507fe0ee81fe84030774100421783be085a32bc7110cad1c9638687248e471c34391441b87ea106a162c1e3058907f60ee81fc8e531c343944fbf877a3efa204c3f3081114b6318852ca06301dc818500d80f6403280dc3f320353f862cb8fe0a23f11ec204511d87360e5419b511b804e175c10d511989a614ba3a3c11d0e8d445e38f873a85d30ba41d3511580da077c148821aa227115c2be51118aca12a2887c11d0141443608e90b4a21702b407c4835807620d2884c3f50a420cf2883c5610aca1292866c605219944161578fc905613f2e1e78fca8f7b1fbc3de50d184524342881c319074d44062278488a1ff18ac37250fd808a429a87dc5730a7143e622784a2843b077c10e821b0632405a860c1df218143de7eb83d2a1d30fb487444f5a15a1b92272c4f509c943d60eb828104190ffe1f583fe841f075c10750d183ae185486850f3864a0df23a1c6130e8543c60848094a1df184c207500583be4012876c02d032a025a875c101004d43a62848410906b0fac2f583fe905714442af882b10e220d2802c3252009430631990c0a1cf19542be452b825a06340b845278a56149a270c4e10af9127e24f857c8a5b0fd403c852d0835427e031909ea1cb164c27e44ab889e15f2253c4a70ada12aa3b4c8730ed1427602d8189025a4272871c44f0a314276188850f213a42da870c1ab0082029a3f3c8870fce0e1a246c5930919437e2e98646a1bb1ab4372440d8ec21fbc40983ed0819436e0d58502a1b3077c80250d78342029a281c041014113fe27f85630a0520062fe90528137200443a806701354356314880aa1a700ec09683ff02e21ffc3c1c8730f054346182820ea19b0fcc02590cca19f113c25450b1825a05c2408d0b1102143362418408a197120423a857c8a4f149c2be46198c32103a864c5910601187602d861c86630cb419883a6a18f0c841d3484f90ea213c2e350c583be0872861c627101717fc325409b901a3cba04cc1d700b2187c40540018132000404d50c1864e087285ec3eb217942fe12583a6a0b7416c40050bd80620ffa85dc1d70c3e0c4410750b98c52191a85bc1d70c42083a818c629206118761f6861d0a0e104285ac1af015109c6269853884cb09c413283a6a167401c40650b1907a1eea857c62b110a42b62ed868e8a3f09d424180e48a33147c28c857c8a6f0fac2fa83fe8a6b14d42b58536a157154c27950a98c3a)) (q (ReplayFast.packedGroup 6 0x1b2c17f5067906e00fc0208043008a15ec2b48129054a121c96a85c90cee419c38d80eb06fd419e1c7839d20cd4b5641b804100860e3c1ce92d50c06419a96ac38f073a19dc833801100264a041bf4837906e029a959c1bd037e4aca969c38f0ad219f433d86030e4920de0378837259e4502968cc89044a3282967c12901514a461379248a1db068c948915ea0b7416c87651a38c16468a3d6c5f705b21eb2966c6010c914b2e82984aca5933eec822440f8846103a963c04701c14b1609292c3807e029282ed05d20894b062bd8571037e041414c84a2a57f15ec2b481bf01ce03840258484a30f0a440398855230d4af61118094a57701bc02292af0ba2102295cc2ed09f94ade140861b0f6d461e2bd8571181e128a642c2251cbd316e1d785850ab9312e2c583bd0e3130fe0b786e1190930a67d383d6981f01ec8c34c0d981e3034084810b18513036606810d1895303e6078c3f021e316a95ad1d11f46408a428c851029141560c8850920a94ace2e785d1004d4a96302804525494a5e94b8c90a5630fd425152af837a06fc1f98045004d4ab653680cf146528660678a18a027404c33c47ab8f560342955c0cf1455104602d8410a553148c0bf52a78c0a4a9623c8408a547016c1168199012d4a861838b00a52b4a540f9529f8c16140294eca33018e2d9a94dc045008213ea94cc4ed05fd4a5e64a842119414a563d7875f00014a4e1fe905b01294a4619290a2a16314141818057031242c2947c521067134061fa84ac98933404230845b1891340662584631a0103ae2ca83c701d5459e31a807b22cd4a3617781fea517033c0e352898c0a180c27c47f58fc61fd2943c58523bd4a162c287c8a5070fcc1fb8484a5031b0c36485e4a4ff474410f85a6a4fb022408b527b8b0a49b293cc58524da400c2d352778b0a49b493ad0030b5149ce2d581130ef31de4425527189ee12322b6c5730ada14ca1c1c1cf04c31e6c2d3425d84c20e0c12e526f9f423e9439781cf0d0603b425650fb8b3a43ec256526d877203140e3526b889e122a934c7f307a93ba66c48ef504563ba291bc4c9206d21f63fd855e8e2b1ae41dd86650e2a21f443f87df0f9e48da933cf9d0e59490e2c89242a4cb18cc10c526389b604ea930c3cd0555497e0f3835f0c7e0f9c776525d8082029292dc3c30e6646fa92cc3c32011495e1df837307d149560398216a4a7033c12f4f878c7e3e1a928c59123e9493e2659096a49b0f2c1d3524b88ae02e2924c6070401491e2c58665246a1c62922c59b01fe433a8fdc13d23f5490e3999008a15b175485652418b0e1c6291fc6d9056a41cc396523d8b221ccc8fa523b877e0fa2383c70723ae1cb23ecc7d9050d48e630381fe8fb31e8c3ec51cf8b1a473a91bc1e704b60b6e1c282da8e571a243955235847a21dc43f87d30f9e1d54142825b044a1a6a919c1ff0c16181c3945231847a097a917c5950e4919a62c38668a45b113c242522b8832129a914c5990b81486e22b921aa44f084c83f52258e9a209a911cfa123a1487608e80b881b3036490e522186ae0f5290fc6890e5d48760698026a43703ec05c52199faa1c5a90bc6d102b60cea90ac3d524273f0438c47ef8b221c92232c7ef08c948462c68300a41f1f8c3cf520d8c121022905c62f0431482636c872d23ae1c12903c6d70e59481631f86a0a4070ef42c586590e3148063aa869ea3ff134c29851fd882a17928fdc6b305f547e615a86d904120c543f1888b23a147de36c8bd8a3eb132c84a51f38aaa40ca8f8c58d23df155c18051ed8c7e1c1242ec68910b947ae2cd85bea3d3166c265858d0b81217642e872ea10f19947e6908704b50e1e15a8209070e479e3eb8284a3cb14fc2d551e38e5a47867d181cea3bf05140e251dd9112476e43c8ff89f231b647c851d99fda1c5a8ebc753111547563ed888ea3a71b8439651d18db21cb28e7c5990aa216fa8e6c629043120b6416888e8fdf1fbc44051cb8c1607fa8e4c04f10bd176e30186cf0bb619da8e3c04d03f907460e8872d238b056c3688338a38718040ff51c183fe07f42e4800b043546fe1e5837107d146f63bb87a0a3770f3c881829ca0ab01642168621012e415420851b9808608027d8c0711f6146de310820c80ff17b4017875d0eb640643d9808103ea45441d9823d236d000604b807f000146de30a805922a2083c15a82870fae0e1a8d6c4bb235946d60839056a367180482944818096120420451a9805a46a28d8c049040146be1f083a6a35b026c1fe47a98f5207d28cbc04d232d454e2fc9152a357002c10151a988720ffa8b3c60d00a2459a8d3c04d0c160bd410151a58062025a878c02b00aa43c28d1c2ef04054686273919f891e467628d85170af91eb63d681f4a3370a048a851998bfe20e602588388fd7207c3f5449f8936127a8cbc601232b0bb4101519388a2195a8c8c2bb0671463e30d820ca31b05243c087b8a3170c14586421d80f60872831c61b00b20434140809520c60832439c09710e61d728c4c26b043a1724101820105c6098c80b83a7063e085a135c26b05d607f28c3c6350435461613183a68c33015430c90550125460e03680a6a3031d043b1c76301a145fe0d29042a2fb0c14543517b80c60c1410751798c16080a8bbc2bb079e0ce28bac5c9040145ce313864aa2e3) (ReplayFast.packedGroup 6 0x419a9c8c34f27214e7e1d7939d87b21fc47d29330a4571a3401390eb24554e6e25d8c048caf092c32b5399a6c2449a9cbc36f26070aec981530d8e7a03aa8e6c6590e36096c0f282f89c0316541e3930c9bff37fc8e68e00a72b1b2c7f05393875e449a986c6cb0e51268e4d1836f27260d041d883d70fe23e847d2920717c61674269855326194e4e1a083b127230f5c911d2230fe14e3e08592f0a71b09241d3538b894e436414e49a3a7060ec44d182bb07b20f3c9c3c7f1238b3e947d0872d238a07324d1c9a3270d4e262b1857309154e1e1d883d90fe61e443f88fa123a24dea9bac36507b5268e389873b196a4e0c9c383b107b21fcc3c887f11f423e94389873b078a093c9c1827b1d1a4e241a589a3134e162c9ba92f1038a073c3978033017a07340788685048204b43a65389a5f62c4a9c3ccb71f954e167f792f0a707041c15742478e22091c1d3538180d202929bfc665047a096a9bed3611f8d3f667ec87a0a6f74c6c5ac5379837606d403580a4a6ef02ec81553758fe61fc48fd937385661f9a875c10321d53f260de82bd1f914dc609e936f8b160ef49b581c4a6db0824735536b9fde3efa9b4c7cf0f294d9e0aa82f6a6cb01dc10d536386ce0d3c56353619fae0f629afcfa707b14d761b3935b98524bd29acc7f307b54d5e17e916309fd4d561b2836715214d4e0448d7aa6a312bc81b534f84760e9a9a6cedd1da21a4476b43a187360e341d09144a69705bc571534987360e3417c4d0187ee34029a3cac702c62f8a9a2c2f905f601341005343929a25442f253418cca2dc232bc4550cad4cfe15e8026a67b0eec2c5931b1fde1c6299dc7f30f224c6a99cc59309094afe2b4857b257e12228a2cfe5228a0e9a99bc2b307360c54103829ca66b01248b65333840e08da705cfd707b537fe6ff8e0b046208946ae932b1c014cc607981cea65f055417f532d874e3f9412385e4a5630fdc9585185a24e2caa642cc851e090b8e1e282e323094cae0368216a65308e405d81e504f14c9e1c28284a64b32d47e5532385c60e9a990c13d0d6613fa8b0c04922c14c7e0b781cca483198c920531d8c7e3b4298dc58b24d94c667e6858b1fde49b298bc6651dad4c5613c8243055d4c4e2ce84a8a35b13048d65087877a421a830c59720c121ce2108872a56f017c95b52a3885a4a8a94ac0352529087631a821c9d87113c76152e58bee4b92207c05b081d1c561af8714a3bf0ed48ef400180560002275c44309d5466e02c919a8a3f012c28f48698a8e21a2268c3f109a10ae60ed82b884830764120474b83b21d2a3e2c1d90f8911361f7844ca6230ee494552ff8b364bfa2ddc59b0b754bc61de92f0a5df163c977528d80de4b12617c127185d46de305928c9f8b019c8db42e580ca0b9278fc3b11f893c7678f86ef0dee1bd478e516380a2458a921c3c32485212603d8848840b014410250618e1a11e4237906120114c3e7d28fa1261b1cb40e686d102b614ca985c581096e16a216dc2db04b14a2e2c4928aa61316241eb8fd725154c1e2c283b50a96169c8019286a60b1fec81251fb877a162c3c88879038a47ec7df5303878e055436582faa6031b5c93392f6a5ff113c26384a8a5fb0eb41e952fb9f4a3e840e683090e59449e2c491269d873b0c24352f98b0a169a97bc36707b516ee2c784c70b75145628a81cc90a302b40198850a5eb058c0e652f38b4e087e10f872ca5e3162c0e352ef889e131c24441138976044a976c6750e4d45463ac81cea24f031c0e34873806217ac4398613006217ac2a2903907fd221e02c91508957221c2ce91270b26134c25552eb8b26113c83a52e98b721cd2973cc430212315a972c2d903e94b8e6488c9d083e3252970c1bd037e243c48580268a6f17e401e8536a2d7058463c45378a6e0b648b552df837a06fc47f8901004d3dee00d8f7aa5bb403c38c52db88f2406a13bc04904ed4b6638d918787ce1cda86fc0512521333e6568ca49973013427f4c21a30e01cc610483780e620da617c27508fa039a610c121106d30766678c2f183a08a46104c199972306460e8221184133062fd8cc0a1830aa407f812a9983437c96b4cbd99824b6c6174cada5ba4b6465e860704de1934650822b0466322464690c1251a32c43778cac997b32f496c52dda5b2002c9488cbca5b307dc60a4cef87ce32d266ccc8d04663282667d2d919dd32f63268cd8997332f41168227197132f666782231979336664382311941330696e8cd90446330296ec22b046232e2677ccef0456333a96dcc1d044a306296cc233044e3362833c17b036920de0df8291020919be0d080a084ef181c13b820083ef19bc0fb92d3191107de0fb8c8d044220da81dd03b045e08a465c503b997a0894667466f83ee3234650822f106d07de0fb81af0cde419c860903b25a717ec85c50678c9a419a337c06900da01bc3379067a5a220de2ed8c868cdf15c42bd913b0959176e021929083ef20dc0148045008600fc02090670b96174c969824f0cde19b46218c87192217e49678c990bb607dc3d7880710c6192465045db98c20b1c16c85db19594b4e41b803f00820114967857b0ad2121c33e8577196a1c6c2805067906e419c2bd80450ad200fc02092cf090e010c1c7839d25a60f9c33e837f0e360bfa96bc5fb0cf5419e83380a8a5ab))) (q (q (ReplayFast.packedGroup 6 0x36441b69411079e4f3aa22c0b527514cee99d83d89b2302d46c892b52889514608380e728563752a27d411077e0f349e752e7a5ce0a729f7c29d21b24fbaa26c73b0cfa3b5a6cac2291b29512e25d80c9022d512630085fd05f9511605a82c71b221b648e891e31112223c7d080f10f221e8c0e68165288a253c4a59447877a3f1c42892f0a88b1e3c98d54438c0619e2a20cfb70e5d492e124924aa87f1d5434d543d88aa41d2a1dc13716260d545484313a41e0c4a8f0d1e10e5d505617b9415040150e65519437a56a2d629e8c6070cf142fe9e8872e90c31c4485f47d18fa22182a1ac68b0d1a1792a19c5d30cf150c6341872e861f1cb418781cca85f011c02482fca85b4dac599501da7c62c4a6b6c593203935ae6bc8d6d044a35aaa15c0c5018e2dc2a14c3e71bcd509e41b803f002a0382a12caa301122bd2a11d2eb165d20b6416851089b7136c2be542197ea4bac5f8541f875a0f62a0ec2070669506e3cf94198106066a8fec4a9094e11548fe541793ce27ac01351b1a82a46c417b541585ee182c17d54138da214e23ecc0f30fb24cc29a2c2f90c0e4d12a08c0b5020e0aaa9e1d34f2785503e44787a325e9503638692eaa817039c6ef5409840e0cdaa03c6071fed05f6038817ca7870ee417c82fb03ca04f49e181c0a80701a405054018096420a9ffcfc107b14fee7e08fbea7ef1a247da53f1889e4ce29f5c63d0d414f661b4819ca7a7303c2534ff38d123fca9e8c757111d4f1e3bd8148a6d74dac98d53c3a6d209626c8d31916b1363e0628b769b07363c6c1822f1b214ede2ba856709f54ece3ca87cf04b94d8e0d88553030907ee9ec8d6f1cd608ac74140b5816a4c340fd5355899e3aea3b9c773022d4b9e86c84aca44f1cf4976515ba6c604dc58e50a3844a39aa0bbc177244d426e9aa8b1d06d22b4205ac0b503f60f9c07540b5853e02d49eb413786a60da456340b5a13607ec38683c5020e04dc1f090a3057602d48ad93b72122098c13683a718424b9c60a40b585760f14083833727f64ecc9e18c8d016a35bc13281091ba94f0e9ed93d127b104de1e283e903f6426c1c983cb026e4034905925526564edc848826f27e2496299bc62f0d1d426e99b93c307c24f7c84d93d6848f091c347509b8576426c9db81fb0e1a0f14083863f19420e9c13182f72122054488753c3a66e0f148df93dea76f18a49f55337a7ae457e181835321db1b6431f8e8b21da3a0a84dc2bb066e4fec368815b213543b631293d30dcd0a6e06381c283f74f0c14d90ed079a4edc1e78bd3020e2c740fd8ad10112058439d8d8122be393a0fdd3b7053643b41e693c3079e2f4c1c993c70e721b648e888891116223c3c887530f464cdc0e6815b02de2fd42ce8b1d06820f148f6863f0d660bfc0fd90ab1fea3b429e1d3b7053643b41e68b1d079e2f4c39c9400a71f0ef48935383a7ee1e7a9b8c6b326e143b68769382a66f04f4997c3bd1f8d43b614d83dd05360f2c9ef93d707c2500214dd40306824edc9ff829b163a4e3c1488293040e0f1439d8cb527862f4c87691d10db218fc44592090f821f8c3598235266e079499750ed820e2b4404481611b0243b4727540385364ffc39d8cb527864ffc9db873b28062f4a9c7d3ff276e0a6c58e8243278e1cec65a93c3280e0a74341872f1112223444787910eaa1e8c0e7938f1fbd501e07691e30db22f4aa02d0990e5d500e58e940186a63a329ffc29f05354ff636b8be2a7f70aec19a53f995224ad458953f7810606729fac18d1ac94fce0448c14a7e315842b284aca7d7191c1e293eaa7df113c25653e38db2478a9e8c1fb1fe937fe39c8ec6906f00fc051429ba7a24fbc9db83c5020e4fc45cb8b1d106e0aec1b78ad1011237fc60a8c17074e0a6c0798d5c9bff041c5cb93e301e61ce47084837963a2e5c103810724aa03cc62c883705c637fa9f8c36d07ce08643148ed10c7e4f5a9dcd3b91b294fbe9eb93d1020e0abc1f38cb507ce39e465b82e31cd208949f6c64d1da14fae0fd85fd05f1336666c8c14a7d318cc039821a826f041c09b8b8d158e03cc04483691c0635bc9f1c06927c6028209bc10706a639ac1048ab3011205846b78e3d00d604dc9d953e78c4a1b9a9f2c069014a4f8e0068104a7c3154c0da50a3a1464f7e7d18b8ca147041c7d18ab301120d440b08e3d1ade428c82153dda3a605bc84c53dba7b608b41138e5aa7b735b41108d6aa7b34f6411482271af14f6673982331ad94f5e7d18afc9d833afc76086911d794f563268e62a7a7173432353d1a7060f149e7c73507d14ece1e2806b276602829e6c22f1cb5456e1e2915b276707e49d94837906e315a9e5c68f1db94f263318bf0a78f4edc5fc829f278b3e8c5d640b5991a380c1d3807101693e8e34493311f461cba9dbc3d1276d4f0e3768fcaa2bf428c8af53c182c20c5a9ddd20b27754efe03b90faa77b0acc17b53bba01a495425353b99b1a08946e153b7820e1cec65a8cb7276e3f2c15753b793461cec9b1837d1d194ed631e8096a767010417b420b8f7a082a9d8c73f1d194ebe1d783d8a75b0ec438b46ed8dda32da9d5d1d116251f6634487d8a753041c15849a3a61a268a9d3c6d10e594e962ca87288e571b6439553a38b3a21224d1c9a3075e0f643f88fa1240e0554605872d0aa61b645f293a186de) (ReplayFast.packedGroup 6 0x2ccc14f9457163930167f691d093474c7c60545618ac2444248dc0c7180920c60638bc4903f4bc45e547dd8b2a40223ecc3ab28a91f2e1d793988d6b0ebca2b46ab8f1e449a234c03f01c50c5e2e4868e85bf162c4d141ef83de2bd216ec7f105b73e84903420b9f4a3e840e7872f01da082a0f7c1ef27510b361ad836115a1097e7d583d901da1fc47d28fa1039a1cb4397823f82b61b44341887484171a0c14e41ef85b60f3405a83b9018a2c240f78b1327f24eac80e82b506921b649ee923f1112222c0768b2f04761e443f1859d24da46140e083170afe4fbc09e815b2156154c269907709f907be98181ef018a0ee416d80b5020e0f9c10580e716564614a2886670f1e377c7d0871b0e5a1bcc6f1420b87ce248448e8b09079a0f0c3868597089e082c11f82d304be1f2c12e86590e52472c36386c1190e50d49758e650cae2cbc34890210dae398c3128e6684bf3e84418423f877207043c787950f2651147d28fa10eaa1f7c1c281cf0e5a1cbc90380ed0de61bdc3418b2f26260b7c25786aa84170f9c58483b90e1a32346ea908f1cba082c16682d91d124bac38d8b2f1d0a481c1299072841707043c78fa1240e508a0f8c6ad0dcd07be16d9303016a2c2406283b903de2cac8c285890cce12ec3c787950f2620f47d087770f9e207c3aa87df01de03c4a25825f08d200c41c287d903e21a8437b872c83e30f0c1dc922f05b907be0628921123a02d458483b90786165c39387250cb219ac33881ef24da07042ad81450282051c3609021152250d40f8834105a60d2412e8b1328ca1f2a0f8c60f0786165c39286b3123602d4584891f03e22c4c80e82b5247e482407780f10d6a08fc31d922483e3183c48d8b09123e09ec1818371042a51947968f030f961f7410581f083df0f0c2cb87250d661c9c32c80c5016a2c241dc83cd0f1e1e543c98fa51f421f3c3ef81cf039a097c12e80ed01de03c411d838503de1f6416e834128ca2c4c98f8309165e1cc42ce868327dd51967d083cd0e1a20c68e29207073a508a3ecc91b123e05140a087450f0a51ca35dc65924b10b6e16d8fa316810b6e05a82db170608f43ec46b58da620c4444872c8d57094c35042dba8ca2bf20f8c6850d0e1ad416d81f10b8e0b34369872d0d56222a35ac6b50d76171a355c2db0d5607c42e354739f4a3e840e692070e5a1b640b854718c4e1792a32c23d28ca1e74998546f976e0d9c55f5465818a5192a36cfa1243d51161d99444a6d348c49b4928aa45f1acc917546b8b2a4962a34c6590cce1c9c5e2546787860fa2a32c3b90f221f343e381c1059a0962a30ccb7196a4baa99dc3bd26755066a0c8792a8af3fa43f9945586b60f5a9b1c3bd26c551163c787950fce1f3c1c282c904b141c6370907123a51d3e0a081470e9d404e3019012a6074c0c57a543b8c02080aa1cc35f169950be7f69206a85b02d498c8b4ca8571a4c38c54118cb212329fec79911063f6a9e1c17b271b167485549a393463f6a9c5c35f06d22afa9b1c79110f23f1c16b8fbea41f162c907534585b23efa981cb33016a2c2435c942ca58f134c3688532a41f477c98d8aa2a3bb4e3c7f79240a2cb162c8ee91d0a1c71e440e250a380a245926c8c317241e07324d1c8810eae477a23ed0a31d0502d623e80b5020e268c1b682b09347041c05a82b1016a364423e82bb1346165c841c6cb2689268e6c883c7282211f41e783e92106041c05a870d0576268ca159451188651847f28861074e405c14683371bc2438c2ca9344a1c71c6c9408ddf0c4a1a446ee50839b224c0c23e49a3934603840df938c9347012402382f68d93039c6f346c38db24ff223ed44508fa519c1f380b51b220f1c3928597285111f623e86c3016a50eca1c80c51ba911f605a847d1b220f1c08380e70b2e519c1f3872488fb519ca0883cd0d8650eca178d91078e1c346468fe5282202d408380e728b24e34841859707360afc394867108fa50d49c546c38d861b244d180b516c6031439e8de68d9336441e3870d016a0dcca3386c90b2e1ca49a2839d057a055497582fd2522010c005818503611b266c88e0128ce0dcc05a8d9128560f1ca0883cd28a21c34a2b86c318864f0c15e815505fa458c948804309fe002c9b146c39b2202d408380e70b2e438c4d18bd30e7a36441e3872520121b0c3649464a1c736441e380b5020e0dcc87181bf073a4b1a871cd9128220f341b983c7020e02d407385970e1a4e3415e946928aa002c0a8803f037606c48718184a8d3041c05a94111b221c341e383cd06e64e3415f8fe501ce165ca2c94690e5219c4a1a5469816a041ca2c8d9128221b24a1a5455820e364405a80e1002a420ca08870d078e0f341b9938d057e0e6c7f280e70b2e0a7486285c928ce1ca423e9454a8cf1b2c6c8538da71a4b1a12dc3ad04b551964df89c32822041ca1a86d927ba478c5fa80ed0b3a47f423e84cea8c719542565345878e4d14394546191ea0da4490545f878e004c940945d85f6013417c52c7a58e46c2a2dc01500160392a2cc02100260382a2bcb5906a62bd2887c03f221d515684180e127160084a1a5429820e039ca159428a02310140ab9010a8a7164c24585730a0136466c89444a89f505402182f69b230efca0883cd1b220db49e74d919b222f94a278373256a2b9a6c8d445077e)) (q (ReplayFast.packedGroup 6 0x3b960568225256d3736085810d1ab1361e0378d85808602923cdc79b039935767038dcd021e3572130c26103990bae1759322950f2a1c1a78a889b07361c7728d85044a08c46c14ee59b0e08cc1148d829b0b36141158ee49b0f361c7738221045a360a773ceff0446365a6c3ceed1dce089c6c351ed8a96151c54551bd8296054487551bb8b064eb289dc4d320ea123c29850bf897e2ffa85ccfe5267e0e9a843c3b127fe4eb283dc53f15413fa62b984ac9faf14fc2a38b229f8f113c06e84c920553ede25993ea89ab12a42be84d528693bee9888fd7283d363e7db92068f43033c33393b3262117ee06783878cce4da21a2ce5d23863a0a164d43f1119097e7f482c9068a2c2412f8bae8627408c3d087d70d120824993831284bf0a941518b4d17061a24104823d04bd0d167f482c9054a0a8c6c78387171a2d041a281e722ca17ec5d643879fd20b2415282a31b1e0e1c1e193f920f63bea1c3c3871df704cc5ac4d8f8e622bd21c3c689076a263411e838717c91cc657e873116250b267f482c916120a941518b4d170626345e583c30d763bec8df8d8f157d3bee34490be9b1f1c341dc928b178a4bac9d48bc8931b1a241dc924685933fa46c7898d237e0f0c1e082a306be2bd45998afd0592222490f498d931a363a35dc5690d76333a6c7d40f1fd20a8c1528fc707864fe48438a9115462acc0f386890c7e3bec6c78ef6a10f3f1c1e18fe9054a4fe4151908710da2d04344863f1dba3b442ca913b24b1421e38683b505460a9457a8afd0d124ea43978cb5165e2224975879125162caa83dc1e70d1218fc77d8f7b1ded3f1e7f482a3054a3f1c5488aa3156641ec5734fc79fd20a9415183b5028a3f1c5bb8b3303ce39a48e38e2c9f8f3f1c3c787991f42220c90f8fcd168141ee0f39071847a421a7f6c667019e09722fdc3c327f21b6431f8efd24123bdc35985fb1fe90c4e0b083129fd3044c5138a531fd20a7c51c81e71fda502453f4fed94a6289c38a8a389fd3044c5238689144e18fc7688edd1ef7414c311907a9bf315140b1941b25e930be90f8fed24811f562c491de86270c4c81147318d120ad49e0823d11121e743ea8731039a0c4414249a39fda1c624c6d38b16120d8454847dd8fba4d1a418c60b0d9d1aae83b86ab0bc91d2e3a5817c903f4f245fc47dd82c24d2a166c2cd28dd1d2e00e801702091aae7bd8021020917ee2fd87228c4f19643ee45fd842e4cac03b81b08633165427c4265a3ae1c2212fc2850fae223439541ef82de41c2099c34523f1044e09981ef016a097c9768bc502261f2c5db411384be4bb4089425f816a2f2c7d18b83132226341de858b053e2edc7d583d901e203bc3f887f31f4a3e843c88879039a1cb4397881f038a3efc38c812d0d461a1434380c30cba4892089c0b5178a20c4089829f1705044e99880f3022507be3138133016a041c157824303de4bb41e48c2f1d1a0ddc7468cb7196a0f3c1d3831904ca0eac12f426597e20ed410586aa83df189c08382af04f604cc12781ef196e32d413283ab07b21fc43f9879110f21d2c05a91270bfa30223a5c4591f4a32dc05a89a30bfb162c91387190e2e4bc47e38e690cba196c16880bd01861f9c3a588090802428c74f426597f22f4c79693dd284107be0998627020e0abc6fc8341048632dc0f78cb5079e17f41d583d904be3eac3fb820705260a4418c87c31dba46ec13282731bce3b5c0848691046d17f65fc863f0d723f6c7688ee110ee17f485c820a9bf307bc1af8e8c985f0d7c0f7477381523602313c133053e07bc099862725da30bc3b9808d173e12ec0f78689076a449c31f92010f291dce25d83b5018e1dcc8934d8fa276414c2fe87228c4f04cc14f862702660f046c78371278a45949ef4d8f83de46fc746834527bd30be7d18ba48c4f04cc14f93c50b164ff48ef9344822746f40894133826607ae08383d1056107a68e59239211e08148e39452826702d40998bb7016a2d345848107285a2f2c06283c327f251a46c7863f1da239a46f392d30bf607a40f580e7185e120c73c86471d763a7c31391ad1d5d363e39380e71bf121b60f38e688d0349841f44133820e0ac40f78d8f0c7e21b41e1813316b21b6434094291da23b8c39386711fe91a0605a81ef1b1e50e474641339b1e21b41e181ef0c7e02d41e58fe906e25094551814528523b446c08e2d0e4e19c402092d31fea04cc340833e9fd3363ca33886d816a07bca1c8b770d723fa47ed886d110247b43ab86d926f6483ca07c3711d19363e0f780b503ce363ca04c3c31cd24fe68e592390e45363e0f781e7016a39a49fc9239262e363a9fccde7211e39a29f7c59d261d4f5e13a82aca06b18c481a53aba0461e7c3f193aaa78308f41d987c6a7571b6415a834727814ea6a079206a733133c989423f81da08fa9a2cfa315650c5e7fb8653062d0b2611e83bb0f9a1f1c164937e85071e743d087c70fae0acca048282a6834d04604866716ed4d063319340a5db0f24976530386b2382c8ef47f5856a0f4c3fa8314a45f0f241d349a397ca4bac4d15227a68a3f1a8c2c6070ced44460798c56a0ef007c00c8104a03b04f42804f2d877a4772744c34307a507be9eb8e891e5a2c740f783c9016a2c241da83d90fe61e4491391849e5b0a7c0f74e89816a2c241da93d703de) (ReplayFast.packedGroup 6 0x4ec05c801d014e02641c8839f03ba340c87081af1a2603648d881fc9a27010c2bc83a3014a487409d40b9a58a047c05c413b808602941cf857503ba009c09d8d568913010c05280990af2159c681916320360374244864d0cb2344ca518d1108563482a51c43d084a3452689cd131a5e109ca514d57813215e42b385db0252048c244901b1a07340c6ab8d13083a347a6abc431083e3442681ccff1a0610946824099874615e42b3839f0aea07741fa80992982010c6c3806f29be176c0948123023a122405c901b004e52f409dd0a721c204ea608c4ed1825026660894dd1aae341c80d809921bf15e42b390df2922122204ccd5729ba3044683856f07ea07742b387110af20e9430690351a864f1466d90a3296234bc04c86f11a81026616391a705de31c46788195044e0262a58cd5729ba4ba638692e91a8d355e608844108861c34a698d570dee1bbca5888311a4e34d49748d529aaf15bc1fa81dd0ace1c442bc83a50c1a40d43868d371a524ba46ab54d38e1e341468594d31a19342e37b86ef19ce20c468554c198223094a56862d186a5374a608c3098230fd4388870f03ba30442f2841903ba1c3c38883f51822179431694df086610dc21d94e329d3530461a54e383ba0fd41d1839f0aea010c6c3820129c6429c870813b004e036490d54e38252347a609d0e1035e0bea608d4df086610dc21d83fb0c16304461594bd1a4e010c03780a7035e1bf46754c118c16181c2f583eb092a538c029807900f601bc6098c1f185a30cc61b8c110c2a124c61a86510502539ca6b8c38a9cf075c35183110b8e53963de8210a9c7172420d860b29c230b461b85210dde30e2a70c1291b0d537e65194dd83ba1804a3846eb8e1e18c4375528fa1b24a3c4244caf995e1bf464753c58e221c3c1fa93c4881b103404b54d98a4a5362a6dd0072179536638786330dc9535e38794d2a9ab108489154d38c62148437250bd8bd642f2a68c43b1a0542f621d90bc90631c3c38682ef1061204638786e50dce1414181881093371b644cd48119022219aa38c7110e1e0fd4a38504f809209b408d904ea99f1c442bc83a50ade159c6868cff07ea40d2a66c6fd1a69532e9e88d16a9931a4476a54b18dde52c42768cf8a98f00ac0878094a98b1c3497494b0a987118c1fe409981321ee43f283070e1a0dac1e887371a8d4f46388870d27a15306388870d0d2230cc9e8c26f27a1469621d91a4a97f1b5c5c554bda97a34142198d1ea94f33b42158ce89aa3529c67d86fd1aa1529e37b94a6a97b10dc21e8d02a97734a4a5cc6f719d552de37b8ce6a95333f437b8d56a94b52a4a5254b59926108464b54b3a966109c2198cfea96734442108d02a94b529467654ab8ace15d4a5554b18dee1bd467654af8a4606940c054ad8e221c3c0ee83f30c1a1792a55c60b09f152a638086f519f5529e3778cf8a94b1bdc69b54a39a624a9468f5411878650426c2c06d1b0952863048faea93f12dc33192dca93b199c3328a789cb735ac118822b1cb5526e2c1946ea9331a243d85497898603cca4954958776199496e54938b0645427fec34f07a51df6227877c8bf317e47fe50d780d6010486b52bd805e4af2a48c26d22c5219e3108866a91f397473582231add523644488791895522e9b08f98a913499c81254878b26122aa42c58d09f1520e2cc91fea5874f7c9615481a70212b2a3fc59309f13ff67fe8400a8fb12f42618a6ca8f7199c57b547987861c8aa3bc54b0b5551d60b08260a8231ccc3924faf8b1a15447d745a38b16168c8008fbea51321043c8887925e2312c05d9410a1cf4a2433b871121cd51ce7d483daa8df0ec42d392f31082212c43c87fb275b4eb437983d6a8d30ec43329213283d1a7634e87551089519e1d5835b1b1d464e3359192a8cb19c43638728a0e708f4839921ea8af14fc2d35451876a07129bdd37b094d4b960fe81ff00161724862429b8b120a6a439c05b10e54a8e01792a2857b0ebc15e510f8246443a943c03925c9492e1da92868203040492546578d16195aa25c02f1cbd1f8601c87e080ff08ac03f484787d6211a96ec58325b9508e1d79422a88b1e342d3543f8a464ffaa1ccda1086636ea83dc54b20f550b61dd8716a8530ee40e342bd87720af288dc1df223550969888b50a84743dc0e34175829605d28a3d14705ed508627682faa8373fbc334540f8e32220441085a6a81315bc2bc84a89fd31674298456b8ad63fa29ffc07908354f7e00a800b01c14f263cd85a8a78b18d42f253b396a24f745b0538b809610229bdd31308354da61d78e6c8eb31d64280534ba5d6039a9a3c3c70e51087e10f85a8a68b16ac236c46d07b54cfe2318dd8a65b0fd4995c56f0af2128a15ec3bd16c9053e00782bd029e5052991c547264544b626b912ca64f135c0c253238a96283a274c2bf09d14c2621d8f38a5a70ebc0e352b787724c22940c3c725021ca2945c597090905d626b81748eb3406c17e41cb8eb2072a930c40900221792923c54717d1036e06d8026a25b0af489652258c0e46e20bac2bd02e91ac6022840889d31b14358447d88fa397217ad16309f60bd427c400d801a002c08244df89d2137a907c3c5265948063c89310a3f33d347b0842f1b653bfe6248ca49dcf0e4c1c482fe9b9b1c046ee4d5d9aba37346ec81091ae9)))) (q (q (q (ReplayFast.packedGroup 6 0x7746988d350c0e1bbc81a8d368bcf010c03084af013200741cc839f22121ffc2f390a721b2117463d8bd719160c4465945e7994e09dc62243ff86520184257809905ca34f2194c32907fe328c649804307320e7c2f390d90ffe1b7a426c85510630a44a0447ff80de442405390a7035e0ce236fc1dd0bce52ac9e24601835e029a2f3ccab00c2116c6458061095e026400e85e704522c822f3c1dd0e1e1c441fa862d0bca182c03780430bce029c0d78c8e87ff0ca41fa87110e1e07746188c350c5a17943058c370dde1bec61c94d718590ca634980618076018436f832907fe3454a708c3087ff1804a6e8c2720a604a41ff8d1886531b7c0308329007600746268cff1a2a0fac2f8860118a6465c4188c6b1a36448c3ff86470c1e188c31286291a32347466a86510d46075c4264c53807600749668ce907320e7c31286291a3a320c66a4c4d8dbe537a623c70d230d1b7e36f8c4700c119be035866e988f12942498caa8dbf01843488328894b00ec64b43ff80861a0c2bc856f29010ca601d94cb29ba0ca49e88d3c86534f4419493d118250ca669886fb0fca352a04dcd090c0e342ca67406180763444a6e8d2100c200ec68894dd1a420fd43888579074a15bc2b381dd0c1640d441894ba80c3349c37786fb1a52535c68f403b98de1b7c8d986df19260ca404c803b05ca34f42f8801d18fe336c1ff904f0136313a01dc6df18fe0ca404c82e50076102c2bc856f0d2e33741158c3300c2129204dc09b18d9310604c82e4987b02b406849118c461a3c408c29909491b7e205832926550ffe205857920f10b96388870d230901860218069023a029201dc03b1925013603090ee80770ca404c83ed003a1c44387870d03ba013401d8c3d0be21b7c30082e508b62cb448a891107fa17943ff860f0c461894349865b1a9e1b4c42642e58dbe180461e85f1009a00ec09e8329003a31049db83ff10621ffc4048ceb20961d844088c2b0086429c7fa8c8105ca34a2408c05b1021310609e8d128dbf013409e85670aea4a7c61e85f1009a00ec194809907da0074388870f0e1a07746208d2108b62cb448a891107fa196c2f287ff0d26183c3d98d3f109a41943158cdb1a861b7c85b4c41987a1a5c3098c3d0be20ca404c83ed003a1c44387870d03ba4584626869108c631b46928b2d122a24443ff865b0bca213431586d31a5130f619480990e221c3461e91851a4530f6026813d276e013409e83290132159c2ba85010c1620c461e801d1882154459084b716493106418860b08161c442bc870f0ade0e641cf8c410da21b5c48c86d916220cdc83284a29883182c388870d188209bc33f4c419a7a434c76a4c3d8e221c3434a86771a9a33cc6a487350dee425c8958ed4809b0ca404c801d18de013422e8b20809b31bc61e832901320074638804d1aae0bb430391c704da3142026d1a718a6013463382771882311a633ccf30dfa34f2629cd4b04ee314a026c04d18ee18048b08c6698ef0074638c45b164131be1948c9a98db00dca614c67a5223142620c6fd189d30f61948c6d187a026400e8b20987b116c22e8c7304ee3102194c3290a761f94194853b0bcf159c2ba84f886530ca42f38d0f187a1bf46764c3d9a1e179c19484850dfa33f2608c613081d219e02d802d1023064c04b45e79a060cce2428cb686530ca44188333090a354a199cc1119660ca4326801d0e1e121419985e70c26219c37286e70a0a1494193881119a6319c63e912300ca40e2433c329090a18cc6728329003a193424283330bce20461948831090a019c00e90ef101a401c63b45e79a0e31c489187ff2096179c3198f2f19b5179e38786e50dce1414193886719b50cce326801d0e1e355c17681ad238e179c2e4860706f61b941938505259e0ccc6838c311a7a336c0188867101a401c13683fd08c6313a199cc3d19ca08ac40843299822102c00e870f0ade15d46828d37106234d41998c6f1aae172437283290dcd0cce205870f0aea15bc199915919ad344e2b385750a01343e3268ca299070cdc113904698ff1c4414993369823320c6898c7f182131de6a98d0f29aa31da6abc04d2329344e3778d038fca34d2673c4c70e69320e32692e91a5d31fe41886d1298a52a2608c64d1821304e2428d4c982312146a386ef1aa51f968d393b68f731a2457d401d8c9a0072242c5b906d502662bc8567090e09dc242401d9946026400e8c97085e305a1b5c70d0e69036681f8c2b085e344200ec09900860074a1d80d90c7a345206cc01d2146010ca1d80d90842328a06cc63d1a0d007600e80690ade02642bc80d9094904ee86f901a81b34b3c00e80690ade006c04c87110af21c3c0ee813b0c7a345430080d90bc904ee00e8187058e0e64035806d0e1a0e7c09d842b084230441a083350fca0dac1c8839f19061ee463f47e587220e7c66b8cd30f7306aca10436b860a08a48688b150f721bdc3f2872d06d64c144484c1187220e7c60881af035650846734c118132159c2ba94a701564ae209dc13b194512262b78579095904ee00e8069013215e42b786012595036631184ac803b010c04c80a7014a00741f985cf0bae080c0948391073e340ca598c13214a02e668a8d07083a348200ec043014a029c1d1857907220e7c09d80b9003a122460890a2803b15e41d18043014a) (ReplayFast.packedGroup 6 0xfd474745b18af2107c21b83f50ec23a922d7c199140115e61fa8ea30bae173c32583f31d7a108474944c5807a17e218cc3f307f20c62252c0130042038a231c5dd0b9e47ac2c886768803166c958413b87ea0fcc09d419987ea0fcc252819902771004231813b25c6325420e860e88c70fd464b84210ec2328a09dc46307ee0fe4262813b0b5e16d42be413b87ea1d8409d44c587ee0fe42d885b70af9118e20083f51d5e1f9420f860f1d8d100626283f507e6324c74f8e8f192210942bc8e92833312941fa83f310061d840cc8e8f1d223a54217842b1ae23a4c20085ab108221e47df8463035e1bf473d44638036004c2f3440183320fcc1fa8e8f094a200c3b08e95085e35c47488401025215d2200c19907e60fd474784a50ec23a542158e93085e35c438982c708c638840a2840111ea06bc73d4463804a004c0d5815888030b1c2e785e107e60b5c3678e9a83331294401876100360664211841f08423acc75e8d790dee3a0c20080bb024a4bc486d87910f32389c42088830b563efc16b8574880312940cc842110061d84759841f1d7a108c6bc86f71d061c4c012801b002600846ee803708c617d486d917f0146389c7238187025a100442085ab0aea505c16386de88034d8c40284008beb12944018761033210842118d7902523aca200c8791f7e17d420044638bba173c22c84630cee3b2237bc01b00261bda0ccc4a510061d841fa801b00263a84752843b086e35cc75181991cfa1bde0d785e78252028a0ccc4a507ea1d8475284371d46325c1f9929707ee066426f86f71d5a14742f3419987ea1d840cc8ea4900712943b087ff87ea0fcc3ff8e8f084e3a523ffc41d08663a923f2c3f507e63a7c20e8eae8ec3175c2e786448dbf1c4c2e785e10d9e0fdc1f983f90b261404245813d0cb2174e2e9932e8c4b506c988461d83b2076c3e344658b161194625460f8a5e326464d85791d75182e2cd8fd28be30aec1b691fa898b17c426283f30b6216dc6498c911fa517c61f98e908bcf175c2f086e48af316d42d78fd28aeb231c05a89928a13118474b44a58aea276c284858b07e60fe4252879d108216a425785e70af213e22f3c3f5220e03b40e745d39fde312a2bac50907e60fe42c685750af34dc427d457587e60fe4a424509877a004c1f980210a7614244e78575116a038c06391270f221e64420888325f2312c4ed85790b7216d42d78c49188a3f4a2bcc3f31bd2315422d85791be115d629d8509139e0ef4920887711021d5c988893b1f42487c15089648a5f16e465a85788a13142425785750af214bc4ed45798b7216b42d98cb71fa515d625785690aea276c2dc8cb48aeb162c1f983f90b4e168c42086b30f22407499745098b160fcc284858f13b64a242d3452f87e616ac2d188410d661e4443c932f25e2312c09e80bb0cb2514a284c3f707e64a0c24386590176141e9c28c4a898b0fcc74f44a590f21e441f98fbf26424cba18fc31f22050ffe2e485d30cf502460848090812b0154086844101290ff602d802f20b90cce1dd86650b061c62183c5f118d904ee09d8ebd1d62109c75142ef85de39042858eac85df14242838e4c85db3e5427d42e5825a41420ccc6fd1d5504ee09d8eb308563a8209dc43d084a3a92030c4af094d012631f863d164900ee2c89410803b04ec030801d1a3e00eca5690a3033233ac1778d270df61bc402441998df21c04024cd290c4a348200ec03b21460074177804903320dac3268cfd0e02351a024c0490333131c0cc4049827601220ccd01b007501261b58d3a803b00ec09d801d0c1a355c2b3857509f9007601d90a307220e7c17d81550276406c02482e505da5294967813b003a0c1c1198a8b03325332183c03b295a18aca7442ed8e1a339c67e40498076428c1c8839f05f605548b192db259e04eca56860f003a537431186250c5201246118ce919e633b467b8cfb19a20fb4328861d03ae203467c85ef0d46213a024c39f073218943148337060e01241768b0d15161ee41a6829f162d0c1e2b785750a5e307c61c8c27185a0c1c2838bd885db18a4312822719ae1be467142e59a8233c437f8d2e82770ccc09d803a81370ef47ea8c4a8133167c39a4061807612bc09d40498c4618946a78d330df233da01dc061095e129401d8c0f00f6213201dc049094a537401d8061003a026c6838cdb006217c422d805907fa200c40488250ec2026404a822719e21c34262859f1a8e0f9c39d4099894a537401d8061095e0264086810f18ba413c627409b80921a5c0304049894a53741fa803b00c212bc04c801d0e221c3c0ee809b0bce342469e803108ba314402482e51a9218b42f2860b1a960ffc66e822b00b2413c1368c5f03fa043404a875d200e448c37e8c7305da33ca1ffc5e7094a0b946a4832980f62152172c5e700c212941728cdd181e1a0c257883085cb179c030809b1a12117462884a529ba34f401d8031095e026400e822b20c6413c62f409b894a537401d8061095e026400e857916420b9469e822b19ba303c31a807b10aa0a449bd403b813600eca6e8061095e026438885790ade0b9468b86931222346204dc03b192e0184257809906520ffc04d82e51865179e03084af1881026e01d81dd0136179c03084af01321f9436f86fb05ca352a36fc3f50e2215e41d2856f0ace)) (q (ReplayFast.packedGroup 6 0x1e36297851d01ca12bc01083f30bba161446788410f2220fc7d2926d0f1a167497a8948900b04f40e2478d8a5e14742c288cf138620fa2eec8d724ee225a090c52f0a3a0fcc07284af02410fce297851d01ca12bc01085dd0b0a233c420879107e6235c92584c90f190fce297851d0b0a039425780210bba233c42087910b2a0fcc1fc83b92852071405d813d0a023134477898311d21c6c40248ef8bba16141dc81c5027a213c29d93110f1a264c47748cf81ca12bc29785a90a3917762c285dd0b9e19e40cc895711ee233c3c8884128ed233e988942913e202ec4c148b586da464244dc59d0a71200e9dc822304623c322f0c5cf0bc20fcc48847ff9bc2399412b8ed2858b03146f34021804214bc28e85d70b9e191ca2c82c50ffe23f444d80c524f237346ea47ff8bae173c32380130402006c05290908ec31b6410f42c586e20dcc1f385d70bc21b9c00985cf040239a477186d9120d04862c2819924ea233a010c0e5095e0fdc1f981290546049c09083e70042314447e890110ba19643338ffb1229008609083e70036009400980210546446c07281290b9e080425785d70ec219246c141218036009400980210546446c07281290b9e080425781210bae191c16288fd12021d8442e83c30cb2199c3938914858b00942f08d83197a0dc41b982c512651d8647e89251202199442e467f835e068c29a40e581ca19fc3b0893b13d602ec297851d07ee0fcc2c283b90332071c4ef879525161f3c32c9231054625923b0c7610ffd19fe1fb83f3090e276c24645e78a96169a072c52f0a3a039425e880281cb179c75a85dd25ae17742e7867b0bce0fd41f98f511e7a3d9c21080e507ea3d441f98f3d0842173c012801b00260084151911b0402321448740e5939e24ec009802101ca37bc45a45e78ec21ffc49d8667139d048624b83f526561c3429781210af21474257893b292a277a090c5e718aa314c2b3870d07ee0fcc090867f0bba173c33c467fa8b2122a2f3cc530bba1c342e7867f0bce304a62ac56f092e3402629c497265924ce1ee83e3054624ca297c4630a5e125c2004a0186ce508a4d1c9a30e5d116e22e845b1bbd276e2ee85cf13b619ea2f3c5e712ae199c4f8498387ee0fcca43492f9d224cfc75a481181ba405234ec69d0b551e362ee85cf0cf638044974497892e166c28e89830a761a0c2fac5852889125e2eb85dd0d1e125c1fa83f71021125e2eb89830b9e0fd400d801307e6125c3c685b90b66131c2fa870d1fa60e3c3229009195a314a2fac5b30b7217d45008fd30bae173c32283f507e652d4651478d93061a0c257878c98a74a5c970478d8a3a14ec3c685aa984f3e843974a018bae173c1fa83f30c8a4a5a2fdc3b90bf527de31f8df693870fd41fb926e9307118c28e85790d060fdc1f989c3094a1cbc2c285970f62222425789830f22121c61380bb285224ea4f5c5dd0b9e0fdc1f99459090e12344edc5970cf1270e231851d0d061614231851d0af2273c25b87b09353031c6f349938b0a24823ffc7ff07ea0fcc7488ea108423aca4bdc19911ed24ce2ee8021074e0a94126490792f6241c0f38932930f16149b4480587e6201474f4983898612f445a4977896e51f2467c8cf24f6255a4a8d201108123a647489830a962482497c987262224ba4a0d1db108124862d29003249523d61b683e8833705140cd48c792023e8c44d45af87a24c322bad0f7038914764a085dd0bae173c1fb85e107e614744e183af033228042d78575118e0d6c1ed87f30f2207140e091270afe02ec06289eb091619d49a145af8a3a270c0cc8a01075e25042ee85d70b9e009400d80130bc2008447a87f30b5e1e449a181c5184e1624a0b48f587b60d9449045af8a3a270c1d7894107ee0fcc3f987f70f221d540e281c1262215fc05d89eb0916121c32c84af27d6276a28ec51d07ce23d228ec5af12ee14744c985dd0bae173c34786891242191c1af863f1e4516be2d788f58a3a097a2d7c51d132624841af85cf0026080c2eb86470c7e0f9c14f8eed03ce254228ec9210b5e0fcc1fc815511ea0664500870d0b2a380436584f90cb2333c1fb83f90afa4ad49d489a913ee0aec1b683cb0a32147419c4c518bae173c00d80130546086c15286470402360a4a0c94111ea04f40a289930b5f31342d74c4f877e2132626c3f307f21b2c2ca850098830d947414c379cfa35bc2178e82986b1cf408941ef856a0d240f74c318dae3fac39649418bc2173c2eb89410aa6276c32289f70dca18f436b8ece985b13249454c2787ee0fcc33a80dd1ff50e4e1df837324ae0e4c152941497b30ec490c49418af2276a488c4ff0d9e213e1f983f90b2a13ea426c2bb06da0bea418c2bb06da20961e58334900b0fd4757876108423b42401c4b7139d1f9617f81ad05f11bde0ad86d10a691b7e9ed948e8c1712e42d445f98b1e131c81945f5939e17742e783f707f2277c33b8663194a35342be45b58cce377a231c57908c626cc1fa83f70b6a15c41d783d924de1fc22dac5f50b221c3430544638b6a17e423185c28b6b17e42da85c28bf31ccc2fac5790949179e3318665128112960cc89de88c715e408384c7139e12948f584630b22277c06386631bbd16d62bc84cb116916c61778e448af315e42da842b0b62175c2e783f30c8a3a522dac3f30b62) (ReplayFast.packedGroup 6 0xf3c3708903078e4cec4914c478fe64092481c35b120530e660f81eb020e30ae008801f01c230a60ef81dd1ba2374c1108dd4983f07ac0838c23188a310c60f82b0984b240c49185d10bc61b3c35c8de29847041c008801f01c1305e0848d80982723b44f19301136907ae0f58b06969f321c12b8ca483d7304c0628107002200645a78c1b014223540448c17182a307c0f58936983f0f2c1f18fe49837041c1b882b09827041c008801903ba077c05293da978f0f3c14e4b4f820e077c008801903ba0294a474b07818a23ea580c6cb22e12a1636c8a5e93e3527451a866314751de608a87790b5127ae05a8a7093bf02d451349db8f1e0a6a4eac0150016038a4e7cc29039924862c285491241271e15d836f05f5270e1d78f9e937b132488049b38d06129a4cdc73b1dad260e2a0816304c125fe2cd84c70b8125ee7dc920692df0ec490983d88aeb0ebc2ba49659f4a07324abc36707624d6a4a4c79110f24cbc7e78716927700bc11180592592083a499d2c12281249638685670cee19e413a9036923309cc7f24047806210d402c9292802702c40238012922b0bf48b19452922305141ac8e0b038122fe0c488be921f194c31685e0812301540158090920f21dc4408fa50eae511c0e749018f1e21dc47bd2f1189602ec32c92ee91df3e947d081cf0e5e23a6076868325fd18be2cc91188b4b1e6c2d242198c5e0a4c18f82188027004c7d848e38026498246ec013241d235e00992809163004c8de48a7802642e226ac01309a9226e0099434912f004c8fe46f7802643aa375c01324551b8600991448743004c1d041538026054a307c01320d5179600990208bc3004c2f240278026009a03fc05900fe19ba252c7350225047e08f938089130114037841b25d61022086c10d20ad121682d91a881b303646b9841f1ae1036621c842d1d1d02e665b860f1a1e22c424484a5090a229c00e839107320e7c05c80d90a5a148c19b94af0bc213bc17b84ed112e2c0444d8b0708821b8469440d981720e641cf83350dd6036427686f71a5210cc68646f78dee10cca5c46f789da52da06cc0b907320e7c19a86eb1aa102e61cf80d90c6e02e427680450732429c19a8d510e1a1cd484b86e8894b183c6878489114e0e641cf8c8b191e129444787a3039a056c37b44a58c1e343c24488a71916323c252872c8e8f160ca07448991c6183c45888dd07320e7c474806d1f36235c24481a50e8d23a630788ef11d232dc68788b111ee225c48094d91aa1240600e839f07220bdc0d88c7b1572305c0c48c6291ef00741cf839105ee1c3c38684850d9e180c47b48fd89e20be247bcc9b0d2e329a477c60f1a1e22c42788cae91d3238c65b860f1a1e22c446e863711d2121406c48e987320e7c03688d7034a43f496780b891c7183c45888dd05260a4424448dd873e0e6431a943f251d235e8a48339042d22fe0178057012d229e00e88bf114e32fa45fc01d045e08a465d48b58c2a427a458cd0f0c1e327c3808c8e914f08bc1128cd0914322843328663169122865e38667169d226e61c801d1836308c1cc839f183e0cdc11092a0912f007444b8cbf19920b5c632489798ea0b5416c8c68909f01b487046f7866a462a337c0592579183e6238cb68bc31784220843318491786a688c2a8bbb048c85a40b9a96602e22bcc58b2845049609288368a5f18d4a1f451d808219ba256c5c90dc912961cc839f0da20cdc8234497a6c2071a236c4d30aa213e2231c4c31cd90fe620a90fa87eb1c3439b40db83ce097206ac01301aa036a18dce3d1ade062470f419983322a241ad8a8483330d841b38b0280c3003c850401b83760c6c0d940138a5e147400d83f50332018429d86f70f1e004c2f0813d1f3101861fc806080270664009855302aa15e442784a480c3478c076806087f3066400986d107f2154c2bc899a87f3066400983f507f205ec44d440186de45da0ccc19923c603b420080610a5e14fc28e40618a5e1474396888f1042125c1fa80610b551006297851d13aa151c2ee92f28333006c297851d0dae27542a38199117e12fc2d5891906ca11b20ccc6d713aa14bc28e8547003617742d3884b0ff620fc7d0941f243e06644a443f78a7e4bca18cc50f1d450666150896e82770eac9104021875e3ff200dc021092e006c28e84cb0801006e00d8013136615e42a989bd0dae161429d92f2804b0aec8e24021804a008428e4025803604ec4d94021803622c400d8585098616a441f8fa11f4a125c1fa83f7039e03b4256859d240e26f2009c0130a3a118c30780130a3a125c45340138036004c97c88410f2200940cc88e311423e6444b80208333167c00d924b116a4c344bf40258036004c0cc897b116a271a009c53b0026152c4bd4013804a004c42783190d960562467c73d25d9231e2a588b586ce22862c288a08def3e947d081cd0dee1cb2453c4af0801228623685a68043008400d836706c225fa010c01b11c60d6c46e401b80420a9400d478d8b0a52622eec52f0b0a14722ebc3cb1169173e1b690268037008414f85d70b9e191c463801b07ce4c7200dc8c70bae173c00d821b0c8e004c05281fa87e7130ca4c41219cee3b6c1408e0e81cb152c93f40218a5e147407284af00420fcc2ee81210b0a233c420879124961e3445388a10772071444bc13d1899))) (q (q (ReplayFast.packedGroup 6 0x3b44518bc70db222a2070c0e3112a230c2c2896301c21a0ca228547116503860ee870d07863f9464380e30022007c632868911460a7c070889f1886095c667889892c7177c2ec85e3079a0f2c83788a311521b9c7f949118d123b7244ac73301c60f0c38685d903c2178c0f18911112a496c45486e70db235541d383cd11da228a488c0e30e660f0c38681e103c64ad465a924d1151240e65a8fe491db09ec2ef85d90d124f2a471c6e71f211f967dc921e8ec33f7473b41eb83c2077463f40e38ec2038c0f581e103ba130c93b893707921f9405d80c718f609e23f2c1eb01c6130c93b8937079216142d488410f22078c0ee81c703860ed409e92d512f91d8663e80e383d6038c4df83af0ec20f643f88fa5266225ca3b0c0e303d626fc38683af03be07843e583d913ce1fc47d2820b072e0f3c97589a5263e27ca0f5c1eb0e1a0a7c0838011003e03841e183cd1fca17642e881df03ba321c6218b070c8e4b420f5c0e303d63e8c4b941eb83d60f2c3b0810720ee03cc1f08e108ec3257c2c284c30ec107ae1e1870d0bbe17640ef81e31fca1f9434784c31952161410f86d103d60f9c19b48d19912315c1408ca88fcb1c341e18fe5020e41dc00880190d76444496f4645875e522a1a3c3b5224d07ae36c868912bd038e32287e511a21ccc071801103c2008c0ee88e302b207ac1e482790cea23b44da41eb804600440ac80a106f20d1c6ea8e1f018a07aa476c3af0e6607840ee8c1311da26144888c67079209e438d8fae91c71ccc2c885df0bb217442f1890318261b2c471846c92070f1c0f181dd25de17e480a871b09de0bfa322c8d10e66038c2ec85d10022116406387cb097637642dc86450812272c4d747e591a21ccc071870d03c207743f2899701420f2413c86751206078408381e30f96031c6218963079e0e9a481c1df03c226144da83ab28aa3e8c3f8890312d1265e2ec85e30dce26742ab85f9132d26762ab85d90ba219144ce80c713c5272e6ed8dd7086e37724cec0c71bc9265e2ec85d10c8a178c373899d13961b6431e8ece8fcb234439980e30b2217642f18c6d0fca1b9c4cb85551601278e6ed86f51bb9265e00c8023030a265c4f147e5878e078c0ee92ef0bf21c6c3f2499783be031c6e98de51b9e0c443e5899693c726749ee89e298db0f1c0f081e303ba02841b78c6d04f123462cd85910b7e155c0ee81df020e004400c80a30bb217443228c231216234431e808b1af12f1e0ef81e1178d038e0838011003e038407186751fc2113c2fc84c709da4a2a63fc67504f131f6261898692c7258c7d188ac98f719d44da4c7381e63f624c7c5df0bb20a5c1c481e103ba0a844c782790246049c6394c399212247461c891298ef069c1be4c738bb217443238c7318eb3b4c75b86971d9531ce2ec85d10c8e077c0ee8c2318e31a2447f4c6d8e360be24cac1df03ba39d473282251d95263e1f08995095e132c094898f1212261c48e499584ea26542ef85d9052e0f846364c6f834606bc2994c6d8bb2129c2b0801918da106c8f9873c98db04ac0088019014d31ae1d78589038931a63449404987312dc4c3499585420f841c4811b03c2077413c80ed1329263e2ec81df03ba263a4cac659120e258c48486890c7e0b26164872e931f20d46114907875e3eaa449c3bd0b06522c16c908683a7074c4be485187ce39e2379d2230041074e324898f132a241c2c286f30c92263c2c28893075e074c4e7942329161574a39812d0a96017442846f38de61bfc97949079126074c9b791bb10ee22047d2882118ba073c0e6805d025a241a324cc390c91314e3598c5298730f4461c4c67818a031c49f4c6583c2078c6548cab074d30ae2ab908093f723dc3f949ab8116111a4c4c1290b8525162ab85f890af132c42b49178fe21fcc3f3879104a250a2324c9450bc6176437281df03c619241a0835b06760cdc0ad8c2b0712245c4c49099240d245e0f181dd26cd1926324897b13f519262f185d90dca0ebc2e881df0022078c0ee858b12f6318c2ba86b30d7204f44c482fd05fe0e2448b833f22de19224a2c3af03c607744d583db0fe21fcc7d0879110f2481c4fd809b18c64cbc9788fdb0cb21acc09e80bb13120bfc97783c513c6033c4a249ab869e26ac4cf86d7291130e639b91ce926330e44984c63a7f60f5a62fcdbf1caa06247194c5d8a9631562c185a698a704f47d74979818a070246fc58524fd0d1e1a38979132e0d6446f4c518776527a2e2c23d0b8927b626e90ca92ab27b44aa8663127d313639786930b5131162ec85d10c8d27b6332866713d930e633289aa92ff163c4bf4c2b8032008c0bf4c258bb217440ef80110032077405286498c92308e72d8d6b1ce6088c7314c1f8bb217440ef81dd1cd239e411286491da123867348e8d05a6238260dc79110f24d8c9138e5c91ef1e4443c88f6904b077c0f1882492070f3c10548e185aa4dba46dc7c724d123563448e86868f23541a3834311c1235646d834d12f9036606c842d084a20e46ba42a78e7a40220f5c92d028a2352050c1eb020e077c008801903ba007c15388fb120603846e88dd30446356460d80a0920730ac47d42a783d607840f18c391846311462182a712120f2c1d383c3077e3092153c1eb183e308c6ea8c43188a30e408385d90ba2178c0f183d1054e) (ReplayFast.packedGroup 6 0x1ebc3d9875f041a19bc13d81071dc60f9c9eb8ed50d2e3ae42dc915485cb13b403240539c5600e4032804509da44340d790fd014e17744868edf1c1e39340298de5250e02b417242e38156399c032864d1d9e0b8c0facd7f008a07d2171c64d1d9e08941038059085e11047568eb9092617b43d387b305c608322f6c9af00c914a694384eb89da3b7a1d1c065196232cc9538ed50746093c12b8de5107211ec09384118b92516c6fe84e707bf467420d43a38c9a3b3c1128e2b0072081c04087a70f66083424982e3892a0482101c5c9081107d60d780a7259e01bc75c84271d5902ae028860d040232c410182e325223b54032864d1d9e3b8c34b8eb90b720f7a032c64d1d9e3b142088e8b0746193476780ab1d5a104474583291d8a01946bf8e2b005a17b411885291cee016427587e10eba1d6c0ad90190f6606cc0fa820f058e0c0c1bc83e71dc514a63268ecf00ca35fc11880ab1d5a10447458e2b1d8a0654221900503662a2a194c6150c2239dc1948eda882319344b68ece815738ac76280651afe1934767844300b602ac74582330e86219a055c64d1d9e38ac76280651afe02ac1d1ce6700a2468c43d40ab8682016c309840b032a110c01685ed0462025c3ae875b1dc6406482583e703ea104487482c705de1f8473b832506ed019676280ab1cce257c3d68ead0c9a3b3c3808e8b137e203c3c4880d0a523b8c1f38e2b007201148b78e4d05de14d40968065031a14ac5f48b23029208941d149bf8c9a3b3c309804521d245bc72647ad9d8a02ac733864d1d9e01140378cb119661bec76f8609014a10242448107023a048c3d6862d1c1e379473b8ee51db5257e022864d1d9e10ac21e8ead1d7201bc09480a4815719347678ec512be02ac43dc6fb1dbd1eb697588488c33186476d410d8852043228fccb3196212ac43d44d7a1863ab2240c59b0ef9004e31080691afe088c0098429236911d609687ac80ff44c4756401380fe3b3c0348d7f0446147c01780590bfe32c46598a211216043c6f2804b01621204204802708ea135c2be859d20523ab4898875b0f4e025c0098ec509de26be2768e2b250e3b7a28fc5ff085245cc756407f80fe3794058811b0a3e1a5c76a407f81da01a46bf8441021e1a5403f406980d204748ab46fd89da1bf476f49a5892a3ab24cfcedb133b124c75c499789263b6a4cad1531d39261627b8ede92fb1ebc403915292db1c04762496380da010c186495f8e023a2a009c195032238ac0098e4c92b70dc43744897881211de23b846f20b10c260968309031605c2443c3b126bd1ffe341828687470eac1d147f58aa62c023e9c01d22cd07ae1e481ea8f571634914462f8aa218ba2e7c3cb0b9d11b62c6846c809b109c02643958b2e519216dc39505b51bae00e8cc28d7f007466346a5803a33321d1c3430fe90e862ce889687330044a2f43858bb21baa171c01d05c50e061dd937e861b00748c442eb803a0baa16dc3a307410a5626492eb228206fc0de841701aa009c2029048850f113c264931284ab130c128d1e505b620fa074c3cf1151011e386922e806b078465b8cb503c60e9c0ee83bf12b60f8c47040238bb2178c01a86e51dc6008c36b896c8047178c2ec86e51dc6077c73c801900460f3c0c28e4f06221b5c4cf403587320e5c97580350d06177c2ec85d10cee191c9a64035808e3b741f080350e6d038e2ef85d920dd011e2ef85d9052d00d62ef85d9052e00d46228994806b038476e898f008e35f40918de102523adc074811d1c1a02b40ee8e65006a265c4b180e30e26094414a871b1db20a1c12a87e7133a1a9416786be850f00d4143429583ba1ffc47d40e98bbe174414a40479dba077473280e1131e257c07183890bb2004400f804712fa03844af81dd1cca3b744c7822304a203a44b1429588b2118433d8ed281d303a41d787e6850f1eac82240e983ba3994017895f04463b744cb89630fa603844c78389070a0e041ec87f70eaa03a47068287052a046c4948de104ae267434d87a70f66221a074c1dd1cca3b7407080e30bb2004400f830d008f378407481271d6e265c2cb804713090c36076807d1dba0774732899701c202ec09584af0619265e2f985f7132e3b4a128c25111f50c360ee8e65005e088c76e899d061a1a7a4cec1f303ea3b4c16789978e363b62186c61500be1e9c3d787b30ebe083c878830d061610bc76d8e4b0a5a3aa24bec8e312fa24242ec88351329011e22c8123090635f474c8223008d25f60708edd131e238c49b81dd1cca257c3ff81231afa088c484496381c23b744c781dd12be238c1c485d90fe221644be83d9126e258c32c86670ffe26d40938597130b31d4852872892c707744b18e6492fb238c1d783b9126d258e34d82251211257e2ef85d903be0a5c73a48e391c60f842ec88e30ba2257c32383c30e1a077c0f081e303ba0e9c1f3903b1941257e1e180e10e1a177c2ec81e103c6257c1d382a30d1e23fc3448ca892bf0f84471c3c30e1a07840f188e3196a0e9a471c1df03ba238c73c8e6904420f7474646e78bbe176434785d103be178c0ee86e70c8e257c36c8efd1e2608947c6495f92be1a247c348e381c222ce15185df0bb21a3c45948c391fe241434488e2916731c476e40e181c603844568895875e0f643f88fa51f4250c40e7872d243e)) (q (ReplayFast.packedGroup 6 0x3312086c6bf19ee088467040ab9196177c2e88679113e19940f38ca50dd63f9200fc3e107ca038446585df0ba2077c00881e10032007c0558679113e199465288a70dd633cc66e8221113102ae1f083e50bbe176400881e10032007c14f88a30d1e1a240558cf519ee229a055c8a31132078c0ee82f70bbe1764344868f0156082411082271152362c28e88248157077c00881e10032007c66f8ce1114d025e0ef8097077e0fa407183cb079a22a445186891e22082444c4097913222942ec85d10c8e18fc1af8f28812b160c4b7407f9f4a3e840e692170e5901ce26985510a6501a62cc92c680cf384460b8de680cb458c65c405b89ca101c95940598b2e1ca2029c6d7240e1514132404d8c820234224403d865e0cac1d34037825a01743a0401380ba02b4854400180023a743268ecf00261084219843b086e3ab475c8d7f1d8a00f401b94e10ec100f63268ecf00023a74009843b1afe10cc75c84211d5a00f4a708e66807b0134745801300023a743268ecf08663ae42108ead007a10dc762843b1afe014c0d281ab1c9a38ac81787a70f6645ec01b8e7680a70134745801300023a743268ecf08663ae42108ead007a10ec6bf806f086e3b1401b81291cee436c0518e2b001e40bc3d387b322f64aa4726404d8c9a3b3c0008e9d002610ec6bf84331d7210dc76281af259d00c6a6d880c8027004c6bf80011d3a193476794db006100f63268ecf0c22265a018c64d1d9e18fc3da875d002635fc0008e9d0c9a3b3c2f580311d8a21cc37d87011d5a3b7c7458ee306520f9c01e91a5090a061c0c88e2b1c9a0bc480283791cee0c0c107403d80b2015c73b90051c9900c63ae80011d3a004c6bf80311dc600f40c3809700b2015c02d8e771c9a14bc756403d8eba19347678cb1196618e401e8ead009a3b6c34a8eb90b72156439a8595233d01360008e9d002635fc018864d1d9e12847078095133900f640680011d3a004c2078d7e8027193476780131cee3e6c76d86911daa00f476286fb1dbe1c0474592d91dc500f60098e77009a399c03690e11c5600f40348e8a807b004c73b8f9b007a06bc88692cf094d01366c2864d1d9e3e6c0948052807b004c73b88490a0a18d49d1806d03be000474e864d1d9e17ac887911521b2303c7078303020200dc762803d1c561ff44048751009a010c733902f1d164014726805d108d013603681df2306009c0bd82c124c500f602090d7004e04d42994037a21e303c080828f04f643641818635222a383c424850500da077c3268ecf109e148c7158e4d025a017401b8e8b251e062c1608171004e1e140219019205e399a01bd10f1bca02b40008e9d006e0fac6588963216a399c08381d52151004e0098e67007a176c76a403d8026399c021864d1d9e000474e86971d7253840948ead014a00f480383071bca09b49ef403d80ce203487740138c9a3b3c01e8ead00263b5434b8691133d004e3268ecf044a00f4756806f009a3b7c32c80131d8a1c047458ee30e360f9c5938b1707b60ec47e140138c9a3b3c112803d1d5a01bc032804d1dbe1ed410390e11c5601a474581af221a4b3c707805f002611fc77140698c9a3b3c0008e9d12fa40ba026c0011d3a193476786fb0a6e3b148708e2a807b019c0008e9d0c9a3b3c0268eb9025243bc01e8225101a204c80c87bd01023f141279138809b000474e803d0c9a3b3c11285eb235a2884091811d1bca383c43190b30099019680380011329004e73b8edb0242463a000c0651d9e01cc00080651d9e13bc76280131afe01fc756820700ce188486b8e4d05de01a4405851f02424b3c0d484131d16204c18294e480ff004c6bf8cb1196612ac0328ece802700040328ecf09de004c73391971d8a3a2c27b86ff1dbd004e0328ecf09ae01947678013044601ce86a8e76802700042778ec5085a016c205802f0026393417781910819004e0098e770002019476784ef1d8a40c474580731309004e00080651d9e13bc762842d005e013c82a86211c9a004c75c9199254e379476a85f303e6095c94a87a712760ff40c387b30606041c0848fc51c1e09ec3a54013805e000427780131d8901ee0278408802741543108e4d021a383c038801280e717dc01792a305aa08b43d44065800213dc76f80650df63b12032c4ef000301940008e8b0c9a1bf476740539d721a5476d40018c9a3b3c000861306523ab2000c0650c9a3b3c7158cb1196601fc73b80531afe00040168e6700a2183413587d3061a45841008ead00e601dc6f28263085e383c72682190212062430c400180fe39dc03280531afe01ec42a8edb0c9a3b3c11880011bca4334a64407b8c9a3b3c1188e2b00ca01ec03b8ead1c9a10bc45f875d203214a2029c045035e460a000c00105ca3b7a000c07f1cee01943268ecf1c564a1c3d38783000207d42178ead200a436442490b11c99000671592870f5e1d7c0ea807f1cee014c6bf88bf00023b8c726818707ce43ca03fc64d1d9e38ac0eb80ab1cce089417180531afe016403f804b1bca0b9476f92870f4e1ebc3af94c721e23ae47079131134901fe0eb80ab1cce1934767822505c6014c6bf8065041a379427580590c9a3b3c1128e2b250e1e9c3d7875f298e3ae41d1807e841b075c0558e670c9a3b3c11282e300a635fc02c80651c560b9476f92870f4e) (q (ReplayFast.packedGroup 6 0xe861d08fff1116481a250c8ef0fe112261f883ed02c6144a242c3bf20d111fe359870a88eb152c9a2445b847a0eb446d44139e52370c1138f0c881f42fc604440d818e31cc99842f185e2101e801834687fb161c30543a3898e214a1d0c55b0dae14421bcc3bd25b90cbe33580d886530b8c34f430d9cf63a0c2108e7c860f01d481442d58b221ca200cc2d50031045631f808906d2481434f819d022a08e411b870b0e121944343805d0bee539a182c3b12936160c1eb86f90dfe476439642f18b02182a172c9eb177d02563fc88210fe23e842c18c4d01290b8e6138858852f166c26390f8852b079c732428f8ca6518a008c011052909ae008890e81ab004406a4265802251c212bc01111ad088e00888b083d7004426a41e38022226a0f0c0110741077e00886f683bb004495741538022054a086c0110bc9036600885e0804f0044013406380c642ea01cc03908e902ae36d8000812f3ba404b8f0b0446370204bc231044a364a023d0231f4e3e5a00fc7250b2e19ea00cc45b1bad0046008809703be07840ee8019008e25fc00f92ed1212247415488fb075e161473483d90fe2245c7d28fa104160c3c1e78904803f004404b8923003e177c2e888ed11fe0a8433c931711f5011e0088097008e02ac49140478022006404b801f24a230e200cc011012e22cc00f4011821a238c023801f03c6046c086870d089e13240088097020e17642e881df003207740f5937b04ae1a0c9758e5f1aea39bc20d802f21163a842cd862120ae03642fa891c84af04343868047003e132404b85d900324bac20d908b0b36247425e890a83d7176400c91410836425c39e41e3821a007c02381e30992004486041e381ba07aa086c737008e025c00f85df0ba20a8c15283e507c223ec49188ff0cf2043433283bb047a26f462580bb2111011e04b801f008e0a8c15288e3122623ec49188ff077630ba023c737012e011c48489131df623ea023c257003e177c2ec81df03c2078c0ee898f0542011c1e488ff04f2046c34788d084af007c2ef85d10cf60a9415088ff121208661d781f787b2074ea3687f08023007c2ef85d90ba207dc0e9867b05421a3c00841d3803e048c08e8129012e041c2ef85d903be074c2b89049219e322462b8c431016017c0568ca10c2a1a3c13d87b683a707dc0e9801f0246047409485df0bb2174412b8219124a40dc2cb85610cf20a5c48c42578bbe1764253908b052e15bc2cd91171fc908662ec85d1017212220fbc01f0246047409485d90ba207dc880848d0ace15a4244910683ef007c091811d025207840ee81f7071e450495d82791dfe310c5a7893e83ef074c00f809703c2078c0fb898f008e24243248c388023074c00f811d0252025c0088c3883ef025c0fb89130cce23ea0fbc01f012e048c6ef8913019e23ea0e9c01f023a04a404b85df0bb2174447182a3054a0f941f089230cf223ec3328ca51fca1a3ca044097803e177c2e881df183e0864091825703a6238c15283e507c219e408689bd12aa329404b8fe483a7095c00f8219023a04a40ef81dd03a615a42b8838f0af640ec0fb84a904d61ca44008ca083a7307c00f821904ae048c2ec85d10bc6078c13282a904d61c3414786e10e421c7c4de864703be0774614847d06ca074a16ac92f08b61422147c01f023a04a42ef85d9052e1cf4008c4a70ac217640088019014e47cc20d426b8e6e307a132c01f03c2078c4c780470e6d095e60f83e7003e086400880190e7a1cdc2c88601060108b60968033002508660ef81dd188a308a107ce691da2089473c420d84423c32100c35f211907d67948f03044a3bba0e9c937019e26d2090c80327723bac1158ef6821b159c2b48fe481d3130ca4a40e38db20002070c6d70001007e00f80e1184a248a050c15b282500d62619276803f038401a8737003d008e331858712dd007e0508035003e038401186491e5a25fc4da40238226307c48481dd1cd232dc65a85d90ba2178c0f188ed0046237444981d28157177c2e886771dae198c48940a1806a038400f80a10c9202aa050c0a101574c6449b40a1a63231f44a6403581c200d41e083bf07ca0f8c2e885df0cf2077476b866511c224b204bc6eb19ba0884679403581c217442ef8035053e19e404b801f0142038c7f28cb5194a0f9c332893101563232071c5d10bbe0a7c33c8cb7194e0f9c3328931191e02ae1a988fa806b025c00f80e10bbe17642e885e30d5600d40798c5718b23f9201ac1df03c2077401a83e7015625cc2c184c30b5252544208845125221e43bb88ff0dbe01f408b80bb240609e2055c5df0bb2174434792ff0cee25a43318ca7194a3f9204bc5e30bb20f341e580e307c21b9c461401f803e225445683dd07c60f9c44c89030bb217440ef8ce50d4a08943238d46803f226407088cb003e22b41d881dd0562025c1e288a506ae306c9ac409781c2007c04b82af115a02ac39b85d90ba2178c0f181dd0d4a3bbc370834b01d102ae070801f012e0abc45685d90ba20d940558225021a191c794410d81c2007c1578097115a0d9405582250bb217443238fb319e23f92055c5d90ba2077c2f181e319a23c0c7d986e0812f077c0ee8c8719120884646401f81c2025c1f283e1003e229444c80ab053e228c2ef85d903be07743478689021a3f9467a8cdf0442) (ReplayFast.packedGroup 6 0x3f34477887687db0fac51b827b1176167c2c283ed14fa03ac39e800524fe0984979806914b90fbe4a8930a87db000c2c283b90666199443b88810a0e3e943ab80cb039a073c1f681c487d7000c13d88bb053e299c1d783d90fe21fcc7d28791039a073c1f5822d14f623bc53a8c6b019a0fb60968012845b000c1168f9887d74bc49698a7d0b124e5453a427f86e60db450992b514b907fe00186b900ba0b7c7ed936f110204b40a3875702e24bc478d878482171e74444872d039a01a6368815b0bad001e2c585a7000b151c537400380d21614003800500060fc41f7928503fe4534444879d108216a41f583ed030e12d439785df039e0734396815b0da213ac8e889a102e20f2c1b8939706721e1c4c582b30ed60ed43f6810b04fe03e2275c3f107de01a494288890e5a1b443ce81cd02b61cbc2c288410b52073c0768683095e453429d856c896b01a42c283f107de4a1442085a9095e453429d87db11021e74444872f039e0734396868301da056c368856d0c261bc47df43ed87da01a42c283f107de45342a388e687db01a42c283f107de152c8a643eb87d601a42c283f107de4a1442085a9095e453429d879d11121cbc2ef81cf039a1cb434189bb01da056c368856c87d701a42c283f107de4a148a687f311120ebc39686f907ad07fe034858507e20fbc2af4133817619644de40ab819e2802034c069015627040ff88f3075e0fac4fa836725ee51043f886831f4a18840e7858901da27a4143813287d701a40ff84eb11e50a5626993ee83ff01a405589c1123e0d941d789cf07b6056c3f88fa10e5a481c368938d13e904ce61a88c4815701a448f84b500d207fc2c589ff0b1227a41f588f301560a544ba921f111a1d54344857f0fea26441e1855307da18fc099869b0d3e269c32c84af02f6419c02c81b9024649c225ac069052a25d40ff858b13fe15fc05583eb11e61fd44c88371134e04cc48f429580d207fc2c589ff0b1227a438680ab0be60fb20ffc3ef07e201a43ed888f07da0a8c90f8974815702ac03489f50d1e12d2055c06913ea162c4ff86d70b1227a41e1839507da0fac47980ab0002269c9cb82a313220a944ba84f5129e07fc48f868905290fae034869500d20fb41f585110b1616244ff89e90e1a1782288c06907e20fbc31087db0a221e3c447815b02c2477c4d3851313210fb603488c50cf216244f483ed11e602d44c881450bc601a42c589ff0e1a16244f4857f089e41d434ad3a913e9178e1f581bd19223184202815887db01a433c858b13fe16244f4870d07da27d42a9940d0ae2178a1f6c0690cf20fb41d0868f8a86276233cc06907de0fc43f4878f0abe1e94998926d12ea0a7c4a7466f8d66271a324c4550cda20ea31cc5530bc518d637887168bc7164c2f1462187e20fbc3f4456d8ada4c4a30cc4171fd1184e29f89fc8bbf0fc41f791d50bbd184611e8fb48c1b25042d3460b8aa637fa300c5531d8d17869758011037e06f464880fd0bc117ce07f80108bdb1a0c07f82868bd71cec0894467891e1382222c59b09a901a622284670bda0fb403489b10a860e82233c44507da17ac22285f308ce273430089dc8be70fc41f7858b0be51806399897e8bef18f438145eb8a860e8425a4445888a119c4f285f9088a01a44dd83eb0aae23c42f5858b13fa1ccc01d84ed1d3d17ae1f883ef0f92157c28888890f32056c0b091df1342262c289d3a70bad119e2c485ed0a2617ac2fb82a508cd17de1f883ef0be71f2444492068bd711144a385eb127117b62228069136226ec2f5c5430969144e2c483f107de17ac2af44b587e20fb41f786d71055119e22289d308ce22f2244c8ef120111162a8844488cf12d42c4851288cb03b497f444580d211144d885990bf226dc2598465138a16442de80690996119c4574445a49e111422c8599091213542f684650a2623322f6c4af212d144e1f583f107de031c28945eb8f324c42228c45101b111168e785f90e6627bc22285e50a2222240ad872d0a5f1b4403944d58b221ccc2df44898afe16fc222c069088a1ccc2c489b6888b162c2c489ee80d3122422284d50a5e27942a8806889ab17442fc85eb0a76155c26a45eb89424bda2e8c5510bf112262e884890aae239a2e8c4450ba1179643c8791265e314c7df40738b3201ca2f1c44f20ea134c0df81bd0bc605e420b91fe8bc7054c013840509f5178620280268bbf14442eec50b0e59176605c857c8ba317e44e6456f881211b2297c5430a5d159e35c835b0b0e2f62055c3030155135629788f0891314ec244855113a512262448e0525e911961f583ef08c901a603484458b121112034c4d500d227ba222c3af07e20fbc43e83d880d30ebc4e683eb07da0f643f887f71f4a3e8440b81cd02b6159c2b780690e5e1cb428586910889159e2c889cd0982159a2b7c9cd07b21fdc3aa93ea8acf0c0445c44d58b16135229bc5910e6d02ae37480aa8a5f0fc41f686d7105a481a294c63f0112079411c451f840e18fc044823688cf0fac1f883ef0b12031c3f4881b0976119a289c7eb08cd14461f883ef0abe1e940e644eb87da15141d084ea80d32794034872c8a130ec41eb44eb87e20fbc2a287c910521222085c3f107de157c3d28799039e042c0e344d78cc6312a232c66308c913561f883ef260a157a255c3b12759)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130ca4c8baa8a23173489044638bd6001428880e70cfa14a42318dde8a2319bc14f85110cf21d423c3c0e70a52379a3a2cfa3174519be2888111000a1d141d887870b161f2c84387970cde1acc5b78155078a09fc4e38bde8e8b1d1428840e381c62f4233cc945022117ae28881110aae17e4288c5eb07a214422f5c6790bd6001233cc0950a2119be35a8bc28a23144433780050f5a0a7c33c47ad800a0a7c2618111030e00142c185a910820ef493b879110f21c5c7fc8943265e1acc5a5813d189e2d5c9e4816502d61e0ca4946a3839a1cbc351861701e204b4370c5df0e9919be5fa8111000a1b845fa866f00091ea631f93ec8cdf130c2c1866f176a403c7ed466f8b060f140aa85a9107e21047d0887923a23efc3378bd08d2b160c2d490010cd1178e36c8b568aff12fc93b45118222001434a84a50b06130c7d1821f0bc61dc41e083710986160ca4b85a9108221e42bf85108f4b08cc6ca4695800a1a545fa47718db252fa2dac6d917bd14a606380c516dd0ff69c7879110820ff225ac4c32735118e331866516dd044625a811117ee118c572852911de1fc41ed83631661044625a800508c614a457285b511de216408880ed25fe1a0c598863f0d3e1304600411191de1dc4598808902220a7c0628b748d1f02e43b545b5896a0a0e14180048a5312d42948bf7000a1f2c6034529896a301c0028283018e0a7c5ba851381ce19f42da44b58a52001423185131e5a12d456e45298a26118c25a85290a26001481287f30f221a3a294c4630a2612d4294478793f60f623c2c70f205914a628985290f0a001228fc51f16511e1612183b10b164c0c3e583d912de2f0c3fb865916520d9c1e287c3011218fc99494228a53144c23184b50a51045625083d88007000c08a4037800600da009c00300251e0e00194468e9f000c3a7474980061d22004c00300111d0600187408ee7000c40c474d8006209a2e3c0030b8d177e001874c8a53144c1e882ad0b1600141e88f2d204a4c0c3fb8bc312de0d9c3e183c50cb2508c05d8b290a524c52289c0050a262b3c2ef829f26322a822efc5130bbe00123a5c4bb0819144e289874a8ed713743be47618c7a1c22289c4630912144a3aec0b920b1006600c892e8a2700143a8829f0d1e0b7c3c887991106312c450810b2632144a3a8c0051f463cb45d1474b88c61d160028f2d09122fba3a1c63f1af11c867d18b9c8e3f3f640e746fd9d3e16e474946f78e6e25fa375c58b23bd1b9e1d885831cd91b860748b608d7f0fcc5ca46ab81c62f8a347d31b271e2dba2afc08b0c7a112223ac5a910821e44a4c924b1701118e002855f0bd611d42c1800508c600142af868f08ea160c567873b196a32dc26180e90b522d8441f88411f4a1e448118bd11f96492c5da44758abe2fdc5728005098611d234bd41f0fe61e4493d468f800a1a3c2c1869508c70ec42314695a92e2e52347cbf7273e2eaa2afc0050abe129233ccc0b016a2f245b98715165d15b61f38e5c8abf00142b6855f15ca03a414f8aa08abf15b414f80050c420014074855f15e60f9c04487728c4300d45ba46138a9649e22b6c56d000915fe15d91fa8adb0a0c2ef85831f46130c10f85a90da220fc4208fa50f2207342bf91df02b615b20fec36d03f9178ea4b80e9167d177e7d18ab08aff4cc48118b8a8adb175c5c0455f8b062bcc2618089043e16a43d886d1107e21147d287c3039a408c0ad8b5722ee0cec5a58207076e0d7411b869125b90a0e7d18baa81e74cc4079823d23c61b441414513a56a2d5a288cff9170113ae7e68fc125f912d647b8c4688eb0d9c23a43f1877a39b2116c05d01ea04be3c8887907e1001e3f8883f10ee0f5c62a86ff237500160038a45243e22443fd8005275e299a002c4b514fa001c522921f111e20844468755025e001453a930b14f6490c32c822c800b1a24976873314f616140029444896b001c522921f111e1e8c0e780f501ee222443c87910d125014097824f11760fc600183bd0b164cbc0e39241025a00cc8c0412f800e291451b823d07e2299c1d6941f0fe23e947d087e7052607340e7872f025e03b407b80f50d06000ca0f87f910421fcc3c883ad11763bec53a92ff14f619142c292f90a56071c3c280cb0e890fc60038a45146e08f490f868911122234a028fb50f221f5c0768285040e056c52283b90bf641cc53a82b3061629741e58831066a0cfc528837109ea284c97f924b14f50fb6332830fa91a487a149cfa51f420c3c3f341fd877e0aec8fd810a80cb07f48e5806484ff0ec49c841ff839a07fc0e7422d9f6e29ba003c00304fe294413d88bb076a001c53d822d14ce0f643f887f31f4a1e440e681cf11de29d42c48c6b25a605040a38012845b001c53d827f045a29f4399829f146e0f0c5288a2527f221b2116c29f07e1001e13f8a51076a09ec45d8585000e299c1ec87f10fe63e943c881cd039e08b4969400784fe29440038a7d05262974071c6e901c50a4e14f8a3707de29d49838a130b0a0f0c1e68371144a0d7c0f3863f05261efc41f82390b4e16a421f8a6e852701fc8e28293051208541619193072a0362003cfdb2002001a1f5c59f2619025604a902484ff0fac51b83ed14f612d453e827f14ce3beca0f84a114e909fe1e383cd0e6609fc1f444b587d60fc651b862514ea) (ReplayFast.packedGroup 6 0xf0410b83cb048d065e326859f12ee133c0cb424782f6085c607824727d214d2006c00d0a3d098e1e588f4801b01543de87b90152167c2da87350c9a085c2ce83e107ce1c341e0909104de098c66c86ab0662121419586bf001a158c8bc87288f7b01542da87b907ce193405481fa8f73286c50185f58d12152c2fa47b79436288c33cc5810cf11ebe34494448f5b1c44a1e47a5897a45423c4c593080613ea1cccdb91ca60624718432d8b3a02e431c405580aa147a112ce71044a3982193c32704e10cae10b8c0f065a0cac1cc40558b6a0a7c02a477582a606ea2f4c70d0bd10e6610b90fb2322215483e91aa848f167429a853107320cb43198577048d17a62ca907489e3487c541449d8b9a3b320d5d38928fd01562cf8055099e167405c81ab0c7202a20d5c59d0b3e015426780b90c72167c2da8055099e116432683e70172093c39a8fe1093a42440d584f125d613b46308c8d190e324416984c4893b19d4227826d1ff6380485141ab8b3e133c8f68c9d25d5015602a85b507ce4f9405c859f0e6a130c2ce864d193239fc7598d750466134c2ca849f0afa3a8424e842f0f723ada02ac5b50c9a0f9c05c850500aa02a43ba85e9034a06ac7218e230f121e5e7cd93d28f133acc73f8e6f032e22d22f4ceb30bd239fa3bac59d0c7225da2f4c7011d61015632683e70782093c2cf8d5d04da09d484884c31c0e3acc75a8d751cbe17a402a944b208a1ebc3af88070e6a1dd40c393b48eeb47b47588595217a1ca42768e90896b15244d540a389a64a6c11780a288fb217c27b8728845f01ac03791fe8443167431c420d88fa083411493cc841b398c1108e7283eb07d41068229045e3baa209c413096a366c1158f02841b083477b4751831e35820cbceb31cfe08a47374183830635846b781971aed1d3e2e4913e8e9b275441b47458b0616045704217a01a4954905821724ca4efa35fc1fb2122303c00e8263007a14e2355c01d0782098c8d74693888610dc6cf46498c923b4233cc4b7293119ce2ca87f48cdb0f147e846578b2e095a324c4211d5d183e2a982948b8f151c531440f8972103a2dad14f0a3d15b6022885e8a27167c28945338b2a115422b810d02a613f228fc59f017232d4975851392ee4d5226dc1bd09b51036022804f0365035e20680d7004d13fe1a78bd889b30d54585440d881a009a25ac7a5082511d61be82fc88a71364299440d8c1e114a1ccc56b1fd10b0e1d58e88846f212c3fd87d882e30a5441f40e3810a0a7c04280050b3e009408892ed081a038ca354025822202140028733004a05c45b980c5046e2dcc05a8bc90d560dc4597863f03ce0d7c7418e5d266a375211bc005010a04443998171004a2dcc06283b915c602d45e4814503821e3c3ca8fa10eee1f3c3978b2f24fa1a4c06d4171804a0444042800502e208dc1e1837107961614261949924ee16a459f883f108a1d5457992050cb2195c03f91c5042a0aec1618b4b01b20bc41ca8b6e846f161426192770bc6087a0b8c005004a161401a8aa120f6130ca4c9477108a210c3bb87c30eaa020c3a9800315e50096042829f010a04443998005046e00941cc84c30b0a0c0c0c3939702e216a2012c73307320f2c23a836d004911d62618474804b4e5401243998dd2161400083f30ee105c62c2883f10823e943c881cf266203c4077896b17020734a28812d02e2051c31d4025846e12d42c285a9073220fc4208fa51f421e449988347170247440128b8a88eb161423a94991561103648d84b50b0a031c1ccd49917450e161af81e70ad90ade8e2883e846f3e8c5d440dfa80248b2042c0df010a045433641ed8e3613fa08ac3af0229037e0428005022219b47d18b9501be2d840628be9098218f438f88e90651037e22784c70b3616443868fe10cea4bbc916865701be035c271810d037a0e12042c399010a001415b81ed081a2b720f6c3af07b21fdc3e187f30f221fc47d08fa513c2073c0e6872d0e5e03b407880ef02b61b442da86d30daa1a0c342840110ea2f0c594820706b618fc11b8235021207b40e0874f0b8d10361d783d90fee1f0c3f88fa11f4a0d9c81189cf039e1cb43978bdf02b603b434186d10a3e21d21ccc0050e8a0ade00287cb010b10340028bef0cda04440428b610cce4c443ca87551f6e2fa2071c2751bcd02165f784bb0486093c2cd827b13721644063871f01da03c4077867301c60f3c58d863f06521a0c343829d042a1a141098399176a0ed41a3878f0f2a3e843bb87550e5a045c28986d3010a1d343b985df0f8a0adc3f34399879e1c347e582bb06de3f240df8577004e19241cc46738e3e03b41218acf01c60f3c58d863f06d2022419481170d061dd414e87c1266510360028bef097610345ca466f8bbe1eea24bc3af092d19b60028c35000a130c4c38111000a49dc5b0866d119e2fba336c5850b5220fc7d0800524ee2d8435f81110e1a0bc45da872d0e7a1b649928bd08cbf05c431dc7890011188616c870a8a5319cc33680d88a2718ec32f86a088c7270c39642838db22c42088c52902222514002846305062dd40628513180d14a623182831816188400242838a520a7c23182828a53118c5fb8529000a0ebc3e583d90942301a2f5c3b5038d14a62f5829f08c6302c00285850a5117ae2318c0b000a130c4c38bf68a53)) (q (ReplayFast.packedGroup 6 0xec42c590250fe61e440e380bd018607143f88fa11f4a25bc32d865d210e118c3518faa8d4f1a9c56684d70c4a21dc54d8fa10542487c55546a78046162ca348a9f076207dc1508aae8d3b073431c81ce8d2f3cb4506451382c6144a34acba706662cf2289c51323bd18d62618a428bcf165484143f98d1248d2034c585130616141fc8087118e01a45f745b58f1e1e443cc8fa11082220c397942b0b51145636d85148b4b0efc47a453594b603145aa40698a9649fc98392f304c22f7c0348bc28a270514a0c44f186da452a268c08927b112c61be8e3c89570d8452542498492111a1fcc8c707f100c60188c1087f30fe4255446b810e11aa255c581010e260c235c005004a038c3c343f9810e16044c1858107f20fbc25b949916c20a845ca43f987f2152c2c09475096e52641f78b8b053e2d5a1fcc54b0b02169c41f8fa11f4a0734396815b0da2175c25b94990546264c5c0424d8dd203820afd02317a1030636b92f2810f057c06083f9159a021c0068a110d2e2a7a043c3f902be021c0608acd0542093454f86ab283d0c161d8949b060a001c3f98fa110f218d439643f9918e03041fc800d02be29943098b5e87f303042cf873d07f203ac1cb43f98182167c39e808702be16142f3883f1082212c1fc8fa51f4221e43fd82a1039a1cb40ad86d1072e45dc1a083db17e63f345af43f990961fec41f8fa50182057c97b85b481830fe40af80c1001a284401a8a9e849b057c12643f98182152c4bb859f0b5620fc7d284cf0a2607341f380a907f1112e62e82bda0020cca0ffcfdb10ee3e940ff415f82be160422582bd001a12dc25542bd896e11ac0af930b107e112c2cf873d057a32d475d80a1091e17a215ed30b10961fec2c08535283e0af2225c4b7018216042d4883f1f4a073442087911f424544006815f010e167c225858104f64c4439686d102b6234c13585d7152e17aca2881470282004a255c5a910821e449888a0518fa2a6a15ec0870b52087c420884b10f21fec150853509562a920afd30b02be20fc15e800d0b3e112e0738fa11f4a073c39780ed0d0602849cc848f015235720afc2bd0b3e057c39e851287f339fc0c78d7482bf20fc7d08fa5057a021c13d85050b3e12dc0e681cf0e5e1cb40ad815f02ba03b434186d126460fe49cc85130e6a0f0c2684447879e41a215ec0c108d60af4223844a857b021c1e7846b0182167c39e844b072e0aec075883f057a0d048e242bd90961fec42088790f220af498883d709ae2d92235c2a1010d112e2c085e6888f21043c8854b256a50941b3858128ea169c420884b0f221fec1ed9424872f0dfc746833f83320d7484643318e261cd2193c1e70f4109c6331837881830a8c04340b7896212e451940998b2a17a43d680b6810f161404c808701822abc5cd84470a92087c2d585a528ea1b44420815b17121e442eb924b16fd03062c2809901820934a4c4099896e0cfc04c86bf04e20c9c0648695156a199c2c0859f0a9651dc93988410d3a03b440e868308d6112c9cc432784e21afc04c833f0c4a2922138c6bf0132003419f8a2b1e5a2d0a04cc581072e16ac42088790f2220fc7d083270c9a021c04c833f0b020a94198826122a2056c2788ebb0b3a085c428828104e23b72278cebb1d1a04a410b8d8108261ef2198c581066251d43534271a15e09c2193c64d010e026419f8581072e16ac41f8fa1054a19f4130815b0f720db475d8ed11dae2284094859d1b020c9c73c822b132613c23dcc3cb0f720fa23dec18f09e10c9e60783268f730e2c8e24099867e02623b7c6630cce2a92353d311166d0cfe2c0833f096e0e5a2b9c54b0a8e2ab21cbc53b02e216a219fc33f12ee167c267800d0b02526407387b91bb10cfe25b80870b2a16042d388410f2220fc7d2859d020e0f0c38685052932511410f8573052a07340e786830da2105420b943f00ba03b4152821b065651d40ae84d10bd2136c98981bf073a0e5c0938027067e310c014895d002513462ca85810b4e210440e844b08aa453408686a70e52134432c876f221611aa0cdc361033502867d08fa50b3a49bc0e680a10e5915ce2d4883f1f4a1674937821f039a02862b980a08f73031c955447d809e11f2026c4c10099091e8568246890b0f2c24240e3801a038a3dbc59d22751ec61d78c6286270d441894447897a2e6a043c087118e111a3c6c68301da450c9874447810e111c56a87818a8e316a126c4bd15a9030634480c0816f02dc12644b5869e5102060c54b2889021e04380c1088f12dc0434309896e030625e8be6810f1614282878d010e03042d4883f1082212c7d287910ff61e040e640c1955e23642c0821f0b52454441f884110963e943c887fb039a3e6496983db025a01741848033018218ea043c78d17262aac2c085a910821e444228817107e3e940e6815d02b6160410f86d10f621a0c8a880ed21f6102c5c8854912c218f425a84470312021c00981c28f030ebc7cc818b07ad1afe2c094988d571fe441085ab0a8e2b5231cc12d002516d65669023179d158e3c0800884e3124c1384535959a2b4c34a8a9a8a3f033c518433189ae2ad2195d311152909ae8e88a98848f41f4135400d8b6a0a7c0064197a4fe282a02acf1d1ee1003628f800d00aa16d42cf859d0aa6091c39a870d0c721edc1f38196848f) (ReplayFast.packedGroup 6 0xa9c04c839785760db42f34099854e0a8c153825f072e0a9c32b85ed07961c341f3809916120da464692ea872f0a9c32b85ed0796097c313809987860f9c1b083b30e1a323404c83a7056641cc1cb8afc8c4f2f142fd8b828bdb0f2c2f6823d0d12487ca028889111a056c0b187d717920a149e0825f040e0acc313465787962acc1dc825f047a1a24a02872f20e6056c44682b30fae0a14103862787ce0cd22f6d3a9175112d61f3825e854f4c3405582a715a10b7657e85fb165502ae16e862716b2195c0558b71075e4f745b985ed0969189e32b80ab05ba2dc41d783d90fe23e947d080ff0c4d19861108b728caf0b7410c8b408c734bd40e7865716e516be33086e0872f05140f386391c3d0b7616e85af030e0f44153c73d072d096e0fb8ba484b30f1c153413384b604cc12c4487889e121a22dc5430ec10b7622d82dd07a2054438685f28d5703b43ff46a38e1a088222dc45b01da0b741e881510d46507c3f88fa10d861cb2351d41f0fe23e947d08627839a056c264872f0e5a1a0c36890cf094e4e8c43a44db9f6a03b4227859d090f136c14342dd85ba0f440a884178b2e1c3422784c90b3a136c143840181f603f401380d5080a121a143c59d09920a1c8458247082e189a16ec3af08020b74a0f465781da004231cd1c71cb917de1ad85f68c4f035488044bb8ce2195a055c3d108b2054425d8589015512ee1e8873d08b205442c4930301d62d32200c1f717510eb62c4930286af1b449e142358dd21b0c000415182a22fc40508357046a2f84911941e846b08d41abcb71075e07dc1508ba4846b0eb4a0f81f70fe21fdc5d28fa51f421f0c07f81cd0e5a1cbc595815b0da21a0c2008875178a081c1ab81e7046a19045fe449783ce3bb20a8c4bb092e2fe41de8c2f172e0a8425d815082772eb45998bcb243e3e7409d460381fa009a25dc49709760a8458e8b9709760f24344873d0c7e189c16444bb963a2d8c333873d0c0612ec06d86388977199c3e6885b1f6e2faa24bc4970542041c3554497897609ec08386a2862b162424b427d84fa0c52066c3af07b61fcc30e80cc8d473bec57a894b0d451aae1d781f712e22bf4351c365019b0ebc2c483db2846273c2ba87f1019a04b47d286998026073a25dc21909762d0234bc587242905469a0944c8297052c0a880268cbb162ca344245848a486a329cb590bf62e32323c4150aa64462230c63f08c118e60758bb68c07033c5b145f786ca2c220edc1d903b61f9a25dc5fb1df62e5a22dcfa9283d0f762c887330b810e360fc80268713481c36b854311161d4c2fb4387896618f434c4343a83a0a12195c689134508762c684fc84030ef44a441d3981e03b44d940c986860ad422d40a18142074c0648201053e2aca100c0a104023e8c50a40c98142080450a80b5157e2b7c25d8aa30cce032410e8a90863f03241c3421da40a1f4406d42018142074c56f8201054a2a8a100c5fb05462aca0e9c0a103a630d450a41d381422b7c5688efb15462b441508ab321361f9205ec2bb05fd028605e80a1247a074c14f8201155e3e8c5084201a47a074c3998591212a1ccc01d924304ea099c13792cf0c9a08044d48a0284030f0c38686bb1846424418f83dd207a0dea0e9d2430076180c33d86530e66074c1008911155d08060e98733248600ec301867b0ca6196491e80e70d4637ec344832b0f2a1d547db8aac83a71ccc92183ff0076180c15180e703a6284454f80c50c8e27dc54641d38e660a8c07386a31bcd028605e82010142074c54d8aab0bf62b320e9c0a1043a2abc54f81d3283d08760508efb04322a52050c0a1159a2a6c33393110f2a1d547db8aca814318e41c683af07b21fc47d0920715ba3e942cd870d01fe132c0e6872f0e5a02840ad86830da21b6456a84a9158a18f42bd8875151a0e24326821d18810e361c693af0d461fcc3c8858925a518e635393ae871b4ebc3f887f31f4a1e441d78589262231ac0e380330d550e261c58389071a0f1c105837f238a4362100c0bd0402197456642018d2e02f41008639151a2abc1b287e488c31a6c2308fde8a5f056c297469785421a5c546863f14222a343268ad5015202346bc46a78fe21a7e7d28fa1039a481c396815b0a5e021234bc0bd0cbb080431cc65d0d7e12cc34b86390c7a1a2434f946d10b11a5e326863d09963aca32ec3c90e1a090c150864d01521a5c32e863d1d6635e465085b90d4e3af421c8e952036424450187cb15111b6e79d8f61087236d235fcacb04322ab2353c37f088e0df234bc4b30976283a100c0bd0b220f24804925104de39a432680a91da23604118863d1515066610081988cbb283c3e58aca8c732aac3e58a06817b02f432e86970c722a7c33286a7267a2842353c2a3155e26345464639817a197434b867d0c72198c35346398cc6135c3128507019a21dc4408fa50eae4cbc31c86ab91a6041c13d869c8d4f039c6ef86a3818e033c5024697854a1a5c508829f1f462aba34bc29f0cba18e67968663077a135c2838c2f10ee220406688d91f4a1d5c0e681cf0c724cba32ecae10cba19f4552876f0d2e285c064940a8d2f0a8c2fd8ab48cbb0a9450b8fa3053e2ad2231c37d26d9030e0968782817b02f45708ad3075e1f2c50b8efb154a07dc1508ab4817b1a9c05e8697159902f601188eb1422))) (q (q (ReplayFast.packedGroup 6 0x4fe0728aa70a9601a41ea8585027d0f560728aa70a96003451e927916690a9e019801281cb0f5407283f90b0a0fdc55880870ae604fea2286ab070503961fc80690a960a9c07283cb05760db409f40e58a96041c072858528ea169c5c7823110810a9e0348597054e041c1cb80e4827f161415b85a681cb152c2c294750b4e03944ae884107721e440e281c704c20e0c09f814300250fe61fc806908d6095450343f98bae0efc225800d01c60fe42688a07156a130c97c85a3107e21043598fa50f224c7c9978aa9027a2132268c5d7089600341fc80e3077e058c2ac82bb06da134462e85ab149113464208843010647ec52484d115fd15660b183f90b3e06042ac8e4488970efc329854b0c26160c62e9475108217c422546138c262922329ca07152a03a455a444b971e112c59b45d7a72a15cc32992f9107e21047d28fa10f22408c39681cd0da2056c2eb8b3724f628fa1eac3eb07aa167c1f586618e7e1ea457c46578b020fda2d5c4c30b55184e3098b4281cb039459b4653940e49e454a45f78a962a5a2c3c5850b0d17b61fb8abc8b0f130c41e4567897a5252275c53f248d0fde36b83f6896b21e43c883bd25e24cbc38c80bb027a196448a445f81724baa228c53f0183161406044038dd21dc400043f98a9614fc55843d58b0a231c1828ab4876f02545c2435d87a214fc04243258a1e3aba187c59f10d2156476342cd8aa61dd212dd373238905462a99066827704ec028873504bd04ee12d8151064a04ec12d82a1172e01441878bf884b704ec5db8b63163a014438a8bf8827717dc09d805117960ec41ea825b059a2d3212dc13b00a213ac5e5413b86b6014412d835d054204ea1bac4c92436180c095435d80a2096c5bb83ab02a21f945d68b3303ce1cec35285f31b1e302a192c6591f8d0b363f98151046321e4118425b87560f643f988790f220544264844f18964bc432c93768463480c7e34175891a40ac201845082a301440ba8151054a0a8c57a8b3316122cac57e83b3185d05460288151059a05d6028832502ea0a941518b77169a2dc45a083b7185d05d6028815102ea08c45e58bc5176e0ec42c384b5242908c60a88175064a014411882a126822ddc5b88b63076e1a5a118c15102ea0144154823104de096c0a8817500a21cec1ae8f2a846305440ba80510462096e40f83ab06ea159c12d423182a205d4028873b06ba3cac1ae8151030e01443a7823086eb2fe43f28bac864b0144127867d26820c94151837508be2f2c5e28b8307760fe4334445f80a2093c9a0867d03ce1cd477c4375a2ba470412f91c307ce089a192c051049e4d0433e81510e76061c0ba8f2b06ea0c9477c81e717962f145db90930d2d0c968e391c322ba38e47c28dc9031208ac72c83251e1d0e1e31c845e84670e2c8944229801e002c0c242278bda089c11482331b25089e78582271b810b361c382cc8c7318e434986da8c7310c421e843f1b45189e75f8d7b032a38a22f6cf211b3208ac78044db9c4a386c0c88d60896b198c5e544619b6a47e42158da888bf50e46d943879666198c595430b9b7a3dbc1158f0682eb0c2c0ba8b1c86bb05440c3837e86170d741b18bb6859b2ccc58e8b0916560ec41ac86968463196439f830b059a20d47778f2903ea08c410d806d1b350c2e5998b1d1e3e2c2216ecc0f1b05014602880ab00a20a9439e80eb05ba0a9402842dd80a20a8416e810706162e5c5db8bf1243e22243c887d48617061c16687e5019a2e9216ec051054a01444678150858310540f842bf806e1d8a055c0dd0cea02aa153c0dd0cea26f2143d44f036109661e391cc829b0b040a69168846b499c1ed417586b22c2207dc44f185902ae2cb89bc81330aec2f3405386d218fc029405180a202ac5b1809901f60a8c5a083730d120f0c386921f280a2234447815b0fae1d543d181cf01da2bd40ba8fdf06a612bc5ac83cb057620c41038c0f050a45049a740fb80a202ac5b182a300a22d3404c80ab16c61c3407d8af506be05d41b88b5903de19820bacaf50c7e2d047418f7b11a903ee0288b41169a2dc4344921f111222343c8875515ea18fc7ef84610592117c2f54051854e026402882a301562c740c381510c7e165c1e3873d04b21c9432c86b305921a0c07f844f09924c4c5fa838917d50146153809906160dcc9cb823502ea0b742cb83c707720afc264828701f603f408d814b004e40dc02882f6857f0acc15f9073171a2bf431f83530db23a0c9f3800085bb17b48af82dc868b18fc1a1c64d1d050c2e0558b9707724e5c1858bd2854f0a9c15180ab176e2c740f380ab163a18fc39e8e6923863b42153c343055212d41dc82a7175e0c2c5c142a7854e1cc21a1c09905520f2c1b883b9068a0a9c1a18b82868b2bf41a1c23d0d12487c8399405111a0acc0ad87d706850a9e0f3835f0c7e0d1204cc099054e02ac5b18aa3286e0a8c1e582bb06da47144358aa316821a24a02815b0bae1b445b5863d0a9a1c241b48af4854f02ac5b18aa305462d345a0868901562d8c1e1870d06c2487c445888d111e1d4c3aa87a316d618f42a6870b0d66165431c872916e219641c34099854e0a8c04c86530e1a189c2cb92b5171a4ea411e868909b62f8a329cac715660ee4185c689047a1caca029073111a0c2c8f34627a56a17b63298be08133) (ReplayFast.packedGroup 6 0x56c9f040e990f21e449788fbf01d2121a107c585041e49e4163830f030e24d4156421186e60efc15d814b289d083e93c8b6480db0f44007830f0b3e316c29d8c7d06ba055426993a104220f542c9878905ea02940bc806f00da06d433f873904923fd41074211875e0f642a387f30f22161495692d283971acc9ab4067a5360292007c30f042219cc158853b04220c3c0078373068205540d9815b0622171c2c2830f02aa06cc0ad859f0dda088439c80e71b02019c6f380ed021e072a188c3af139d0ac6108830f001e0dcc2cf860a8423003c108913701d50846163830f001e0dcc042836f04f6167c39c86e91b02000429f81871d8e31dc0d68e4f1c5a04b402b850f005a3abc86c8e790622187c8c6821084ff012c9064249943a287c13f8a2882970aec0bb80770295003e1878fbd061e0924007867302aa380436581b105fa08a4924400f849214ec18781550aa606c4088864d001e16142d3883f10823e9443c931f162a3f345754249861e4e5c1e7859f05620efc9e74077837e0922007d09103f601dc0c290c5001e45d2179c4ed0ab10ba617982e8896b2bb40108aea890f031c29a430f861e0b1c1aa82a1049b0b1c1aa830f0b3e093414f86ed1f961cf465a446b8002390c2878ea0849b0c3c12680e2847f51149798383047e0982057c5a7107e3e94420944525e6073c0e6861d0ca2185c36e850d0ee64534057844c87d712f456d432b8b060ef41954397897a16a2187c30f072e01a43a283eb28ae210443c867d0b3e13fc3b7899b072e0c3c034874507d6515c4208879107e3e9498f846b05760b1c1aa83bf06da0a8c25a446b958a2a643348ac887d701a40438add15423144572439787d60c3c1cb82c706aa0a8c126846a861f0b1c1aa8573061e32dc2f984868ae7167c39e82c706aa0a8c2434283849a0a0a25dc5c90b9612ea243c48701d60b1c1aa94610ae60f3c2d282b08ae7093408844878b3e1cd424383e70bce0e7415d845f049a00922adc18f22f915668b184ef05f91456871884089ff2a7c7e68ae089a310a47aa418b83161d4225ac4b523f6285a25ac79124f647ec552424d8a0a0932243d30d0e71100e1dc85850389078e36686c503c5100625b84c314210fe6978942914750f562699010876f4c7c0b78fa5107e4794a2b855b0b4214521c0c593089e1002131c3bf04c50d56228809e850f0d5407ece4f07ce38f2068c4bd17d9027e06883d5013a034404f80fd050e16143d783578a8e2da2143c373077e0ee42c28689243e41cca0288890566056c3c88805050d03f604e809f0b0a21a43d740d58cf2027204fc0d101aa0dcc2cf809f013a03f42c28977293103f619680d581fa021c2cf84c928c2117c39a81bd074a039406a85e0865716d40e240fd801a0aaa04fc6730aa605547de8735013e0e4a06ac3fb01fa035482442bd80d22b72156c3bd070609842d39003018509c60aa8553274107e62a38bec82d719941dd832a81a3027415681f902d6041c1f583af07b21fc43f987f91f4a1e443e68821039e073498580f501ee1614463864525a604b401981490ef61dfc3a0876703aa27e41c080d082d7041c4dc83eb17ee13ac2c282610706169c02e80f5108221e40b5420180d22b3a0fcc09d055a0fac0fc8585118e0ebc4c3864507b212dc25e87f10fe63e943c881cf039a4b4c07680f501ee04b401980b902921dec00889c90e8107e62cf873f03f251842a3830917da09c45f341f98b3e1cfc04e858504c20e0c2d3805d01ea21040fc8601010d07e608384c903f212f475d41f990f22fb44d6816b9f9a04ba072c59d0e1a165c243409d82d6027415281f8813b02745bd83b7013a2dec0b5810712b216141d780e50a7e515c1c182611082059c3c881c7054e0712072c09d03f2167c5c088cf16fe03940b8c55302e24c2a0fcc09d166a16140fc8b850c4a2dfc10083f7170108062c98585013a03942a984d316fa08042a3904c83f3027459a858507ee02740728b810aa607e45bf9311052a1e3a0fcc6a301c905ae04e8a3d02d62cd422880e282d70274072858524f61e3c3c88fa11082515c5c091d10e5a0d5c5bc413f896e18d206bc5830b4e09841c1884102d61e4409780ad25e10276072809d027e035c15283bd06e6160c0fc8b3b293e12f42a38b3d0b52168c074884083f30dcc05c85830c4a07e442094570b4e151c5cd8221173907e631285830e2621e4a16869501d31acc25a40d7827e160c06b83f701c5035e072813f0b06061c06b892714560ef426185a9107e21047d287912792030c0e740d781ae151c07441b78a7e0442074c0e91481035e2c182bd0b4d030e02e80c303890276072813f055e160c1fc853b0a7e151c20183c517220ec444381cd039e527c0ad80ed02aa44b4268836f229606dc0fc8b9b013a035a268c18709fe13445ce44ff80ba0ec45c489671ffa05943f987910f051346269815521ca2e1c35984fe8807160c5c8946916750fe62c1946f0e26167c33042ad81c60ab209fc0e5027e0fe41b983bf0b3e1cd48df8e8d171e0d4c57f43f98ce64e5c201413f81ca04fc1fc854717410fe633983f90a7e4e5c3798b8a88973e9497d81cd039e508c2ba8165054d04fe09f83eb08a22eaa09fc13f18b62e621fcc53f172904fe33980e581ca04fc5c080e527522a9a1eac2a501c5)) (q (ReplayFast.packedGroup 6 0x79c92f8ef6846f00141788b6e83b329542b38a4c81ab03545dd41d58cca0ccc195816b04e2141a080c10110ed05ce28a85a6829b085411f41338aa63f8a05fc0bf026605340768585061245420a6c14d0b0a04cc05f80ed03aa05cc2c38a6b0ace298a0eac0bf026605342c280ed01fe053c05c80d704424ecc3d2824882e728c42619150829f13241c0414d817e1614099870d044203b42758382826702fc076890681af05cc0a640bf800e04cc05f8585029e07545188b5f168a12e406b40c991121e7442080c90b4d053e2c280bf03aa02e40a741d5817e04cc01a81d5107e51b40fc41d58b0a16a425e8a6281d30fdc00240bf98fa04cc00380bf145a0ebc0fb85850c8a07541ec40bf830e03a41d785850aba19141ec80bf03a903a61d781f701d106de2a38bba826706dc0ec8133046e2d7c33c8b38846f16141f78b93061252620dbc237026602e40db4249972205ac5f6423788b207640998107046e16142d388410f22001c49a8b45167217aca2880330706098407a82be846f041c108c5850b4e1ebc0fc41d983b204cc108853b0b0a08dc5af84b72616087c41f8fa5052a07342858b60846f161413d810703f20c242d4421183b204cc10885850b3e08dc39d946116c214f45ae42378e1a053e110814e84230764099827b000e167c124873b28c208dc29e83b90b0a041c05c821117da0cac19985b525e209c6019814100da21da11bc107046d092638681b6846f16145f481f9072d08465d8853d00222ed20fcc83f1f4a073442087910b0a0ee42019429019607e20ecc1330b0a169c4208791107e09ec0838007042207645a2421190821e4441f8fa50b0a09ec08383b9080650a4019820f839a07e6096806c83b30ed40e3c5eb28a2051c0a0806d9f4a076c036414982f21862099c14902660ebc3c081f7167504ce0a48efb130e12f40998219173504ce1d7818703ee04ca0a4cc5b030e071c2c281d9029207642a38b6703c708dc9854149800e2d2425b930b22a220fc4208fa50f2205240e641d9875e161413d8107030e03a4a0f864503ab1fc43f9814702823e943c881cd039e4b4c30e8012838f09ec62d81870b3e161409981c70e76518429f8b7507e212f45b441c7830e09ec099870d0be614fc1ab4133875e16142c9810701d2507c32287f10fe6051c0a08fa50f221f340e681cf25a6004c0ec81d50265052602e800712563e649698033025a0524056856282033e947d080c98bba073205fc0c9075e1614a0f93610fe219140e38fa51f42076c0a38141017e07340e7872d0a1603dc31d852a819303241d782c302021fc20e5ca4d24f62d1a0b7c4d30aa614cc2f440d7880e16a2068d467146100862a4853d159d001e163800706a9003e43b88811f4a1d5c1074007858e0c3c068816f001e4e5c1b7800704f60a9a003c585075e0b1c1878155030e001c2d3853b26ae1acc010871703960ab443b4021a8ae2dd2003c585075e20fc420884b1f4a1e443fd81cd000e21bc1b28af6801f05bc163830f04f6061c074816f058e0c3c00781e3075e0a8c083827b030e161406b80210422073429d81cb000f07e40034211a5f2212c3fd9375096905be068830f001e0a8c0b782bb272e0dbc1e78585042209c41248333238a21da138c30f02de0aec1b783cf056d08462c2814e82df034400782a3042216140f1816f09d6169a0f1c59f03c6003a068c2c7061e003c083827b030e19cc13880d1054e0a4a156c1f912c9072e18781550f221e643f9888310de46ec1a081ca854f061c0744293875e161401081cd01ae40940b2c7f10fe61e440fc40d78042073c0e6858516b6254c57b834b02ca508c153864481a30c3c00782a30ce6041c0aa80d701a20eec199887711021d5c163830f0b0a3e940c3820f839a07e67d281cf03b6030a068c58509a6154c5ea80d1163e0fbc31f85a906a62fcc42190e50ea607e423f40d796a22d9449a820f01ad0926a2b8bf682df21043cd887906662fdc0b78bd484232d441db8b6083c70a8c98640219f4a1fc41d7800700422d6a0dbc22109d5053e1fb8b608203161463e844b03b20a4a074cc7d0b0a507c32287f10fe63e943c881cd039e50a402e812d019602fc0a480f90ed21dea01bc0c30399003e187800f006e05540758e010d96489489b82fc80db1a640e6403781d200dc036854714e501b6187815500da00dc074814f0222171c1b9853b26ae1acc0808585285a0a5443b414f8a7e00da080c0e9006e151c51940e9861e055401b853b001e167c0748101077e0dcc9ab944f0d660e7c29f811126d60884207927682030c3c2cf86ed036e088439c80e7058903a61878155006e14ec036800f00fa083c1df8373079a03a40a79357289e0e6c1ce81e30a7e0444269845f0b3a039c1178101004e4a6c2b292e701da151c2c28b6709721de2107c54716b903a6187800f0b3e08441b58cb6806f03a4036800f058e0c3c0c3858502aa169c4208791041e0efc1b9944f057609244648a3b14c20fe420180bf019609841c18165006e4f1a124c2c7061e16142d3884110f2061c1998585113a0ab2107c585058e0c3c0c38a6b11560ab2074c30f02aa01b4007820f077e0dcca2782bb01d249e412442b184420442124c8df16b503a62c185a7108220fc7d2830f02aa0efc1b9944f057603a498f82610222) (q (ReplayFast.packedGroup 6 0x2ec359945317620fec29e804d16050036001800714961b9c25e8a4c8007003c0038021001a000c01a85f68007003c010800d0b0a001c04e827b24f2169c54b88451086130c3bb87c30eaa020c3a9800315d100360ff800c804300340078585000e02740b9854b0b4e0a7c010400f840200360038065001a01b40078035010e038c0648541158100360068065800e03040369279001e021c0648064810f31f45a2400f801e31f455b406d800e05cc4638a4a80cb31f45dc4021800e027413d81f91459001e080800724960ed42c285b4800f040403680d3010e001c008809f013a019429e84bd0ace1b9c550829f0041019604f8107013a2b5c04a806515960a7c54e410180da021c003854b01a6027c56d853d029d03a629e8541013a31f414f8aca80db021c003806d0a9614fc2a380e301d21ae4991936b153903a60748a16810f021c0698011010e027c4348006810f01b4003853f01c60404043859701c6021c29d93230b0a167422f829501461e3c41f8c150bd6043c2d44101800a00d483d4087801e021c080800524ee2a82036c007001b14fc09f4007813a09ec00381070b0a0ed42d3883f10821e440e34007800e003403685850c1a161404e85a710821e4492585eb142e031414f8aa480db0804006c0c118b616142d388410f22492c43c8007076a2b4c50681d30e8e0ff47df80e30d7a02ba003c06d03c6001c2c285a7107e21047d087912496065c93c81ff04d5001e003800d0dd2038409f41e380da03042c285a7107e21044258fa10f221fec92581e324f20bc410881d305862a62108c0e323a6032456241e3941a0b0c50540c1818204fa036c21103c616141da85a710821e4492585eb28a200cc0a0806d24f207fc261825115422a7431e859f0c9a09c2036c5a7107e027413d806c83ff0a7c04e41e38422078c2c285a71082212c3c887fb249608540ff81d2842b16142d388410f22492c42587fb140a507c50641e38422032400785850b4e21043c8821518fa078a10ac00f0b0a169c42587fb0fb22832108c09d000e0a7c003809d25f220fc12183c9079e16542cf873d0e4a40243608529042a082a100c201013907fea0f81ff07b1080614f8006812b025456d41ff87562a5a0a7c01115c904fe003809f01c503a6552857f15b503262cf88ce813b03a409f814f01924c1c04e40c9813e160c069810700222ac403280c904622a520a7c13f013a4c1c09f80e9013e2ad404f80d3020e02ac0088a951562084429e8aac827f03a40a7813f0b061a2419587af031a501209fc0d30022160c1fb8583013e04fa0a7c0e90bea11442c2809f029e0faca4c414f8b0a034c04f8417027f526425e8ad68023117c0de83a5029e0042074c58503fe038c07484c3027e16a44208791000e02749258035152907fe12a80e8827f3e8c0744105837e0412074c0e908a2038c0038a07013a290425e892081d303a422885850d1250140ad80e3000a52643d784af0a7604fc2b892bf23fe091c654413f88be0012074c0e91f4604fc04381ff04a22e8a0ffc2f1013903a62c2808701d105de1e2836f00ee052c15d914b02ee0e320f1c3471599021e043800d000d074e0039279153505ce1268a08829b031c5af40d3829a0a8c04f80d3013e021c1fb86d704a214fc1d091e3095e102c076800109ea129a0a6c09f001e053404f830f010e003c0b98abb28ce2b720b9c09f061e021c007858103c617b20a6cacd0cae0532069c087001e2ac433c80d280ff3e947d0807f039e074c39740d585b208e204fc0070542001c15281730b3e1cf42c28007020e0fdc04f80d525da07fc4d68bb1036e2fb20ffc585075e0c140fb8ba081ab16141fb809f01aa0ed40ff949903ee0c220ffcb9117360d6c0664173800e0a840b941d58b2a13f423e84f882e7161408385470b4e20fc420879104c20e0c0b987af013905ce7d08585076a17aca2881db0066050490f801282e301a4301414b86de052a0a6c0870401040620080a081a7021c15e40bf8a7618e205bc09d1705027e163809e80d3034c122400f830e01a2003c00f020202fc00380b7146a12fc5b34007801e02fc0808585000e16a441f860f04a208dc5a540bf801e04042c283f7017e2da40b88b66817f003c05f81010b0a0fdc2a385a7107e3e8493f872d0da2053430782a30cf22cfa0a6cb5527862dba080c101029a11441968110829b0534007870d044211445b4414d820202e40b982b102e602e408085850b2602fc00783c3072a088401280050a8e1c9480484bf07e6087c360866b167e178c0a680d88203161400780b9044204041fb8b68836f45940ff4101800e02e411081070b0a003c25e85a9107e21043c8817316960ed4a2885eb028e05040804173897a0942080d49900d9019619981010421003e0078065006a16141f78a6d01720fdc110800480cb15fc149400f820e001c0b985850772003c1498b0503aa2c9a007c173020e061c003859f036e003c0f387351cd2019429d8210801f0ee42c28bc1001e0cca0dbc1730b3e193439a86431da105ce05f81070172001c1e185950c9a48cc1dc81b7049205cc1f78211164208847eb41738b0a151c0b985a710861d4c31e8e6305a618820dbc1070526161405c83ef04220fdc0db822117790a4e2a3821084e33acc650845f099d0926326823f8c7e) (ReplayFast.packedGroup 6 0x924151800f038e0a7c11b81d500a2458c0f282558cca312c43f87cf0eaa09747f680bb056e123425786a10c8204fa124ce0100a30efc14f916303ca0a8c1e6865904ee49241f482490e3a014400781d5046e0c3c3968889111a1f343aa8fed240a4d4415b4249801e0a7c0c7860705461964a0392490016489400e81d5199e091c148883503f5091e1e68511031e0b6c14e8485218902de05b824700061cd2123c0b700060afc15282c300ca098c156822b980a3f3205bc2c502260b1400780b684033eb462540b7816e08041af83e7068a08020d6c44f098e166c0d642238e66473a0d6c3a3048e12a206fc4c70b1e037c97741a7a7be21941d141938b36131c2fc844f20564ce405c89ec831f1724a19407580ea04120bec6650cc62cf2081c31b1ace064c70d407193e2490c15b8667046d0106677810300820a8c148829f00e20f340d3817d037a0e740bf907f0dd105f61c7839d204e05f40d6800b031e193460e41ada8060e020bec1bd02fa06b20d3c07105220a8c02081bd071e15c41ce8577037e0f340d3902702fa14e403a802728ba105405490a5183a06b60548222834f0a441518041073a08ac83f82490a420a441ce907f053e0a6415180410af60e3c2b884a304aa06b40d342558b721a02124c5710ad215dc29884950152193460e85bd034d063e281944e80e30a4402081bd073a0f340c78cef066a0cdc038817f04571494124418f80820dec0c741a7843e45ac0fc418f80820a8c148829f034e06f40be80ed031d088e6468c151912156c63c418f8152323460a8c79031e280c5458a81098209520d3c0a9034d06b609b8c8c834f0dec1bc404180820dcc0d383e7000d069e1118c950082193465085710ad20a441f38c890b7e069c2aa81af035a31e44ad8c1518c20004115909c844701042b88569092a0f9c2e04041871e0f34151804107d2088c2dc82498c9a323464e87011941088e610829f0546010425780ed099e040c111824903aa07fc12ac0c50e3d09262b48ccf06f219640ee92c324d5088e081857b037a0e3c2b4839d037e088c17b91b1203e122c6568310808306fc0de8103004e0e3c1ce8291053e24cc1c381dd2586361c020904905ee0e341c18ccf189208841248254871b15c46154387820615c414f8933070e30ac1c1438786f23074111944922e50e0e0e981d5098232621c0cc1922da30721bccc19238630721aec39f003a0bda1adc3e71d0a35ec0c98e28806b0d6c006803486b70d6c007836503a90d6e00682bc806f222444791e30f221e8c01b420f877a135c2e9850710ee00cc7d2820e86af000c1a5435580060a941a5c73f066719340248ed08657123c2be42b1886e1ff441782b080a30f1c15d871b0e7a0db4a2e400380060142050c00301410c6600184a485cb000c17243118006277a187c0031509012600180488613000c3ee41138006044a182c00326810bd6001915a826f000c09b42f18006208a177c00315450b6600188c085a7000c52f42c58006291a161c00316810afe0018bac857b000c53442b7800629da158c0030a9d0ab60018b8c854f000c5d7429580062f82149c00317b509c60018be484d7000c5f8426180062faa12fc003169909560018bc484a3000c529424d80062afa122c00315cd08e60018ad8846f000c51c423180062d62110c00316e1087e0018a90842b000c597421180062c22100c00315f907fe0018af483f3000c58941f380062c720f1c003166507660018b2a83ab000c51341d380062c920e5c0031429071e0018a7e832f000c5d241738006300a0b2c00313ad053e0018bfc827f000c538413b80062efa093c003173d043e0018b6a82030ee44bc40e9892218ba071c5e511121e74396852f0399036636581d481a736040c48e2c816302c408c846881831cdc06040c993aa4b12060c003239e2fe202dc737000647a45fc4015802a115c02d40bf8e1e1c4406c40b5875e4d6a057c0c5018e2bc204fc06f083500ae6b78e83191a323c2208c370876110c73f8e7b1d0200ac8d08848805735bc74184411cfe30dc01584951c0500ae0fd8e6b1ade3a0c2218e81087639ec2208e7f186e027c01587b4813f466c2498e86805732346478765203200ac72e802f013e0204742824f08f24a9c30283ff0cf6139c005865507bd00aea489163203637541278459021200ac61e409f991a323c01781f30102375412781271072012c23d8410813b132c615409585de0c6400040878b160ebc4378165139d01b68f88065800604ea02ac06500aa3c7479286f91f11019635988331e3a3dcc37f8f26809b0e1c05f804d0db610d47a0404d88824c2201ac00314a60d6c53440218dae1c1a007c003016900360018c34800f097c001c003061e114409f4003800e02741518002800f00342c2800301a6001c463898300222ed2006c0070006027c2c28ab726d212f455c4003801a000c01083fd001e160c00384c3263216a41bc8a971692210442286590f2221e440b932f25e23efc09e80bb0d66514c1fd81cb0a92157a006c1ff0019008600680030e26001c0ff81d91459003e100800d8006160c003800d077a01b41fe8035010e038c07485a70e8e210443c8fbf0bde02ba006c003001a0ff41de813f0b06001c2618c7d25ba16a45d98659108221143c88879102e4cbc9788fbf027a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac2138dba815701a4053843d084a36b2053c441087e1342034c46123f2110c2168f4e80630d9c26c402b878a02f200bc1e906aa132c0188017014203742c78ec2802f00c42e48069054a07a41bf8355016a079c150833f014e00ac10d9365002e002c0ac831a8057193419f837f0055029e1bf84cb023a1e5c053907d094d00c63268069054a07a41bf8355016a079c150816101562044050833f02e2055c73d8e7d006235ba0b8c2a503d201a41aa80ab1022028419f82a103ce02d40b0837f181e00ae0fd802b041d02ae15282a103d2079c05a835500d205840b880ab0ded05c61bf80a109de102419f831b0aa201820b0c37f0996048c08e8797014e0e8c3588160814f4424037833b014e148c0304161a02a028419f837f0996041c73d8e6b1cfa0c346ea81611cfd055e050833f06fe3a0a034c2a5041201a40ec412b9c9235ec0c48e2880d30824152806901561cda034c26f016a0aec1e281e700d213bc94c406983ce0d540f480a104de099c13a82a5032e08241fa81f3016a0aec1e282c7099614ec034824f042e0c741d3873725b213a419082ff0a5244b409e8157004e05c420c812b094e01f4341819f184e1e2a10bcc91190e3264621845d098908268f48354832f07cc152819703b23a320f9c355054a0d040cb91e903b3380439b4197816a0aec1e281e704de23f48a5416188ba0bc205ac0b503d20a9411540b5899602d484b86e90506000205ac1970c9a048c15281e906fa0a8426593bb02c202d410685db203600620cbc2a503d20df415084cb27761b7c0b082a109964eec15281e906fa065c05a826d04de00620cbc64d2036360a0b0c16103e607a406e81e70b3640549778267032e405420280b9202a166c1ba81bd0ed5065e22784c9023a011482080a682c303740f381610b3640549778cad0d1d058606e81e703d20a940328fc70b2609bc91b84ef09da11d205ac1e7016a05842a8829482c3079c05a81610542085c15281e9014208c40ec8463032d07660f38551016905862a881d8816b0a940f480a1046206041048161016a2f7a0b0c1e9054a02840b08181014208c4258420983d2028415082a504d62c645c98bcf0996058410493bb1c7508c6118836306a22f3a118cb19069a2c3a115c37d00060bd49d841f3854a000c0f981e30b1625bc32c86631f8e0762113c2ff05760df20c6c4db031a06240ca8e44831b35dc0c68d66842b0ec49be42118c120b52107cb1704322bea0f4c1e70aae0d520f3c1e70b1a0d520f3c30106a906de2b28fe683630d846fc4151986206da0a5c5990aaa135205bc73301d502662a8930e80e3063c41a404b8096449202cc5c30a6e16f2028c663041d00f69c181cc803f014418c80b700a200f402c8071043e007c04c800f042102660fc834900920d0a00fc113053e07fc38683e5007a007c1e6814b04220ecc04c878f0f2a096c3aa804903a613049f5825327a9026606281c1027a054410a9207111a223c3bb87a3039a056c0d8807d022e13040e9407180e2079c04c803d02260f94386801f053e19341af814b04be18fc062820d2122443c6ee409983ce01c401e829f06be026412641e7807a0d12038c03d003e0a7c089800f00e20d7c12f838506a60a9a038ce5d00e2079c87682a680e343b41184059816e014401e801f053e0164038800f04be4eac1184071830e01c409b800f1cba079c95a82a680e34ad40fc4059816e014401e82a3053e016438680710112061c1b480a91add01c610881ff06c203149d48c8d1baa4d2c10a4059807a0a7c04c4051816e0a8c0ea805100b201c41b481ca80e30144151803d003e075403883c30e1a052c1af825080b302dc02882a3053e08dc0ea803d003e071c02c83e503d20dac38a836904a2052c0e541e983aa01c61a982d280b300f41e6923b000d0146028805907ca001a02cc03d003e0a8c14f805104a20f341f48237070a0752028c2a303aa00f400f83bf00a2452c17e86b30c7e0162028c2a300a205540e54051853e007c01e8051077e089c03881e8844f0e7c386871119e6510c17c41e9807a007c1df82fd0d660a8c8a582d303aa18fc9044071877e0a8c0ea8051199e0a7c01e801f079a01c49a482f9090a0acc169830f02c23642038c1d5199e0ba412586cb28863a12028c2a3053e08dc00f865900e2199402881c68297052c8a54059a4120b4a028c3c30e4e0754700838504a100f6151829f07ce0f8c0898237007a196403886650e4e071a01ec2a3053e0f9c08981d507c60f34667803d000e0b9c43080eb28863b5a01ec3e7000e0a8c14f83e7022608dc1b682d3007a08ac0e3403d85460f9c08981d50c7e0a7c11b83e30e461c942cb82b701ce33040678df6803f0a8c14f83cd003a00f41f383e3236e044c0ea8051199e016491c860724920bac005828b051a092c00f824680b308dc0ea916303ca51e412a81c680a3196402c403d853e014491c91cb0492044c1f2803d274a07a4182403d8492044c14f8051211e48e41f291c722ba0d6c01e80c51bbd00f691c8ca522ba471c8e1801d03fe0bbc11381b125ca0a2401e4249853e01448e592390546092402cc23700e219940e383c300b1092602882a304a2075414f91cb22ba471c8e19239003a089c972828904923cac71c82d71f1d092665283e506b600f40d881ca80a3) (ReplayFast.packedGroup 6 0x636083818d001a071c5b380cd06ca2bba0e3c2a1075e07dc0c680171675003608a800c831b06340e3941f0fe23e849038fa51df600345fd859b0996073c3c6872e838f507c3f88fa1240e3bec006818d0aa22fea0c6c00d0942507a0bbc077001b05dc09f83d1001905de001817306aa197408740f582ee3e2c07a8f9282ef05dc37786fb1efd05de7c686f11ee9036606c8f8b1f26155c07ac6f51ef9036676886ef0df6155c7bf40778012071c22c923d00ee036407a80a127520eb45f440f5a3e2002206cc1c7001248f403b845901b22ec45f493a927ba02849cb814081b3071c004923d00ee041c22c86f3028203649cb80a106ce033206cc3af00da0634050407788b216642698551261e1e3c3f8807701b2116437992f718d621bc0a080a1027a0d0483340d996ba2ec41e480d880ef15442698599261e1fc428287d900ed00260f8800903aa071c22c817701ea02840c5859909a61544987878f03d107c600481d5038e11640f88a7302ee03d405080e3031507c67d1800903aa071c22c81f116da19f4331817701ea028457780a926a507c600481d5038e11640bb80f50142062c2cc84d30aa24c3c3c781f084130a7c5d041f1853e4e3c5d041e98e6603ac2c491df168e293414f874b16f9062e9d4800503160a7c39040f58aae496c1b8858903d204449038889111e1e443d181cd02b606d409e815528a203d20f4c5570b32134c83380e3261e04f44ed8a7282ef050436c92b50e5a028444785570f46035400081cd0b32134c24e815b03ce0b04298400983aa116400481410db24ad49ee872d0142021444785570b32134c3d181cd02b601cc298849d0c6207c40f3400983aa002434f87f11f46298c9ba8a20801300245c887cb148100260ea81c70d3e1e3c05c8459079e07a4004939317622d747e58fc9162e05dc05080a927e500261818a33149a298c0048a2083d3075434f87f103d21f6453141e983aa1a7c3c7834683ab04fc0068087027d071e900879d0fe6071c0ea82e5027e1f64998801f04c107560e38003039718940b941c7a4021fcc3ce888926221e644418669038e07340ad92070e5a1b440398c01247a507c5f441c7a6221e543e780cf24021e740e6815b1112481c39686d10db201cc0a08111010a042c9218bbd0cb2036c5914099a47a000a03bd24f17d100261b280090542003a004c14101723f2c43787f1199e19641e28077079e3f240bb82430012028433680270426082a004c14101723f2c43787f11f4a333c32c92f51c02050404c8009180102663f880b91f9615c42bb8098838b053c0838fa107a21cb436b80850b32134c04c418da6ba2ef20c5d3a916d105c60c680a082070c6c0c5810282d707a494e412f81ce19f40b88dde8013005c1e8824f010a162c1d88fab00460f6410a896f210e1fc43f9865b1f4a076c3c881cd25e205b40b380ad0066002409785df0e924e74120844d0f8e1f2435482d10571051e3f893ae82830a4c0a38bcd01aa050484b4159a39e03520a3c15917ae051c149810702d61ccc0288bdc82d70a4c0a382a3170e041c4cc925101ba2f720acc293028e133484b80d4828f051c5e6829302b22f743998a5902d64bb414f8bd70e962e1a0b5ca5916a603140a38bcd052605645ee873312fe1b220acc3bd14b205648ee8bd682b31224149414794b2051c1ed87f102b21f2c5eb415991de0a4a0a3c3651619050e8f980d482830a4c2638bd70526132c3e58a5881ef528420440f5a65e2f0206ac6e900021b5c8fb409b86aa0172043cfa3003d003e007800680bb001c01bcfa3003e0032003c2d9010e0b4c00382c700ba162c1de830f23a24ad401b405d8126026c003c05d0126001a043c05d0126021c003409b81d6071a043c05d0126098a02ec05d000a00d44bd82bc80bb0af41d7803505b20f6c11a9441139e1fc43f986d30daa3e943c881cf00ba03540e386b501361ec42bc8087265e194435b80ad02ba050c37040d5806a0af41d789cf02b608d43688093196a03ac128859d215605640e540938e7a007c0b5825106d6086c16c8735243e1a241e188891116223c8f094050f221f043a987a301ee03d40a092f50dae059c0e281470e821d6c115809303aa0d7c31f80d5041108ae36b838905ae116a0e2c6d7243e22243c8888b0ea60ed40e28589056e04fc1c4845b0d660b2c7f09073046d05061da82d9000a1674269813f0c7a05040e28589056e0e543be8ca920a632820a0c1470282051432f416b84360b4c15d836d04f60f2c39a8689021650143e6815b066a0ce43198e0102d64214654421b8606007c19881c7061e4ad49ee921f23c6072c002888b0fc6086c1da82b5069209f491f421b8ce6094210bc3bf09e105ae1b683bf05761c3470080eb0d96121417c823b04d208dc1dc825881bb162c0b580dc8227017c3d981d8816b0dcc03240ab87ce044a053c73504c501a603480ab014e02d46d5420f8b9a12b2104c63f06be1c120fdc591000507ce0f9947b165907ce332866315e107a612780c525590436086819683cf065c2b741d98c3643d20a6c0c50299067e5ff866716d9065e236804f1f5d05c606392ac82c3163483a4159828a0d642ba858908be0ada0abc671065d01461de8c2f00a103363f280cc81bb1a2490f940523c208b444440bd9cae370c0c48e36816b)) (q (ReplayFast.packedGroup 6 0x134c031c1af016a00a403183e71311018e014864d016a06bc222811112b6069c0a086d71ee500a6109802900c6011405a81a3035e06a42cd85f910be10242c681fd1856173418080db023e025487f856a80c7011405a806f23e20292014c213016a06bc326820b005201bc432928d0b3617e40db80b1095100a610980b5034606bc2cd809d04160cf400080850412086c24a80290a16076471f402980de0294014833d000221247228e091ce207ec6ed816702da02b40eb866f00c5082e1058ea51d7a05ac74a42138c9a02d40d781a90bf2084410981a9016a06bc2fc82110c9a02e41128ebd1d2a043c10a8eb2844b06a405a81af0bf2084432680b9042a086e10d81c703b23ac210dce93029e3a4210ac187035206bc2828215016a068c2db87b6842b31846488ca105623272109cec71d3e07647684211808a03da105c20b031a0764747420b9d4605c474942099d7a142c72341fd8b1a0bb20fdc8491b0e08920fbc20f1fe902d601b8007016a00dc1ab80068013112400441f1887200220f4c43b0011076621b8008811b023400441d58a9a00220e9c4c10011072e21a8008838f10cc00441c5887e00220d3c5430011066e2178008831f10b4004418d885600220c5c4290011060e213800882ef10940044173884600220b8c421001105ae20f800882cb10740044159888600220a8c4410011053e21e80088287190c00441418c7a002209fc187067d017e02f81d8801f003c12b413b80b629aa09ac39106b9049e007934681870ef406140fb835a03ea087c4310011042e1de85c51f9903ce1548017055d036e012808524b2044204ac0950b61022e045800881b311cc6b640d586ce12aa055c36714c901ce0228072813740242df92a52279024e0dd81830141023e09a8139011306cc0b8404d809a002203bc4b3001101ce42f82110811003e0fd8591001d01c6037848f02c2106a034c0090c923a7a024c6d7000900c6018836906ca0d4c561403180622a1a020c08f001100360348009801a002413080710bf20024006804100920982020c00d001201c41308bed0bf20102038c009001a09842ab8acb0aa201ca020c00d001201045318f2d17cd01060068009020e01c40208bec80e30024006826100e22b2c2ab800d001243241304071801200340388073a7522fa2038c009001a0984008804980ee2f9a020c009001a0984028848917cd002600480710092010403993a90ba20012039c09b012500260388049012648f40048a6c80e33e8c0838041011201c4039814500122eea039c073053604045cd829f16cd01c604980490e660104044807325da02ac06a814500e103560808b4703622da2055c0490e664bb492185910e1a01cc2cc855109a61eac830847109f635b409e86bb02022bba049c04100e6024c37591df0b122ffc1b08145009217446fc8c00812702245e08093149a0a8c5be808913020372049c07301122f0497880c5168e3e8c14f8b7c80e34ea45de404180e2024c507807101420124020848915b5010603880a100921c34399924300761b040ab8fa3155a166c2dd844f0d1a137c02092fe812701c44728049020e0a8c55680dd247a2b6a044c08904c607f402487330156024c5ff40ab80921ccc03993110012005c5b6409380921ccc0388adb27521744600408980e601240388141012604f499780ab0e660222055c1590091024e06a8141009201c47d786cb01c6022695a8ada80e70124044878f1f423e9403880931572073439692f502b61b440398bbc8127012405b8092813748f402440938136024c044878f1f4a1e4402492f501c6042c5de409b812602243c8810b1781024e03880a10f1e23bc024408981121e3c7d080710126481c56b4093811201243c9808327fa024c01d86b3076a1f7c3c78fa5028a0d8497a82e103ca193491e8b23047e062a049c07115b630042a28163033502263cc88830f2a1f3c3c78fa1009202243998fdb243e2e8414f88ef054605ac0bb8b6d01b62c9a044d1cf009301240b2813f000605cc15180dd024d01260388239020e0b941b0810700e208e40e980a90092193404480ab1b2d01c604d8093239e026c049807101aa0dc48df925b07823a341af8b27058e1ae447091cb1dc101c604980f30136024c06a91bf24b60f045e08b470cca3b5c0389013031e144437280d881e7098c06a409b8666024e049805d8e66000c02e40938126026c079817317fe163c26381428137026c079c09301aa038c39a409b812605040b980d50aaa1b649f180010e5a03b44448791013629cc15190af10ad026e988818d16d9024e07980930e66043c04d812f16da0a9414f8a731f462e82097cf2d00a1043e4e48bff02a207f45dd409b849e05dc312812f0bf60a8c5d0409381e6053c04d810f0396026c08783b901e6053c0018093063e007a079c3710796069c04d810f077203cc0b281fd02a204ea079c1730006024c079801e834f163c39984c723e6069c08382a3038a2e744e880dd1801071636b800109ea11948f141a78b1e131c8f98733004a1b5c000820f0912163c53991e31f4603b45d092ff053e3fdc011410ba56a042c0a0419f89a6439a0c6cfa3041105de0cf86630cca2d9a06fc5570141008e26380df2202069c97f400d801a008c1d787cb07b207143f84023831a29b4011817714e5) (ReplayFast.packedGroup 6 0x19f44f880cc81cb406c8a340cd819a16e407280ed1eb605947b340ed838e05c47a840e59e8e3cd40c18f3c819b03340be8215031a3cd2066cf431ede05c47ab40cb89224ffa053c00f01cd01c605c807081370694030917e80db124c7bc405b80b63ce46cf818f1e61016e02d81f102e63d3202dcda902d636ca023c51b10e1010e2db85d88063072c6bd401780da2d7a008c16d0b72082a007c03100860ebc1e987f128e603b43f28017256e3e8439786830e5a1b4400780e5040e3e940e6815b0086011c00884cb11de129c5ef8ba3109221d200bc04302ae039400b82070086004408380cd022a2dba021c0e5040e010c04d872f111221e43c880110996005c5b089b9001e041ca0291e107724c447e6815d01da2fbc02d92ff074618b407f8bb5028a070405d80cb014e004c13d90ac81ff1c3422780110b36132c2c6820701ca010c70084bb0cb206b40f58ccf1635026e0728017040e010c5b0800f00221a0c3448b9501fe2c6c97f8bef0c4a0c9c988805b176a1e3c04d8fa502bd064e113837e806300c4007413f827e366c78c818b02a23c5c8618f2880630da401841759ae2071c6bc413f9b363c540e58f1880a7072c74a4031801e010c09f818700620aec07983cf06ce005c57683410022041c0ba813b0e6e3f3443b8fa51f421cbc02981d082eb0aec00b85e682af0d9c00740fb86d201040ce40e5a752003a053c15702e9003e008822d0aae010c11a80171536004410f84cd0b1e0394544863f0b36113c4bf80ff014e1cdc254908b04621a343458659001e48b455b837f21860892072c043002e08d454d8aab047a08b429d8011043e13342cd844f12fe1cdc9fb80ed01f603940d684a9077205045678e0109ea41cc0c986d704422adc10282cf199508d610f8115002108c6008821f099a18fc1648683248908b600885f9043d08ae64e8c9103e2047a112c35f092d088636b920723ae1c0a10fc01123e20282029c68300a5087610e821f031a066c6de421f9b5e05647ab421d9b823dbc0c78f5a8437484400841d9843236f46d281d91b81086610c8f4302b23d1a10cc1e903e23dba10ac17d1e8d084e0cd8d74840f07fc84b801083ff132c00840f789de03dc20d40fd81fa35d20fdcf631ea250fc72841f99aee06346b941f59eea05447b241e583ca3d147b281cb1b7d07960f28f3f038a369a0f2c10f03e236e208fcd79023e35da0f1ce9f1d8e07c46c041b79bb6375c0ec8ddc835f20c429685ce82db05b40d78e9502ca3a920d7c1c703063a3a0d4c141034e1c220d1c011000d05f60ec816b1eb505b67508e9102e23aca012c043004a021e0438006804b02844bf8043004a1ccc05086d723c61cb444488f7014203b497f8683142e2a4c31f81d30651059e18c8006826f1a9c284412981163602091cdc303b2369a08fc1d91ae1046e6df8dc3031a36c2085cfaf264e087207eceb303d23a42067c0cf1ae235e40b88d7281bb166c0598865223d02ce2cd908b0166417a067c0cf1d2a05cc75240cf833607a474740b590164bfa04cc5991ad901b69d7806d07a21a9c110406d80da0264050406d80da086459e406d80da033c5aa83cf016a0aec1b7938710dd033e05a86d9046902d61b28af081334ea45b7924f0441010e067810b002e02d404c893d019e010c08380dc8133033c331811f0132005c05a81f301fa010a05ac0cf0086005c08380b5023623e406e411b819e042e1f6804281fb1a2417181410d35033e067815b18d2010a067c0990086005c07e81290216004406d84cb0b3603f41f3811b019e028208dcc2b0021042e06d82a3021641f47bd801707ce3e6c8dc820c8217042c32681431d9503f600884cd01b6042c1f383e10132010c1518017016a2bdc90f823d0772223430890730fae03b4159828525fe06b410390ad066a425c4428b15032630fc59840b58022163c26680db07ce02641518017023602d407e411b8022133406d83e70546005c08d8123089e4bfc1d180a71ef60b72094cb2d03e601dc42e410b8d12010a067c3690c9a050c0208d9680ff47c4008405381da132c2b091f480870a8c00880db0e66010c2c6805323de2ad2029c01101b61ccc151804315fe18fc0298bab212e1544094864d03aa01046dd404381b6042c151801702fa312c43f875500fe010c59e407f8546005c0be8c4b10ee3e848e8801109960f9c067807f1711033e0678506823f18fc03b82008217122400840fd8c9a004426682a3002e4bfc08e8297089e303c0538d8281b747a400840b5862e4402053d163225e09dc805401f83a6007a04ed3970141026e008859b099603fc03288591f42026c2bd94310951026e38683c700ca216c3e68667088e08ec1dc925280cb199c021c077003f050435040118006004400f834a80230194001827b01e60efc00880430e6a46fa021c27b01e60194008837302aa193400b83bf000617f404d87350085026e0ff81e3013a07949de810a80870dcc1c981f50086104a008c27b013603cc05380f301360042053c3090302029c09b80fc814f060418481f9050e087a04ec1ff20e2078a04dc0f300ca000c0534011803e000c00b809b077a1a240018011060a162c4d1409b83c609c4189824480c71ccc1e185910136170a014c0b5005206a41b98063029616641b8809d18de12741918fae813b))) (q (q (ReplayFast.packedGroup 6 0x2460488523022613bc06fc12b01bd044e0488517186632940f74091986618dc652811d1092364c6198ca5203613bc6c480971ac6052c27684dd02aa127c6e3857d1abe4a1c24c87a702263712040cca502a204e40408041012205c44248165203613bc0a584ed09ba05fc717818902ed05fe0aa848f0bb105de0a88159081632946918f051cbe3db40fd849f250e18b470987a71ed61ecc8cd4165994a05920b8c0810a4613bc0954091827202040a881591ec634c46528155091e1394313408182a2056431b817104363d8c0bb884906163c1c24a81450926385480d8f771de2466c3da87bb203200bc3af80810122093c0738df282ef05640a881711ec634c4652817382ce052c269832a82e3054465280df02cb054c691811c82a7048c0d541398c6e08640a88f3d02463d2a08fc14501bd032e03780450195036603780d8823b13740f7410b9eba05446d840f781ee042c6d881771b71042e0e2818f1ea503de7b28dbf03163d62055c14b02be1d7204ec09d01563dd40f48f44817b02f47ae8f3703d236c205ec0bd02e2066c6d340bd9b8605cc7a4407d80fa0e640a880bc8197080c07b401b8036048c007809380ee19340a08eb2811f04e40b2401b80360692044c0612085006e0ff80cb0246006c035c64d023e05040a9401b823a032c09191c90126193405c83e7226e099c139801b00d6305200dc85f0016472404480930036023c1bb86730215006e00d90c682cb12440bf411d8142032c3268123028235e475e819502a6472471340cb83fe15b408e81230172059428e81bf0aee079c06581ed0e9d079e2b6864d0246082a0dfc1650a3a048c054802926f2047494d4165815200a42b6864d024606d492e806f0415054e75e81f11d29028e0fc815903363a8a038c1670296028a02dc05b00e2016c0a98da102ca36aa0d2c14b02f5068e0aa814b026d054e02d818b03963cca033c1bf222500d60b38157006a052c269822f00cd00560d181a509a6055c0b3814902a602e400a81e68217059c085403380661a720cfc4d30429042e0a5819e811f08a40c2808f03f900d60ff810a804f009c01a40f781ee00d2066c0cd00690046008803481ff03fc01a4211842200d205ac0b5006907f60fe8034842b44cc01a4099813200d206ec0dd006902ce0598034840f111401a40df81be00d2039c0730069081634f80348047008c01a410d821a00d20cbc1970069079e0f3803482c3058401a41ef890200d202cc059006906b60d6803481c7038c01a41eb87ba00d20f1c6fd0069077626a803483a30a5c01a41c1874600d20d8c7ab006906be4778034835725fc01a41a588da00d20d1cfaf006900ee01d8034833b16ec01a4191a39e00d20c6d1eb006905f684b803482f740cc01a416ba02a00d20b3c5990069057e2d6803482bb155c01a41578aaa00d20aac59b0069052e2c68034828b131c01a41378b7e00d2099c5bd0069048e2dc8034823b16dc01a41198b6600d208ac5910069043e2c78034821730ac01a4107838a3dba074c5f90069036601a80b90bf2036480a80e90232219497f40e9806a163c91b81190745036601a80d7023a0e8a06bc0350b3601bc0ee876a81a3317c06893f51ad103460ca81911c39030e84a8034816f154401a407783a601dc00340878cc628a201bd0290016449201ac0370345009e1e487ef201214a435684528007000c2aa817b01ae134c9e19483212e163430c848f0172149c0df802702a64a6c09940038006003c0b34003816e00a42ce8003010e00d49e18553045e3234371816e810f000c04340b78aa602dc0bd80b909a618642ce81b302a606fc22b84e503c502de0bd84d32786186437181b906e21ce40b781b3037e054a055c15903e23d2204ec1231b7d01c60e28177021e3672035cca102b23272031c12f000f018c45b800714f2162c0358a5b23a2222444787910f464ad49f180c3039901ae0318a4f00d60394532400780c6293c0358a65016e001a035c3d100c6293c0358a790de6296c03880ab013901c61d783d1000e1a9c1eb406b80d60d94511406b87a204dc0034063800e018c0388a6480c701ac050814505be29e403181b1000901ae003855700d60014618844514f101ae003814b14f245940358a5a80e31a9c3ec4043800e00840028043044628ea031c223000d010e0108005000e473c0038063145e01ac50280070aa2075464e81410172001c84b84d30b1a1664021807101a21b4407440d1800e425c2a885990e5a222444588790ea6135c3818a350d660364238846f035501c600385510b1a1eda035d0970aa216640bd8371290613cc0da81b900de18c40a981bf00e1018e8e8888910f2001c2a884d70bf228d2010c0d11462008451692071112223c43c87a300c64bd45024063800e0dcc2ab8155036a06ec031806b14763efc3598c4f02150346903888f0f4622243c8810714761b5c068889d12ae162c0e680c323c5041e0688a2d020e28bc903888f0f464bd49cb8a04820f0d3c4bd40d181a200860108c31147500860108a05000e496c0f78a2e80430d842a28021000e1acc35c803b147503fe2c684ef09ba13b43ac40ed8dd2012400040e5877e0db415d80e5000e098c39982bb077e02e432680ff0cfa27c40768ca5035e405c60740ff800e098c326829f0022303c0d740ed800e) (ReplayFast.packedGroup 6 0xa6014864d1b8500a675d864d0396004c0ae8061005200be05084ef00f900a60e580611a8a004c05c811c8027004c07b81e5005200bc01b8f69038a370a01bc159029e36e2017c0f703ca00a40fa8dbe805306c40ce80368027393c326809d005200e46df8f7500263dd40cd8f591a7202e409c80f4802736fc0cd8f591a72086c05c84950c6205140b98e170142406c424841b09263bcc7848f79005e18541408012807300a43268e4f0072046c0ac818f1eb900e601e809d017205140b98139203621240898121008a05646c68dcb00723592022cf8b1dee00e471b403d987605646a240298c9a0274068804f03aa02746df8f7503363d64953805f0d2201b2012c08500430154012401383ae015c02a808513aa37d408480ad01f2004c3b68169226900760a587b68003003c0ae800100d20214010809b008a500c00e8077081211ac2e690ff094d000605c806903fe057c0918085196a00a404d8045007a225c107800080d3082c0b6812300d1002e0878155028a002c099407983aa03ea037c64d03aa05040058ebc806b068400840299b023b440cd8eae8023004401a833d00fe0574037902900aa0214000814104110046326806702ba03a4008840d0812057430480290c9d019e0ae81a280ab057402a40418c9a010202dc4ed019d015602d82070c9a03a402a807f00ce044403d80790cfa069c760407980f201fc14f93e480f7015403c807f00ce0324088807b04160cf403794e11092027c3a78079005201fc03380a524ba06d411483cb223a0cdc14e838b04f20aaa03dc07900ce011420485c9041e027c2b581fd0342025202ac0790052124c03d864d0416011402a407b8c9a01ec1f281a280f7023433e862b00f23e6c0338029011e0f3414686e9041e1b948dc878500f63292047c06709e90236033829f09e901ee10681f280ab1024304805480f305540ee80670c9a01ec424814b026e0f9c0dd81b9026214b403c93ff030a17542e485cf0d9e015203dc14b01d21934105815500ce04dc1f381bb00f613dc107805480cf00d403383e70321019e0ab81b902f202e40b3814b09a6019c1664087814635e475e818f1d4901c605b807080b705740d2404ba0da02ca006c05b00960032026c21b13aa106c81485c927160134058803f01b90086043802103160544752404181fa01040ba40879d42084c75940619b4e05447a4405380de036441b816a8093003c054403d864a393a00ed4030381002e007815d016e00f400580010092022c04686d7151d002e01e800b02ba003c05480b70296083c0fb80cf0c6202fc86e86e50d5e140400e804181fa0544029401d82aa002c0ae800f0152033c00e8466807b057400780a9001635c43268d79038e03f40918d808017002c091800f0126050426e80b90c9a32840f7400b8016052c06140219af2060c6b9400b82be02e400584770c9a00760a08ca08017057405b801d004a13bc00780a90042002c1e5837b0302040a005c00f02ba02a400e84ed0076406c030834102be02dc08880250a7600f414f804100624a9c302874f001619dc20d8655051e0414055404181523604020808b010e001a01ec67d006227c40b1808b007901861f4864d0782424433e808e8043406c0ae80b7003a0094277800f0152085c374864d01da000404587430505007627784ed02ba003c05c801d203600841bf837d03263b9c15d838f2209007600e80b902be32d423b402182ba03fc0cc8e8c803b003c0ae801d06fe0664054813e803b008427784dd09da057400e837d05e604d41e282fb073a07ba00ec021080a13bc26e84ed0576018417f929122c6007407994911f9615ec8154061871e0e440f7402b8056042c04c818b1b8500ae7b48f53033636e2010c061016e003c04284ef09da057405480a1203602441bf837d01d600ac0738021012e356c05a80ae812f0214050802101ce02a40038097016b04846e18db9109202660c1810a812f28646ad40218082022c51480070c4a0082048c15d001e02a404b4061816e003c27784ed02ba02a42ff864b1fea18a4048901b224a018404bc0ff033204fa030c37d0326018411940918bfe192c31190c303a1023e0f980318062017c6bd818b1d6900c60188ea680bf00c402f864d043a048c7c2819b1ebd02060a280a080bf00c402f864d0439017e0918dc88063017c32683fb03b200c40488ca51866023c0af8081091e138406f408f823201e408f817f030e023a048c1e91d9100c602f8091006236da048c05f03963ad2040c10f028a48b202fcca50102024404b805f028a026432680b48133051408e93f080bf020402f80979a7a34242ff826480bf02046528099091e041c0b08ca50272406c24a8493109200dc04b811300bd041e040864d1e8d026674b815501220204652809902c2329401b814b1ece15f40e284dd1edd026680d80910102126c24c8099109200dc7b38097038a3dbc27684ef00bf3bd470c8f811e163e0c71a805f1f764a1a04cc4550932126c0488081082a02dc04c80b5820e3d9a04cc5ff224a078408681970d5a13a47f84091810232946d28dc1186617fc04884090296002c8149075016e123c0bd4091986632942278099060e02d2040cca50102369461980911b7a053c6db812b1b8e04e60aa848f09c504ae04886fb1b79044e0aa848f09c9)) (q (ReplayFast.packedGroup 5 0x404002406d801e509a034c00f0409008e007802280c7074c002405f8116001202cc15503d5014e007808480a3003c088404b8f960012021c00f13a901060078468807f449c002403781de001201ac0f1000900ce06280048063031c002402b822e001200ec00500ba1c3408a805500420284009819d028a113c0e98d2b0a310056007803f0095001e00780050142379c3a68128800305140be80b901d20004003804102aa00140a284050ed6017c24181bd03be3032003c155001e03a40a2817d000202e402981ad00ea1daa002c0070086003c00a8005000e002c00e80e500550076007800b00c6001c005805500d2028200ac0b7001e02e4005800700aa02840ea8141029605f432680711a5a00742488086800f003c00380850016005405080b70c9a07540a08ebc800f001c01980310276002c075801b1c01001e007800b000e00cc2c480150142151452580d50a2500c6007800b002a028400384d710ee3e9497a4015801e00cc0058007002a00c409d942f09ad00c60aa800f0016001c01980150b12057408a81370dae006c0d38141240e0884444888b0d661e443a993a5024e06a41d483c914960b5c01c81c8802b003c042800f0066000c52b81410db21cb44458753006200dc1a087050d660052018c155001e00cc028811500b2000c52b81410016057409b801b0172001c018866714620f249d286b324120d243398a4a8063006c6528031092200d4108864d0199014600780330016001c028813a80b305540ae80588087003c02e800b00aa0284003801302b60734634879d0f3e1e44041931100860a7c03c8a1a80d3003c2a2800b000e29542c483610a2501963aa80648067003c1d7800b000e0c541ec87f10fe61e446358fa11f4a076c019403d82ba1b1c9c5803d00d200d4326822b02dd01a60aa86470c9a18c40344053816e010602980408003193400040678c9a14b40344061828a05f2019d21f0065016e02d8086802b0cb400a405382ba014a02fc0d70195015e08c919e809f05740a44047828a4402022c011036500be02a802e807b02dc0cf403782ba00da01cc00f029a147c0034037802206e2014c00f005e028400393a900520212017c00f1632050c0c3802f004a057432681a71d7900be58c8003179e050c1a992090d660052015c00f01d900a600780b7030e022c0ea814100e219346dd401381b6019c054801302ba00a401780130052057404093ed002600a4015815f0a7602e431b8037017a30ec233403783d2078a017c4ef0056054c050402b81a6393a014c013005218dc0158d810c6e02e40f481511e7e34ac01b815d005d00de0ae80470ed5) (q (ReplayFast.packedGroup 4 0xc00280391bcd000e05380050072003c0ae802f0b1200440018889111e1e443d181c3039a04f40054003a40e1cb402986d900062d42008c3b9007e01943ca400f80c600546ec400580c60ebc0a393af00963e947d081db0fe61fdc00b81cf039a1cbc39687910eee1d540198071006e00d409686850d0e1b4c0158005005a16ba005c15b0089001e0058007004e003400781d5034e0284028802f025e0302007c00b00de02840ae81410c9a3af2006c0550142017c006864d028235e2006c0550091001e0038059000e0154050805f00ba00346c0805500ea004a006c00f00760174386864d001a015c012400f80aa028402f92cf1829003602a804900b5001e0138007005e00c40ae8187079200343868115031a006c9d28011034e003c26986c70c9a013c01e8c43036e37743588139014500461e48115000e05740c6801b274a009c0178031030e1c346ed8c9d04fe01ac008804108ae0584007806701c1001e01383c9001a00a40188007002b028402f81d50246376c6bb8043024900360318115001a028402f80c31aea006c00f8073003200a2006c18702ba00bc018817d00c6003c0d38deb009a0054006402787a201a40a34025882a04543868491004d003e007802480eb003c044402782aa009a00fc00f0e99001600f800480e3) (ReplayFast.packedGroup 2 0x70006043c00280610002008a002c003000a0504031806100aa0514010805f0c9a37b40368db4800b018c0198055000a0754010801d01c62a92002c003017605ac1fd810f008e1964019805502820014004805f003a08045524005835e2052001c00d014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30938 : (runProg 6 (evenMask 217) (s30938,get4 s30938 0) p30938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h56 h60 h63 h64 h80 h84 h88 h100 h103 h106 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u79 := (R u15 Z724 15)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z932 u84 84),Z4704,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1737 u42 42),(R Z5777 u100 100),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2552 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z147,Z3878,Z147,Z147⟩,⟨Z1167,(R Z4937 u84 84),Z1167,Z1167⟩,⟨Z1968,Z6264,Z1968,Z1968⟩,⟨(R Z2786 u120 120),(R (R Z7437 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4260 u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1359,(R Z5340 u84 84),Z1359,Z1359⟩,⟨(R u106 Z2187 106),Z6538,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 Z3072 60),Z7583,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4429 u100 100),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1469 29),Z5515,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3417,Z7833,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z991,(R (R Z4789 u84 84) u100 100),Z991,Z991⟩,⟨Z1821,Z5986,Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3992,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1230 88),Z4960,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u103 Z2022 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7453 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u88 Z389 88),(R Z4296 u84 84),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1392,(R (R Z5373 u84 84) u100 100),Z1392,Z1392⟩,⟨Z2223,Z6608,Z2223,Z2223⟩,⟨Z3200,Z7718,Z3200,Z3200⟩⟩,⟨⟨Z593,Z4491,Z593,Z593⟩,⟨(R u93 Z1496 93),(R Z5549 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2446,Z6841,Z2446,Z2446⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1065,(R Z4816 u100 100),Z1065,Z1065⟩,⟨Z1837,Z6036,Z1837,Z1837⟩,⟨(R u56 Z2647 56),(R (R Z7298 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u14 Z256 14),Z4029,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1292 93),Z4989,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2049 56),Z6378,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u106 Z2978 106),(R (R Z7470 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u14 Z465 14),Z4336,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1413,Z5426,Z1413,Z1413⟩,⟨Z2249,Z6664,Z2249,Z2249⟩,⟨Z3317,Z7748,Z3317,Z3317⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4535,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),(R Z5615 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2485 u80 80),Z6869,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3832,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1121 u24 24),Z4847,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1940,(R (R Z6174 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u56 Z2747 56),(R (R Z7404 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z294 u78 78),Z4078,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1333,Z5027,Z1333,Z1333⟩,⟨(R u106 Z2166 106),Z6436,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 Z3018 63),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4377,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u60 Z1429 60),Z5458,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2313 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,Z7797,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4597,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1641 88),Z5675,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2518 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z4738,Z941,Z941⟩,⟨(R Z1761 u100 100),Z5809,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2556 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z158,Z3882,Z158,Z158⟩,⟨(R u88 Z1175 88),(R Z4941 u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1974,(R (R Z6298 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7441 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z354,(R Z4270 u84 84),Z354,Z354⟩,⟨Z1370,(R Z5347 u84 84),Z1370,Z1370⟩,⟨Z2198,Z6552,Z2198,Z2198⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7617 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z567,Z4446,Z567,Z567⟩,⟨(R u93 Z1484 93),Z5523,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6801,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3427,Z7840,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨Z998,(R Z4797 u84 84),Z998,Z998⟩,⟨Z1825,Z5998,Z1825,Z1825⟩,⟨(R u113 Z2605 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4002,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z4967,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨(R u103 Z2027 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u49 Z2913 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u88 Z398 88),Z4314,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1396,(R Z5384 u84 84),Z1396,Z1396⟩,⟨Z2230,Z6624,Z2230,Z2230⟩,⟨Z3209,(R Z7722 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z605,Z4496,Z605,Z605⟩,⟨Z1500,Z5572,Z1500,Z1500⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6848,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z4824,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1844,Z6062,Z1844,Z1844⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R Z7302 u16 16) u80 80),(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z263,Z4041,Z263,Z263⟩,⟨Z1309,Z5000,Z1309,Z1309⟩,⟨(R u103 Z2060 103),Z6392,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2990,(R (R Z7474 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z483 u42 42),Z4348,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u60 Z1417 60),Z5434,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2260,Z6676,Z2260,Z2260⟩,⟨Z3321,(R Z7758 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4553 u100 100),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1535 93),Z5638,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),(R Z6877 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z4854,Z1128,Z1128⟩,⟨Z1947,Z6192,Z1947,Z1947⟩,⟨Z2754,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z298 u78 78),(R Z4084 u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1343,(R Z5314 u84 84),Z1343,Z1343⟩,⟨(R u106 Z2174 106),Z6500,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7496,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z528,Z4386,Z528,Z528⟩,⟨(R u60 Z1433 60),(R Z5467 u100 100),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2317 109),(R Z6778 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3382,(R Z7807 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z895,Z4603,Z895,Z895⟩,⟨(R Z1655 u80 80),(R Z5711 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2523 49),(R Z7000 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,Z4742,Z962,Z962⟩,⟨Z1789,Z5960,Z1789,Z1789⟩,⟨(R u49 Z2576 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z162,Z3886,Z162,Z162⟩,⟨(R u88 Z1180 88),(R Z4947 u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2008 103),(R (R Z6310 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u56 Z2841 56),(R (R Z7445 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4277 u84 84),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1380,(R Z5357 u84 84),Z1380,Z1380⟩,⟨(R Z2210 u47 47),Z6572,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7629 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z574,Z4451,Z574,Z574⟩,⟨(R u93 Z1488 93),(R Z5532 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z6812,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3452,(R Z7851 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,Z4802,Z1005,Z1005⟩,⟨Z1829,Z6008,Z1829,Z1829⟩,⟨(R u113 Z2615 113),(R Z7271 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4008,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u88 (R Z1253 u84 84) 88) u120 120),Z4973,(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R u88 (R Z1253 u84 84) 88) u120 120)⟩,⟨Z2041,(R (R Z6342 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2942,(R (R Z7461 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),Z4322,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z5406 u84 84),Z1404,Z1404⟩,⟨Z2237,Z6636,Z2237,Z2237⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),Z7733,(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4515 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1504 29),(R Z5598 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2469,(R Z6855 u64 64),Z2469,Z2469⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,Z4832,Z1101,Z1101⟩,⟨(R u109 Z1905 109),Z6084,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z7372,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z270,(R Z4058 u84 84),Z270,Z270⟩,⟨Z1317,Z5007,Z1317,Z1317⟩,⟨(R Z2107 u42 42),Z6408,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2999,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z499,Z4352,Z499,Z499⟩,⟨Z1421,Z5443,Z1421,Z1421⟩,⟨(R u106 Z2269 106),Z6704,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3328,Z7771,Z3328,Z3328⟩⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R Z4565 u100 100),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨Z1606,Z5657,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1135 88),(R Z4863 u100 100),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1953,Z6212,Z1953,Z1953⟩,⟨Z2777,(R (R Z7416 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u15 Z305 15),Z4099,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1349,(R Z5318 u84 84),Z1349,Z1349⟩,⟨(R u106 Z2178 106),Z6512,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3055 60),Z7547,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z536,Z4401,Z536,Z536⟩,⟨Z1445,Z5476,Z1445,Z1445⟩,⟨(R u109 Z2321 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3392,Z7820,Z3392,Z3392⟩⟩,⟨⟨Z901,Z4616,Z901,Z901⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5720,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7015 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z984 u84 84),(R Z4784 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1810 103),Z5974,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2587 49),Z7158,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z166,(R Z3986 u84 84),Z166,Z166⟩,⟨(R u88 Z1184 88),Z4954,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2015 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7449 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z380,(R Z4292 u84 84),Z380,Z380⟩,⟨Z1388,(R Z5364 u84 84),Z1388,Z1388⟩,⟨Z2219,Z6588,Z2219,Z2219⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7711 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z585,(R Z4473 u100 100),Z585,Z585⟩,⟨(R u93 Z1492 93),Z5540,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z6834,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1015 u24 24),Z4808,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1833,Z6024,Z1833,Z1833⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7286 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z244,Z4015,Z244,Z244⟩,⟨Z1278,(R Z4981 u100 100),Z1278,Z1278⟩,⟨Z2045,Z6350,Z2045,Z2045⟩,⟨(R u60 Z2959 60),(R (R Z7466 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4331 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z5420,Z1409,Z1409⟩,⟨Z2241,(R Z6650 u64 64),Z2241,Z2241⟩,⟨(R (R Z3313 u124 124) u127 127),Z7741,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z616 u80 80),Z4529,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5606,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2478,(R Z6862 u64 64),Z2478,Z2478⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1116 u24 24),(R Z4839 u100 100),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1924,(R (R Z6112 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2734,(R Z7391 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z285,Z4065,Z285,Z285⟩,⟨Z1327,(R Z5016 u100 100),Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z6426,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7483 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z506 u78 78),Z4369,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1425,Z5449,Z1425,Z1425⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z6716 u16 16) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3339,(R Z7781 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4571 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R Z5666 u100 100),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,Z4874,Z1146,Z1146⟩,⟨Z1962,(R (R Z6234 u16 16) u80 80),Z1962,Z1962⟩,⟨(R Z2782 u120 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4253 u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1355,(R Z5329 u84 84),Z1355,Z1355⟩,⟨(R u106 Z2183 106),Z6524,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z3062 60),(R Z7560 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z547,Z4422,Z547,Z547⟩,⟨(R Z1462 u124 124),Z5509,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2325 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3399,(R Z7829 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z926,Z4685,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5745,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7030 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z933 u84 84),(R Z4735 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u106 Z1755 106),(R Z5781 u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2553 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z148,Z3879,Z148,Z148⟩,⟨(R (R Z1169 u24 24) u31 31),(R Z4938 u84 84),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z1969,Z6268,Z1969,Z1969⟩,⟨Z2787,(R (R Z7438 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z345 103),(R Z4262 u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1360,(R Z5341 u84 84),Z1360,Z1360⟩,⟨(R u106 Z2188 106),Z6540,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7587 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4432 u100 100),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1470 29),Z5516,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),Z6793,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3422,Z7834,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,(R Z4790 u84 84),Z992,Z992⟩,⟨Z1822,Z5988,Z1822,Z1822⟩,⟨(R u113 Z2602 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3994,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u88 Z1235 88),Z4961,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u103 Z2024 103),(R (R Z6328 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u49 Z2895 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4306 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1393,(R (R Z5376 u84 84) u100 100),Z1393,Z1393⟩,⟨Z2224,Z6612,Z2224,Z2224⟩,⟨Z3206,Z7719,Z3206,Z3206⟩⟩,⟨⟨Z599,Z4493,Z599,Z599⟩,⟨(R u93 Z1497 93),Z5553,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6842,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z4817,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,(R (R Z6042 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u60 Z2648 60),(R (R Z7299 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u14 Z258 14),Z4030,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1293 93),Z4991,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2050 56),Z6384,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2979,(R (R Z7471 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z470 14),Z4345,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1414,Z5429,Z1414,Z1414⟩,⟨(R u60 Z2250 60),Z6668,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3318,Z7749,Z3318,Z3318⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4536,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z5619,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2486 u80 80),(R Z6873 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3835,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1122 88),(R Z4849 u100 100),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1943,(R (R Z6176 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u56 Z2748 56),(R (R Z7405 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4080,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1335,Z5042,Z1335,Z1335⟩,⟨(R u106 Z2170 106),Z6444,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3045,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R u15 Z519 15),Z4378,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1430,Z5459,Z1430,Z1430⟩,⟨(R u109 Z2314 109),Z6759,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3372,Z7798,Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4598,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1643 88),Z5693,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2519 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,Z4739,Z958,Z958⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z159,Z3883,Z159,Z159⟩,⟨(R u88 Z1177 88),(R (R Z4942 u84 84) u100 100),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1975,(R (R Z6300 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u103 Z2829 103),(R (R Z7442 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z357,(R (R Z4274 u84 84) u100 100),Z357,Z357⟩,⟨Z1374,(R Z5352 u84 84),Z1374,Z1374⟩,⟨Z2199,Z6560,Z2199,Z2199⟩,⟨(R (R u60 Z3078 60) u64 64),Z7618,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z568,Z4447,Z568,Z568⟩,⟨(R u93 Z1485 93),Z5526,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6802,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3432,(R Z7841 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,Z4799,Z999,Z999⟩,⟨Z1826,Z6000,Z1826,Z1826⟩,⟨(R u113 Z2612 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4005,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),Z4968,(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨(R u103 Z2028 103),(R (R Z6336 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2916 u61 61),(R (R Z7458 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z401 u80 80),Z4317,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1400,(R Z5385 u84 84),Z1400,Z1400⟩,⟨Z2232,(R Z6626 u64 64),Z2232,Z2232⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7726 u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z606,Z4506,Z606,Z606⟩,⟨(R u29 Z1501 29),Z5575,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6849,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z4827,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,Z6070,Z1871,Z1871⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z7303 u16 16) u80 80),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u14 Z264 14),Z4042,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1311,(R Z5002 u100 100),Z1311,Z1311⟩,⟨(R u103 Z2065 103),Z6394,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u106 Z2991 106),(R (R Z7475 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z488,Z4349,Z488,Z488⟩,⟨Z1418,Z5437,Z1418,Z1418⟩,⟨(R u60 Z2261 60),Z6680,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3323,(R Z7762 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R Z4554 u100 100),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1580 93),Z5645,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),(R Z6882 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1132 88),Z4857,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1948,Z6200,Z1948,Z1948⟩,⟨Z2768,(R (R Z7412 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R Z299 u78 78),Z4085,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1344,(R Z5315 u84 84),Z1344,Z1344⟩,⟨(R u106 Z2175 106),Z6504,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3049 u124 124),(R Z7500 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u15 Z529 15),Z4397,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1434,(R Z5468 u100 100),Z1434,Z1434⟩,⟨(R u109 Z2318 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,Z7808,Z3385,Z3385⟩⟩,⟨⟨Z896,Z4604,Z896,Z896⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5712 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z7009,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z4745,Z979,Z979⟩,⟨(R Z1791 u39 39),Z5968,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2578 49),Z7147,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z163,Z3923,Z163,Z163⟩,⟨(R u88 Z1181 88),(R Z4950 u84 84),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2009 103),(R (R Z6312 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 Z2843 56),(R (R Z7446 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4278 u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1381 u31 31),(R Z5358 u84 84),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R Z2211 u47 47),Z6576,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3158,(R Z7632 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z579,Z4452,Z579,Z579⟩,⟨(R u93 Z1489 93),Z5533,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6813,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3454,(R Z7852 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,(R Z4803 u100 100),Z1009,Z1009⟩,⟨Z1830,Z6012,Z1830,Z1830⟩,⟨(R u113 Z2616 113),(R Z7277 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4010 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z4974,Z1254,Z1254⟩,⟨(R u56 Z2042 56),(R (R Z6344 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2946,(R (R Z7462 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),Z4324,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,(R Z5410 u84 84),Z1406,Z1406⟩,⟨Z2238,Z6640,Z2238,Z2238⟩,⟨Z3306,Z7734,Z3306,Z3306⟩⟩,⟨⟨(R Z613 u80 80),(R Z4516 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1505 29),Z5599,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2472,Z6856,Z2472,Z2472⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,⟨Z1102,Z4833,Z1102,Z1102⟩,⟨(R u109 Z1906 109),Z6092,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),(R Z7376 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z276,Z4061,Z276,Z276⟩,⟨Z1321,Z5010,Z1321,Z1321⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6412,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7479 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4361,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u60 Z1422 60),(R Z5444 u100 100),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2272 106),(R Z6708 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3333,(R Z7775 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z830,(R Z4567 u100 100),Z830,Z830⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5658,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2511 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1136 88),(R Z4866 u100 100),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1954,Z6216,Z1954,Z1954⟩,⟨Z2778,(R (R Z7417 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u15 Z308 15),Z4103,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1352,(R Z5321 u84 84),Z1352,Z1352⟩,⟨(R u106 Z2179 106),Z6516,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3056 60),(R Z7551 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z541,Z4402,Z541,Z541⟩,⟨Z1451,Z5494,Z1451,Z1451⟩,⟨(R u109 Z2322 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3393,Z7821,Z3393,Z3393⟩⟩,⟨⟨Z906,Z4674,Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5723,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z7017,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z985 u84 84),(R Z4785 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1815 u100 100),Z5976,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2588 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z167,(R Z3988 u84 84),Z167,Z167⟩,⟨Z1186,Z4955,Z1186,Z1186⟩,⟨(R u103 Z2016 103),(R (R Z6320 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7450 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4293 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1389,(R Z5367 u84 84),Z1389,Z1389⟩,⟨Z2220,Z6592,Z2220,Z2220⟩,⟨Z3195,Z7712,Z3195,Z3195⟩⟩,⟨⟨(R Z588 u16 16),(R Z4476 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5542 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6838 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,Z4811,Z1042,Z1042⟩,⟨Z1834,(R Z6026 u64 64),Z1834,Z1834⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7294 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z247,Z4025,Z247,Z247⟩,⟨(R u93 Z1281 93),Z4982,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2046 56),Z6352,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 Z2961 60),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z455,(R Z4332 u100 100),Z455,Z455⟩,⟨Z1410,(R Z5421 u100 100),Z1410,Z1410⟩,⟨Z2242,(R Z6652 u64 64),Z2242,Z2242⟩,⟨(R (R Z3314 u120 120) u127 127),Z7742,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R Z617 u80 80),Z4531,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5608 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2482,Z6863,Z2482,Z2482⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1117 u24 24),Z4840,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1936,Z6138,Z1936,Z1936⟩,⟨(R u56 Z2736 56),(R (R Z7398 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z286,Z4070,Z286,Z286⟩,⟨Z1329,(R Z5019 u100 100),Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z6428,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3009 60),(R (R Z7484 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z512,Z4370,Z512,Z512⟩,⟨(R u60 Z1426 60),Z5452,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2298 45),(R Z6730 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,Z7782,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4572 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R Z5667 u100 100),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z4889,Z1148,Z1148⟩,⟨Z1963,(R (R Z6236 u16 16) u80 80),Z1963,Z1963⟩,⟨(R Z2783 u120 120),(R (R Z7434 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4254 u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1356,(R (R Z5330 u84 84) u100 100),Z1356,Z1356⟩,⟨(R u106 Z2184 106),Z6528,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z3066 60),(R Z7563 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z548,Z4424,Z548,Z548⟩,⟨(R (R Z1463 u84 84) u124 124),Z5510,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3412,Z7830,Z3412,Z3412⟩⟩,⟨⟨Z927,Z4686,Z927,Z927⟩,⟨Z1712,(R Z5755 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R Z7033 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3637,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z934,Z4736,Z934,Z934⟩,⟨(R u106 Z1756 106),Z5802,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2554 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z153,Z3880,Z153,Z153⟩,⟨(R (R Z1170 u24 24) u31 31),(R Z4939 u84 84),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z1971,Z6286,Z1971,Z1971⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7439 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4266 u84 84),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1368,(R (R Z5342 u84 84) u100 100),Z1368,Z1368⟩,⟨Z2189,Z6544,Z2189,Z2189⟩,⟨(R (R u60 Z3074 60) u64 64),Z7607,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z564 u79 79),Z4434,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1477 29),Z5519,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6795,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3424,(R Z7836 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,(R Z4793 u84 84),Z993,Z993⟩,⟨Z1823,Z5992,Z1823,Z1823⟩,⟨(R u113 Z2603 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3998,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1241 88),Z4964,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u103 Z2025 103),(R (R Z6330 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u49 Z2902 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z392,(R Z4308 u84 84),Z392,Z392⟩,⟨Z1394,(R (R Z5377 u84 84) u100 100),Z1394,Z1394⟩,⟨Z2225,Z6616,Z2225,Z2225⟩,⟨Z3207,Z7720,Z3207,Z3207⟩⟩,⟨⟨Z600,Z4494,Z600,Z600⟩,⟨(R u93 Z1498 93),Z5554,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6843,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z4820,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1839,(R (R Z6044 u16 16) u80 80),Z1839,Z1839⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z7300 u16 16) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z261 14),Z4031,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1304,Z4993,Z1304,Z1304⟩,⟨(R Z2052 u39 39),Z6386,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u106 Z2982 106),(R (R Z7472 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u14 Z471 14),Z4346,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1415,Z5432,Z1415,Z1415⟩,⟨(R u60 Z2252 60),(R Z6670 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3319,(R Z7753 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4547,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z5620,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2487 u80 80),Z6874,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3837,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1124 88),Z4850,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1945,Z6180,Z1945,Z1945⟩,⟨(R u56 Z2749 56),(R (R Z7407 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z296,(R Z4081 u100 100),Z296,Z296⟩,⟨Z1336,Z5045,Z1336,Z1336⟩,⟨(R u106 Z2171 106),(R Z6448 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7490,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4384 u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u60 Z1431 60),Z5462,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2315 109),(R Z6763 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3373,(R Z7802 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z883,Z4599,Z883,Z883⟩,⟨(R u88 Z1647 88),Z5700,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2521 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z959,Z4740,Z959,Z959⟩,⟨(R Z1787 u39 39),Z5954,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z160,Z3884,Z160,Z160⟩,⟨(R u88 Z1178 88),(R Z4943 u84 84),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1976,(R (R Z6306 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u103 Z2832 103),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z360,(R (R Z4275 u84 84) u100 100),Z360,Z360⟩,⟨Z1375,(R (R Z5353 u84 84) u100 100),Z1375,Z1375⟩,⟨Z2205,Z6564,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7622 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z569,Z4449,Z569,Z569⟩,⟨(R u93 Z1486 93),Z5527,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6805 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3434,(R Z7842 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,Z4800,Z1003,Z1003⟩,⟨Z1827,Z6004,Z1827,Z1827⟩,⟨(R u113 Z2613 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4006,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u88 Z1251 88) u120 120),(R Z4969 u100 100),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R u103 Z2029 103),(R (R Z6338 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2921 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4318,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,(R Z5388 u84 84),Z1401,Z1401⟩,⟨Z2235,Z6630,Z2235,Z2235⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R Z7729 u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z607,(R Z4513 u100 100),Z607,Z607⟩,⟨(R u29 Z1502 29),Z5579,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2466,Z6850,Z2466,Z2466⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1091,(R Z4828 u100 100),Z1091,Z1091⟩,⟨(R Z1894 u39 39),Z6072,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R Z7305 u16 16) u80 80),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z265 14),Z4043,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1315,Z5003,Z1315,Z1315⟩,⟨Z2071,(R Z6400 u64 64),Z2071,Z2071⟩,⟨(R u106 Z2992 106),(R (R Z7476 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u106 Z489 106),Z4350,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1419,Z5438,Z1419,Z1419⟩,⟨(R u60 Z2262 60),(R Z6688 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3325,Z7769,Z3325,Z3325⟩⟩,⟨⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R Z4555 u100 100),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨(R u93 Z1581 93),(R Z5653 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1133 88),(R Z4859 u100 100),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1950,Z6204,Z1950,Z1950⟩,⟨Z2769,(R (R Z7414 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z300,Z4086,Z300,Z300⟩,⟨Z1347,(R Z5316 u84 84),Z1347,Z1347⟩,⟨(R u106 Z2176 106),Z6508,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7516,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4398,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1440,(R Z5471 u100 100),Z1440,Z1440⟩,⟨(R u109 Z2319 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3388,Z7809,Z3388,Z3388⟩⟩,⟨⟨Z898,Z4614,Z898,Z898⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5715 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z7010,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3652,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,Z4746,Z980,Z980⟩,⟨(R u103 Z1808 103),(R (R Z5970 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2579 49),Z7153,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z164,Z3974,Z164,Z164⟩,⟨(R u88 Z1182 88),Z4952,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u103 Z2010 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 Z2846 56),(R (R Z7447 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4280 u84 84),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1382 u31 31),(R Z5361 u84 84),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R Z2212 u47 47),Z6580,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7696 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z580,Z4462,Z580,Z580⟩,⟨(R u93 Z1490 93),Z5536,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6817 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1011 u24 24),Z4804,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1831,Z6016,Z1831,Z1831⟩,⟨(R u113 Z2617 113),Z7278,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4012 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),Z4977,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2043,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2043,Z2043⟩,⟨(R u60 Z2950 60),(R (R Z7463 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4325,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z5418,Z1407,Z1407⟩,⟨Z2239,Z6644,Z2239,Z2239⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7736,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z614 u80 80),Z4518,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5602,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2473,Z6857,Z2473,Z2473⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,Z4836,Z1112,Z1112⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6098 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),(R Z7382 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z277,Z4062,Z277,Z277⟩,⟨Z1322,(R Z5012 u100 100),Z1322,Z1322⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6416,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7481 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4362,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u60 Z1423 60),Z5445,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2275,(R Z6710 u64 64),Z2275,Z2275⟩,⟨Z3335,Z7776,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4568 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5661,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1137 88),Z4870,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1957,Z6224,Z1957,Z1957⟩,⟨Z2780,(R (R Z7419 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u15 Z314 15),Z4104,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1353,(R Z5322 u84 84),Z1353,Z1353⟩,⟨(R u106 Z2180 106),Z6518,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z3060 60),Z7552,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z542,Z4403,Z542,Z542⟩,⟨(R Z1460 u84 84),Z5497,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2323 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3394,(R Z7822 u64 64),Z3394,Z3394⟩⟩,⟨⟨Z907,Z4675,Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5738,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7021 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z986 u84 84),(R Z4787 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1819,Z5978,Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R Z7187 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z172,Z3989,Z172,Z172⟩,⟨Z1200,(R Z4956 u100 100),Z1200,Z1200⟩,⟨(R u103 Z2019 103),(R (R Z6322 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7451 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4294 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1390,(R Z5368 u84 84),Z1390,Z1390⟩,⟨Z2221,Z6596,Z2221,Z2221⟩,⟨Z3198,Z7715,Z3198,Z3198⟩⟩,⟨⟨(R Z590 u16 16),Z4478,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5545 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6839,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z4813,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,(R Z6028 u64 64),Z1835,Z1835⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7296 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u14 Z249 14),Z4027,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1286 93),Z4985,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2047 56),Z6358,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2964,(R (R Z7468 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z459,Z4333,Z459,Z459⟩,⟨Z1411,Z5422,Z1411,Z1411⟩,⟨Z2247,Z6656,Z2247,Z2247⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7743,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4532,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5611 u100 100),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2483 u80 80),Z6864,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3829,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1118 u24 24),Z4843,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1937,Z6148,Z1937,Z1937⟩,⟨(R u56 Z2745 56),(R (R Z7400 u16 16) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z289,Z4072,Z289,Z289⟩,⟨Z1330,Z5023,Z1330,Z1330⟩,⟨(R u106 Z2164 106),Z6432,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3011 63),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4373,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1427,(R Z5454 u100 100),Z1427,Z1427⟩,⟨(R u45 Z2299 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,(R Z7786 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4583 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1637 88),(R Z5670 u100 100),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2516 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3563⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨Z1160,Z4892,Z1160,Z1160⟩,⟨Z1966,Z6244,Z1966,Z1966⟩,⟨(R Z2784 u120 120),(R (R Z7435 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4256 u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1357,(R Z5335 u84 84),Z1357,Z1357⟩,⟨(R u106 Z2185 106),(R Z6532 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z3067 60),(R Z7566 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z559 u79 79),Z4426,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5511 u100 100),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2328 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3413,(R Z7831 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z930 u84 84),Z4687,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1735,(R Z5756 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z936,Z4737,Z936,Z936⟩,⟨(R u106 Z1758 106),Z5805,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2555 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z156,Z3881,Z156,Z156⟩,⟨(R (R Z1172 u24 24) u31 31),(R Z4940 u84 84),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z1972,(R (R Z6294 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R Z7440 u16 16) u80 80),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z353,(R Z4268 u84 84),Z353,Z353⟩,⟨Z1369,(R Z5346 u84 84),Z1369,Z1369⟩,⟨Z2197,Z6548,Z2197,Z2197⟩,⟨(R (R u60 Z3075 60) u64 64),Z7613,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z565,Z4436,Z565,Z565⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R Z5522 u100 100),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u45 Z2337 45),Z6800,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3425,(R Z7839 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,(R Z4794 u84 84),Z997,Z997⟩,⟨Z1824,Z5996,Z1824,Z1824⟩,⟨(R u113 Z2604 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4000,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 (R Z1248 u84 84) 88),Z4966,(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨(R u103 Z2026 103),(R (R Z6332 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u49 Z2907 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u88 Z395 88),Z4313,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1395,(R (R Z5380 u84 84) u100 100),Z1395,Z1395⟩,⟨Z2229,Z6620,Z2229,Z2229⟩,⟨Z3208,Z7721,Z3208,Z3208⟩⟩,⟨⟨Z601,Z4495,Z601,Z601⟩,⟨(R u93 Z1499 93),Z5557,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6847 u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4821,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1843,Z6060,Z1843,Z1843⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7301 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z262 14),Z4032,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1307,Z4997,Z1307,Z1307⟩,⟨(R u103 Z2058 103),Z6388,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u106 Z2989 106),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u14 Z476 14),Z4347,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1416,(R Z5433 u100 100),Z1416,Z1416⟩,⟨(R u60 Z2259 60),(R Z6672 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3320,Z7754,Z3320,Z3320⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4548,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1533 93),Z5623,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z6875,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1125 88),Z4853,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1946,Z6184,Z1946,Z1946⟩,⟨(R u56 Z2750 56),(R (R Z7409 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4083 u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1337,Z5049,Z1337,Z1337⟩,⟨(R u106 Z2173 106),Z6496,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7495,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4385,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u60 Z1432 60),(R Z5464 u100 100),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2316 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3375,Z7803,Z3375,Z3375⟩⟩,⟨⟨Z894,Z4602,Z894,Z894⟩,⟨(R u88 Z1650 88),(R Z5708 u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2522,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2522,Z2522⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,(R Z4741 u100 100),Z960,Z960⟩,⟨(R Z1788 u39 39),Z5958,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,(R (R Z7080 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z161,Z3885,Z161,Z161⟩,⟨(R u88 Z1179 88),(R Z4946 u84 84),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 Z2004 103),(R (R Z6308 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7444 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z366,(R (R Z4276 u84 84) u100 100),Z366,Z366⟩,⟨Z1376,(R Z5354 u84 84),Z1376,Z1376⟩,⟨Z2209,(R Z6568 u64 64),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7626 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z573,Z4450,Z573,Z573⟩,⟨(R u93 Z1487 93),Z5530,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6807,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3451,(R Z7847 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3726,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,Z4801,Z1004,Z1004⟩,⟨Z1828,Z6006,Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z7267,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4007,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u88 (R Z1252 u84 84) 88) u120 120),Z4970,(R (R u88 (R Z1252 u84 84) 88) u120 120),(R (R u88 (R Z1252 u84 84) 88) u120 120)⟩,⟨Z2030,(R (R Z6340 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4320,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1403,(R Z5403 u84 84),Z1403,Z1403⟩,⟨Z2236,Z6632,Z2236,Z2236⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),Z7730,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z611,(R Z4514 u100 100),Z611,Z611⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5593,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2467,Z6851,Z2467,Z2467⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z4829,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6080,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z267 14),Z4044,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1316,Z5006,Z1316,Z1316⟩,⟨(R (R Z2082 u100 100) u120 120),Z6406,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z2994 u124 124),(R (R Z7477 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u106 Z495 106),Z4351,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u60 Z1420 60),Z5441,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2264 u42 42),Z6696,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3327,Z7770,Z3327,Z3327⟩⟩,⟨⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R Z4556 u100 100),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨(R u93 Z1590 93),Z5654,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1134 88),(R Z4862 u100 100),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1951,Z6208,Z1951,Z1951⟩,⟨Z2770,(R (R Z7415 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u15 Z302 15),Z4088,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1348,(R (R Z5317 u84 84) u100 100),Z1348,Z1348⟩,⟨(R u106 Z2177 106),Z6510,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3054 60),(R Z7521 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u15 Z531 15),Z4400,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1442,Z5475,Z1442,Z1442⟩,⟨(R u109 Z2320 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3390,Z7818,Z3390,Z3390⟩⟩,⟨⟨Z900,Z4615,Z900,Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5719,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z7011,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z983 u84 84),Z4749,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1809 103),(R (R Z5972 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2586 49),(R Z7157 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z165,Z3976,Z165,Z165⟩,⟨(R u88 Z1183 88),Z4953,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u103 Z2011 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u56 Z2852 56),(R (R Z7448 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4290 u84 84),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1383 u31 31),(R (R Z5363 u84 84) u100 100),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2217,Z6584,Z2217,Z2217⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7704 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z581,Z4470,Z581,Z581⟩,⟨(R u93 Z1491 93),Z5537,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),Z6833,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1014 u24 24),Z4807,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1832,Z6020,Z1832,Z1832⟩,⟨Z2628,(R Z7282 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z4013,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1260 29),Z4980,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u56 Z2044 56),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z2957 60),(R (R Z7464 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4326,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5419,Z1408,Z1408⟩,⟨Z2240,Z6648,Z2240,Z2240⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7740 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z615,Z4519,Z615,Z615⟩,⟨(R u29 Z1507 29),Z5603,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2475,Z6858,Z2475,Z2475⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,Z4838,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6110 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2731,(R Z7387 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z283,Z4064,Z283,Z283⟩,⟨Z1323,(R Z5015 u100 100),Z1323,Z1323⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6424,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4364,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1424,Z5448,Z1424,Z1424⟩,⟨(R u106 Z2281 106),(R Z6712 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3337,Z7777,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4569 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z5663 u100 100),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,Z4871,Z1140,Z1140⟩,⟨Z1961,(R Z6232 u64 64),Z1961,Z1961⟩,⟨(R Z2781 u120 120),(R (R Z7421 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u15 Z317 15),Z4116,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1354,(R Z5325 u84 84),Z1354,Z1354⟩,⟨(R u106 Z2182 106),Z6520,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3061 60),(R Z7556 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z546,Z4404,Z546,Z546⟩,⟨(R (R Z1461 u84 84) u124 124),Z5501,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,Z7823,Z3395,Z3395⟩⟩,⟨⟨Z908,Z4676,Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5741,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7026 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z988,(R Z4788 u84 84),Z988,Z988⟩,⟨Z1820,Z5980,Z1820,Z1820⟩,⟨(R u49 Z2590 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z178,Z3990,Z178,Z178⟩,⟨(R u88 Z1229 88),Z4957,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2021 103),(R (R Z6324 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z386,(R Z4295 u84 84),Z386,Z386⟩,⟨Z1391,(R Z5371 u84 84),Z1391,Z1391⟩,⟨Z2222,Z6604,Z2222,Z2222⟩,⟨Z3199,Z7716,Z3199,Z3199⟩⟩,⟨⟨(R Z591 u16 16),Z4490,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5546 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z6840,Z2435,Z2435⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1051 29),Z4814,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1836,Z6030,Z1836,Z1836⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7297 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u14 Z255 14),Z4028,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1287 93),Z4986,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,Z6360,Z2048,Z2048⟩,⟨(R Z2971 u42 42),(R (R Z7469 u16 16) u80 80),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u14 Z460 14),Z4334,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1412,Z5425,Z1412,Z1412⟩,⟨(R u60 Z2248 60),Z6660,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7747 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4534,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5612 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2484 u80 80),(R Z6868 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1119 u24 24),Z4844,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1938,Z6152,Z1938,Z1938⟩,⟨(R u56 Z2746 56),(R (R Z7403 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z292,Z4074,Z292,Z292⟩,⟨Z1332,Z5024,Z1332,Z1332⟩,⟨(R u106 Z2165 106),Z6434,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u63 Z3012 63),(R (R Z7486 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4374,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u60 Z1428 60),Z5455,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6743,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3357,(R Z7790 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4584 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,Z5674,Z1639,Z1639⟩,⟨(R u113 Z2517 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3566⟩⟩,⟨⟨⟨Z146,Z3877,Z146,Z146⟩,⟨Z1164,Z4896,Z1164,Z1164⟩,⟨Z1967,Z6256,Z1967,Z1967⟩,⟨Z2785,(R (R Z7436 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u103 Z336 103),(R Z4258 u84 84),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1358,(R Z5338 u84 84),Z1358,Z1358⟩,⟨(R u106 Z2186 106),Z6536,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 Z3068 60),Z7582,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z560 u79 79),Z4428,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5512,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2329,(R (R Z6791 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3415,(R Z7832 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R Z931 u84 84),Z4703,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1736 u42 42),(R Z5759 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2551 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30938 ok30938)
