import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s33391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668450738216) (lf 1107994367903793222) (lf 57349)) (node (lf 12819226791) (lf 1116992771199516712) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078755400) (lf 138553498501216) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 113038991888536552793096246) (lf 747672310303211528) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13490004101) (lf 1080962877555081268) (lf 13490004101) (lf 13490004101)) (node (lf 135802102669463) (lf 9150503889449974857772) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 101165472776204) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 6051198666989325418510) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 98966046916740) (lf 15033720928) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228309023) (lf 9298239972726016966702) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 1044920335768289302) (lf 15369543845) (lf 15369543845)) (node (lf 3440927) (lf 1153051256911921172) (lf 3440927) (lf 3440927))) (node (node (lf 125906229436549) (lf 98966650126366) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 7896107289032050409536) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127393965) (lf 1130512371275055172) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539297) (lf 1062939679261327396) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7158066364012550996100) (lf 138549404860456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1369155863667130408) (lf 14362001448) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 118211661586583) (lf 9372062999808240975958) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 1044909887320621064) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 112711552835717) (lf 1116992774085738550) (lf 112711552835717) (lf 112711552835717)) (node (lf 1116998273120780468) (lf 9150666019036560490540) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843297) (lf 698140415144149006) (lf 1843297) (lf 1843297)) (node (lf 141304224751857) (lf 101164599869454) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 118209782210711) (lf 1080981569252753494) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926223028284) (lf 112162266251316) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781959) (lf 137999715794980) (lf 16577781959) (lf 16577781959)) (node (lf 3244337) (lf 891813891356016662) (lf 3244337) (lf 3244337))) (node (node (lf 1035927981531652258) (lf 7527172388865490616350) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874249) (lf 9298122889031309770816) (lf 57729796874249) (lf 57729796874249)) (node (lf 2089195) (lf 1130531063107223622) (lf 2089195) (lf 2089195)) (node (lf 3277175) (lf 8560172046994641551398) (lf 3277175) (lf 3277175)))) (node (node (node (lf 10000375941) (lf 1080958479508570156) (lf 10000375941) (lf 10000375941)) (node (lf 101716973740197) (lf 1144052852273938472) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549304248956272712) (lf 698139315229851656) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 141303956299961) (lf 675616915288408076) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11745353871) (lf 1144021520621748288) (lf 11745353871) (lf 11745353871)) (node (lf 1564827) (lf 7527136368864564609070) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 1107970730014720014) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 7231862348601457147924) (lf 3195139) (lf 3195139))) (node (node (lf 156134677839884) (lf 1144052854756982908) (lf 156134677839884) (lf 156134677839884)) (node (lf 1613893) (lf 9298239976024551850036) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 891803996086911014) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440961) (lf 140747555340310) (lf 3440961) (lf 3440961))) (node (node (lf 3154485291) (lf 9298122870339612098590) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 131954818023496) (lf 1663115) (lf 1663115)) (node (lf 141303419347177) (lf 17181925456) (lf 141303419347177) (lf 141303419347177)) (node (lf 3506559) (lf 1107993272821661764) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4764917767) (lf 1008901984982138926) (lf 4764917767) (lf 4764917767)) (node (lf 9002857884217955877012) (lf 8264961094718503436332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 1130533257969762312) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 1062950676525318156) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 13691543628) (lf 1543675923) (lf 1543675923)) (node (lf 8389107765) (lf 117659421818926) (lf 8389107765) (lf 8389107765)) (node (lf 7047258149) (lf 1130531059751780372) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 140749837598740) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 8855211861385427648542) (lf 303139) (lf 303139)) (node (lf 12027736550504451858498) (lf 138550679928886) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 110016382146554406048989228) (lf 108864000450630) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457357) (lf 101166076264484) (lf 3457357) (lf 3457357))) (node (node (lf 130304812884133) (lf 963864884028997672) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 139651667968076) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905641320629) (lf 7231763262812585050120) (lf 136905641320629) (lf 136905641320629)) (node (lf 10603749406) (lf 891820483728162884) (lf 10603749406) (lf 10603749406))))) (node (node (node (node (lf 90119) (lf 105564055535656) (lf 1108013059601662032) (lf 90119)) (node (lf 4362461229) (lf 1008911876090232872) (lf 4362461229) (lf 4362461229)) (node (lf 12396716473473078755400) (lf 139654083887216) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140204444672231) (lf 891813890416492552) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11476787339) (lf 1144013269854871604) (lf 11476787339) (lf 11476787339)) (node (lf 135801968320663) (lf 131952938975276) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604055) (lf 891797947766325260) (lf 8523604055) (lf 8523604055)) (node (lf 17114783935) (lf 675618014800035854) (lf 17114783935) (lf 17114783935))) (node (node (lf 3691175955) (lf 16107044931) (lf 3691175955) (lf 3691175955)) (node (lf 8523341855) (lf 9372080992216517935150) (lf 8523341855) (lf 8523341855)) (node (lf 7047274567) (lf 140747891458070) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 7231862349700968775702) (lf 3195173) (lf 3195173))) (node (node (lf 1026919682161262724) (lf 9297969747952281223198) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453641) (lf 8265060184905422045248) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368015970476) (lf 1130531062973005892) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3309929) (lf 8707908128071660404772) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483101701) (lf 878297596391964716) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 16912449576) (lf 12148170899) (lf 12148170899)) (node (lf 999917328870719638) (lf 9372026976508780085344) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 1153049057083326472) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 25840603750407) (lf 918839888039215168) (lf 25840603750407) (lf 25840603750407)) (node (lf 516157) (lf 9372062976718496792620) (lf 516157) (lf 516157)) (node (lf 17248821469) (lf 101165472792590) (lf 17248821469) (lf 17248821469)) (node (lf 141304224686273) (lf 8560172033800502018062) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 963870386419851410) (lf 1144031964036055126) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 141300197728441) (lf 131953475846196) (lf 141300197728441) (lf 141300197728441)) (node (lf 66528037642281) (lf 1062939682415673380) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 1107986673470193686) (lf 3359031) (lf 3359031))) (node (node (lf 2751782949) (lf 9371846796239801221150) (lf 2751782949) (lf 2751782949)) (node (lf 128106595147913) (lf 9298167925027583557696) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114652847) (lf 1130537660177088582) (lf 17114652847) (lf 17114652847)) (node (lf 3187075) (lf 1044926379995037734) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 810743601377476654) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447589) (lf 95669054717996) (lf 103916265447589) (lf 103916265447589)) (node (lf 1007711) (lf 1130494775062216712) (lf 1007711) (lf 1007711)) (node (lf 136905641238713) (lf 7231862344203410636812) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10671480971) (lf 13422362691) (lf 10671480971) (lf 10671480971)) (node (lf 2056371) (lf 9371810776238875213870) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 1130493676355878932) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 1153011674492731412) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 864777994169024542) (lf 1302559) (lf 1302559)) (node (lf 11953940559313576148996) (lf 8265006136212335362102) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1080992019110461640) (lf 1044926383417786406) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178821) (lf 1153055655092715542) (lf 3178821) (lf 3178821))) (node (node (lf 11745452171) (lf 9298167906335885885470) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 8855401035659521736776) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662547) (lf 1130538761970434152) (lf 16443662547) (lf 16443662547)) (node (lf 774706001822973982) (lf 127555697705040) (lf 774706001822973982) (lf 774706001822973982)))) (node (node (node (lf 11208302727) (lf 1135002771931029550) (lf 11208302727) (lf 11208302727)) (node (lf 11437260579116744491030) (lf 8265006130714777223212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9224371956932425629850) (lf 1130538755527983112) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675216444) (lf 8707745985290935238668) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013723795) (lf 963882476215304259) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 138550143057966) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 140754333892628) (lf 7852564549) (lf 7852564549)) (node (lf 3244303) (lf 8707745989688981749780) (lf 3244303) (lf 3244303))) (node (node (lf 1351843) (lf 6715398556030482104350) (lf 1351843) (lf 1351843)) (node (lf 14430052551) (lf 9150548930943806783542) (lf 14430052551) (lf 14430052551)) (node (lf 139104127639757) (lf 127555698122856) (lf 139104127639757) (lf 139104127639757)) (node (lf 3211601) (lf 7305793448880598712356) (lf 3211601) (lf 3211601))) (node (node (lf 1062944631225090188) (lf 900815587817930792) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464460) (lf 9298167931624653324364) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136905641205941) (lf 666607517010395144) (lf 136905641205941) (lf 136905641205941)) (node (lf 1008895937332641822) (lf 1062957271447371844) (lf 1008895937332641822) (lf 1008895937332641822))))) (node (node (node (node (lf 1335429) (lf 112163272884264) (lf 9076861061328427384936) (lf 1335429)) (node (lf 7583834159) (lf 1008916274136809512) (lf 7583834159) (lf 7583834159)) (node (lf 1089988771729391762) (lf 8855446079352376918102) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775440055) (lf 140749837500424) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5167489029) (lf 12214362166) (lf 5167489029) (lf 5167489029)) (node (lf 9076626847213796245654) (lf 8855401020266358947884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843423) (lf 1044920335097200652) (lf 1843423) (lf 1843423)) (node (lf 141304359002337) (lf 7231862345302922264590) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 30238650327059) (lf 16644595832) (lf 30238650327059) (lf 30238650327059)) (node (lf 17114341567) (lf 105565196386356) (lf 17114341567) (lf 17114341567)) (node (lf 6912794663) (lf 1130494776941264932) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 9076536757075279380502) (lf 3162407) (lf 3162407))) (node (node (lf 30239321546759) (lf 7896026205547059920926) (lf 30239321546759) (lf 30239321546759)) (node (lf 5436416069) (lf 123158187999296) (lf 5436416069) (lf 5436416069)) (node (lf 1974507) (lf 1130537660042870852) (lf 1974507) (lf 1974507)) (node (lf 3285391) (lf 1153051257985663012) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 864785697394393132) (lf 4630618117) (lf 4630618117)) (node (lf 16308920467) (lf 1117010363385823272) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 9298276037806919712880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 639588118269378572) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1215997190170861578) (lf 963875879145463872) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 11585104751533025017898) (lf 7527091332868290822190) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 827459) (lf 1130512367651176462) (lf 827459) (lf 827459)) (node (lf 141303419248833) (lf 1098956382189256718) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 188437) (lf 1117024659922944112) (lf 188437) (lf 188437)) (node (lf 565315) (lf 8265105214304626065460) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 1107975678689460260) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 8560172038198548529174) (lf 3359035) (lf 3359035))) (node (node (lf 7046766631) (lf 123155906297886) (lf 7046766631) (lf 7046766631)) (node (lf 1044945627757707400) (lf 9372026958916594040896) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974385) (lf 127553751547984) (lf 1974385) (lf 1974385)) (node (lf 3416479) (lf 140748629082150) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006706695) (lf 878307492130979886) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025317) (lf 9297942734051098345516) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 1130511267736879112) (lf 1810635) (lf 1810635)) (node (lf 1153058410315284664) (lf 9002749775282748817420) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745222791) (lf 1117002669690388552) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150015983770) (lf 9298059828740921819182) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 138001058529300) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 1153012774004375572) (lf 3547567) (lf 3547567))) (node (node (lf 1288081174635470862) (lf 1008893184392364062) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 125907571875973) (lf 7896107283534492270646) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941739) (lf 1098969578946330662) (lf 1941739) (lf 1941739)) (node (lf 3293509) (lf 747687703466000420) (lf 3293509) (lf 3293509))) (node (node (lf 3020251173) (lf 9372026940224896368670) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939109294114947140) (lf 9372026963314640552008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16309182643) (lf 1130538762238869612) (lf 16309182643) (lf 16309182643)) (node (lf 810737553727979550) (lf 17181376592) (lf 810737553727979550) (lf 810737553727979550)))) (node (node (node (lf 13355835527) (lf 864790095440904244) (lf 13355835527) (lf 13355835527)) (node (lf 11437512784544503480342) (lf 109962706092076) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 794717) (lf 1130481581190922252) (lf 794717) (lf 794717)) (node (lf 141304224653501) (lf 1062926485121794060) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 172051) (lf 1117004870861127756) (lf 172051) (lf 172051)) (node (lf 16980091061) (lf 9150548926545760272430) (lf 16980091061) (lf 16980091061)) (node (lf 16443580645) (lf 1130494776001740822) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 1153030366190682132) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 7895990176750040891422) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 9150593966940080570422) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057823949) (lf 134152767889524) (lf 132507057823949) (lf 132507057823949)) (node (lf 3391835) (lf 9076680879959936892964) (lf 3391835) (lf 3391835))) (node (node (lf 1433647) (lf 900818886352863272) (lf 1433647) (lf 1433647)) (node (lf 1663119) (lf 9372081008709192351820) (lf 1663119) (lf 1663119)) (node (lf 1135043461982863540) (lf 675614716265152520) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 1116999920575774750) (lf 9076843027138708570180) (lf 1116999920575774750) (lf 1116999920575774750))))) (node (node (node (node (lf 1335431) (lf 123156241842216) (lf 1335431) (lf 1335431)) (node (lf 7583834153) (lf 1144024264971190312) (lf 7583834153) (lf 7583834153)) (node (lf 7986667543) (lf 9150666042126304673878) (lf 7986667543) (lf 7986667543)) (node (lf 135805995245751) (lf 1153029265873731592) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 13758472331) (lf 1008906383028650038) (lf 13758472331) (lf 13758472331)) (node (lf 136901614297269) (lf 8855446056262632734764) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967038111) (lf 1098963530625744908) (lf 14967038111) (lf 14967038111)) (node (lf 141304358969537) (lf 8707601871202370748430) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 118208171532435) (lf 17046986878) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226783) (lf 9371810779537410097204) (lf 12819226783) (lf 12819226783)) (node (lf 15638257831) (lf 1130511269615927332) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 747680006884605974) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120685952352403462) (lf 105563719991326) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899512329) (lf 139650862661696) (lf 4899512329) (lf 4899512329)) (node (lf 16175128751) (lf 140754334285892) (lf 16175128751) (lf 16175128751)) (node (lf 3309941) (lf 1062950678270148646) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9463472261) (lf 963864889196724268) (lf 9463472261) (lf 9463472261)) (node (lf 11363464594523139899412) (lf 1135030259721961512) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 991319) (lf 129752774959212) (lf 991319) (lf 991319)) (node (lf 141303956300021) (lf 666609716033650700) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1171595) (lf 1116998268757762112) (lf 1171595) (lf 1171595)) (node (lf 1548443) (lf 8855256906177794457646) (lf 1548443) (lf 1548443)) (node (lf 843811) (lf 1130531059349127182) (lf 843811) (lf 843811)) (node (lf 9482770506746634698944) (lf 828744804740546580) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1302683) (lf 1144046259834699888) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 8855446060660679245876) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 101166211096614) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522875) (lf 8560181045397803286550) (lf 3522875) (lf 3522875))) (node (node (lf 57727112224777) (lf 139648580960286) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 9150503904843137646664) (lf 1663051) (lf 1663051)) (node (lf 7584161873) (lf 134150821412944) (lf 7584161873) (lf 7584161873)) (node (lf 3359103) (lf 107764488208452) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1543626759) (lf 918829986596020270) (lf 1543626759) (lf 1543626759)) (node (lf 6936804533563976614036) (lf 8264952087519248678956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 137997836746760) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 1153012773467504652) (lf 2056315) (lf 2056315))) (node (node (lf 1171593) (lf 1135017070347386952) (lf 1171593) (lf 1171593)) (node (lf 532541) (lf 8855355985369596788782) (lf 532541) (lf 532541)) (node (lf 1876069) (lf 1130512368053829652) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 1044936278552674324) (lf 3227913) (lf 3227913))) (node (node (lf 1581215) (lf 7084324430306089467934) (lf 1581215) (lf 1581215)) (node (lf 8412634141899923931268) (lf 117659958689846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930637) (lf 140748629696550) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227975) (lf 9076545771971115532324) (lf 3227975) (lf 3227975))) (node (node (lf 59926403915789) (lf 783720896249823272) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 123158993305676) (lf 130305886871749) (lf 130305886871749)) (node (lf 13724936103172250681396) (lf 140754334679156) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 900806791725080606) (lf 1099008063799459948) (lf 900806791725080606) (lf 900806791725080606)))) (node (node (node (lf 7305658333200028598407) (lf 963869287243235380) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015777091751) (lf 9371846803936382615596) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 738675560435449868) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513899808129212) (lf 1153049057351761932) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 98966046916740) (lf 1144026468625399884) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362592303) (lf 9150593962542034059310) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 1130511268676403222) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 1107966880113098772) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414894044026257412) (lf 9297942726354516951070) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 9372026953419035902006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057627309) (lf 17181376667) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375457) (lf 9002902910864219226148) (lf 3375457) (lf 3375457))) (node (node (lf 4228243471) (lf 1135006070465789992) (lf 4228243471) (lf 4228243471)) (node (lf 53331750395977) (lf 138552827412566) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 8560027915313891016712) (lf 2023543) (lf 2023543)) (node (lf 1144001175226966046) (lf 1153055658179723332) (lf 1144001175226966046) (lf 1144001175226966046)))))) (node (node (node (node (node (lf 90117) (lf 107214061027368) (lf 140750776565830) (lf 90117)) (node (lf 11745419407) (lf 900825483422728232) (lf 11745419407) (lf 11745419407)) (node (lf 1513262256791060552) (lf 139653010145376) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140204444672243) (lf 8560036922513145774088) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 109960357789828) (lf 1116991674574110772) (lf 109960357789828) (lf 109960357789828)) (node (lf 100617327796375) (lf 9371864818334892130348) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338135) (lf 138001058463756) (lf 6510338135) (lf 6510338135)) (node (lf 1720444884831944766) (lf 828743704826249230) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 12080816260) (lf 15033172035) (lf 12080816260) (lf 12080816260)) (node (lf 8523341879) (lf 9372026949020989390894) (lf 8523341879) (lf 8523341879)) (node (lf 9003074085041038983332) (lf 1130531059885998102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490079) (lf 1153055654958497812) (lf 3490079) (lf 3490079))) (node (node (lf 810742502000967812) (lf 7896017198347805163550) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167116) (lf 107762542051396) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3178857) (lf 1098968476817162276) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1089541) (lf 139648916504616) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 15033172008) (lf 1466419) (lf 1466419)) (node (lf 135804116164759) (lf 9372081014206750490710) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372063017957968363734) (lf 1098953083654373384) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 918828891447050372) (lf 1135007172595253302) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136351858475188) (lf 9298239971626505338924) (lf 136351858475188) (lf 136351858475188)) (node (lf 6510338129) (lf 738675560569667598) (lf 6510338129) (lf 6510338129)) (node (lf 141304224751841) (lf 140749837549582) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 118209782145159) (lf 1117010366271782998) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575609) (lf 8265060178308352278580) (lf 12953575609) (lf 12953575609)) (node (lf 16577781927) (lf 1044925283906158628) (lf 16577781927) (lf 16577781927)) (node (lf 3375413) (lf 101165136740374) (lf 3375413) (lf 3375413))) (node (node (lf 1035923583015338118) (lf 109961766567966) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028745) (lf 9371909865326282195008) (lf 7047028745) (lf 7047028745)) (node (lf 17114685615) (lf 1062958374113345606) (lf 17114685615) (lf 17114685615)) (node (lf 3309943) (lf 8707745999584586399782) (lf 3309943) (lf 3309943)))) (node (node (node (lf 11074117765) (lf 1116987276527599660) (lf 11074117765) (lf 11074117765)) (node (lf 101716973740181) (lf 6715398563727063498796) (lf 101716973740181) (lf 101716973740181)) (node (lf 778333) (lf 738675560167014408) (lf 778333) (lf 778333)) (node (lf 136905775456441) (lf 1153003977374351372) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302671) (lf 918844286085726280) (lf 1302671) (lf 1302671)) (node (lf 2056383) (lf 105564793733166) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 140754333843470) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 7305649324896429572116) (lf 3219847) (lf 3219847))) (node (node (lf 156136825323532) (lf 1144052856904466556) (lf 156136825323532) (lf 156136825323532)) (node (lf 11953940561512800755778) (lf 9372080995515052818484) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136905372803273) (lf 1130512369261789222) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506497) (lf 1153049058022850582) (lf 3506497) (lf 3506497))) (node (node (lf 11745468587) (lf 9371909846634584522782) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 136352864600136) (lf 15772246155) (lf 15772246155)) (node (lf 140753663525096) (lf 1062977065811017832) (lf 140753663525096) (lf 140753663525096)) (node (lf 3539327) (lf 140750643200068) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4765048839) (lf 1080959579020197934) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424645268) (lf 7527136367765052981292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728667) (lf 1098963530357309448) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 140749837533196) (lf 2056435) (lf 2056435))) (node (node (lf 10134659219) (lf 13690830915) (lf 10134659219) (lf 10134659219)) (node (lf 499757) (lf 123156980039726) (lf 499757) (lf 499757)) (node (lf 7852630117) (lf 1062934734143586324) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 7305793440084505690132) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 9150359766565317345310) (lf 319523) (lf 319523)) (node (lf 12027664485213765386246) (lf 139650191573046) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104396091627) (lf 138001998348358) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490125) (lf 1044936279626416164) (lf 3490125) (lf 3490125))) (node (node (lf 130303739076749) (lf 1008900880973791272) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 8855401037858544992332) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104664576181) (lf 6124985639985762959368) (lf 139104664576181) (lf 139104664576181)) (node (lf 13087522846) (lf 8560181070686570725444) (lf 13087522846) (lf 13087522846))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955994943523) (lf 140753058463824) (lf 77978150488493595035746308)) (node (lf 7583686701) (lf 918844280247222312) (lf 7583686701) (lf 7583686701)) (node (lf 16309215443) (lf 138555109113976) (lf 16309215443) (lf 16309215443)) (node (lf 140204444672215) (lf 101164197216264) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7453250302387237781643) (lf 864791194952532022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010591510958326464662) (lf 136350985551916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054815) (lf 1130512367516958732) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099733975230) (lf 1153003977508569102) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3691241495) (lf 16107724912) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 7896026217641687826484) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 140747555692566) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 7305649325995941199894) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113556504708) (lf 9371756724247253647390) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 9298077853035035983936) (lf 7047028807) (lf 7047028807)) (node (lf 9298226494919463764140) (lf 1062957274601717828) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342697) (lf 9076843009546522525732) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630585349) (lf 810742501865848876) (lf 4630585349) (lf 4630585349)) (node (lf 16308936883) (lf 17046683688) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553951382) (lf 9298276029010826690656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957162926262) (lf 9076861008551869251592) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 9961448981879698046982) (lf 12886237248) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 499763) (lf 9372080991117006307372) (lf 499763) (lf 499763)) (node (lf 140752589668572) (lf 882790748645785614) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224555201) (lf 1153029266276384782) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 963870385950048390) (lf 1144031966183538774) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17248559293) (lf 136351522422836) (lf 17248559293) (lf 17248559293)) (node (lf 62129453998121) (lf 1130533259848810532) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408183) (lf 140749837615126) (lf 3408183) (lf 3408183))) (node (node (lf 22542605918217) (lf 112160789856286) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 9371954901322555981888) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892527) (lf 1107994370387132486) (lf 1892527) (lf 1892527)) (node (lf 3219847) (lf 1062940778772955174) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 819750800632234030) (lf 13221798021) (lf 13221798021)) (node (lf 103916265447573) (lf 8264925065921484406828) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696389844770111562) (lf 101165472743432) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141303956185273) (lf 7305649320498383061004) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11745222795) (lf 13423370312) (lf 11745222795) (lf 11745222795)) (node (lf 1400987) (lf 7527172397661583638574) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 747682760227078164) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 828753600833699860) (lf 3326211) (lf 3326211))) (node (node (lf 1288063580368977934) (lf 900806791724859422) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 11953940561512599404548) (lf 8855301946572114755638) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117020816129425608) (lf 1130531060959739942) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195205) (lf 828753601907441700) (lf 3195205) (lf 3195205))) (node (node (lf 15772016811) (lf 9371954882630858309662) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 9298122893429356281928) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662515) (lf 140754334580840) (lf 16443662515) (lf 16443662515)) (node (lf 783715955963707422) (lf 129754720993360) (lf 783715955963707422) (lf 783715955963707422)))) (node (node (node (lf 13355786375) (lf 1144009973803499566) (lf 13355786375) (lf 13355786375)) (node (lf 11437512784544503578662) (lf 8855301941074556616748) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810525) (lf 140747891343368) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 1153029266142167052) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14161207443) (lf 1080976071694614604) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 139649654702126) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 738675561106538518) (lf 7852564517) (lf 7852564517)) (node (lf 3260687) (lf 1153029266679037972) (lf 3260687) (lf 3260687))) (node (node (lf 1368227) (lf 7084333437505344225310) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 9298122883533751631926) (lf 15503794375) (lf 15503794375)) (node (lf 139104127639725) (lf 138004280049768) (lf 139104127639725) (lf 139104127639725)) (node (lf 3244369) (lf 882795692287361060) (lf 3244369) (lf 3244369))) (node (node (lf 1062952877763674252) (lf 11677319208) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 9371954907919625748556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664461493) (lf 1153002877594271752) (lf 139104664461493) (lf 139104664461493)) (node (lf 1080953531370700830) (lf 1098986069003206724) (lf 1080953531370700830) (lf 1080953531370700830))))) (node (node (node (node (lf 1597573) (lf 1335336) (lf 1153051262549065832) (lf 1597573)) (node (lf 4362444841) (lf 1080973869248479272) (lf 4362444841) (lf 4362444841)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 7305793433487435923464) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5167751181) (lf 963870386754863158) (lf 5167751181) (lf 5167751181)) (node (lf 9076653869361651826838) (lf 9150548925446248644652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603743) (lf 1130531059214909452) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002305) (lf 7305649321597894688782) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 47832446984211) (lf 16912769148) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819292335) (lf 7896071253637961613364) (lf 12819292335) (lf 12819292335)) (node (lf 1908967) (lf 101166076878884) (lf 1908967) (lf 1908967)) (node (lf 3211559) (lf 1153011674626949142) (lf 3211559) (lf 3211559))) (node (node (lf 88858040197222780681601030) (lf 8264961087021922041886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 131954281152576) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175161519) (lf 1107993270875504708) (lf 16175161519) (lf 16175161519)) (node (lf 3482023) (lf 882806693175001126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 918828892922937388) (lf 2483200005) (lf 2483200005)) (node (lf 8929043885775664726162) (lf 1144031961552699432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120967255) (lf 9372063014101892137072) (lf 8120967255) (lf 8120967255)) (node (lf 8121147509) (lf 1152999579327774732) (lf 8121147509) (lf 8121147509))) (node (node (lf 1215997190170861574) (lf 1080969471201902627) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1564861) (lf 100067235512366) (lf 1564861) (lf 1564861)) (node (lf 876647) (lf 85221681266702) (lf 876647) (lf 876647)) (node (lf 9482770506747171700960) (lf 140747018469390) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 188425) (lf 1117024662070427760) (lf 188425) (lf 188425)) (node (lf 581699) (lf 9150548929844295155764) (lf 581699) (lf 581699)) (node (lf 108807751456828358694338600) (lf 1130538757407031332) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 8707745990788493377558) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241161) (lf 131951999451166) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044945627757707400) (lf 9372062987713613070400) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722695761) (lf 138004279394384) (lf 62129722695761) (lf 62129722695761)) (node (lf 3441021) (lf 1153049059096592422) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1543577607) (lf 900815593925050414) (lf 1543577607) (lf 1543577607)) (node (lf 134702591025301) (lf 9371729710346070769708) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056413) (lf 891797947497889800) (lf 2056413) (lf 2056413)) (node (lf 1121531563521933496) (lf 9076536751577721241612) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11745353871) (lf 1117002671837872200) (lf 11745353871) (lf 11745353871)) (node (lf 1548349) (lf 9371846805035894243374) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 882790749048438804) (lf 1990851) (lf 1990851)) (node (lf 3383707) (lf 882806691967041556) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613777367054) (lf 1116979577059868702) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125907840311429) (lf 9298059833138968330294) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925323) (lf 1130537658029604902) (lf 1925323) (lf 1925323)) (node (lf 3342661) (lf 8560036937906308562980) (lf 3342661) (lf 3342661))) (node (node (lf 3020201997) (lf 9298275992726942973982) (lf 3020201997) (lf 3020201997)) (node (lf 100344237589254090412032012) (lf 9298276015816687157320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224480056519836713138) (lf 140753327317100) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 810734798842003486) (lf 1062977067757174888) (lf 810734798842003486) (lf 810734798842003486)))) (node (node (node (lf 11208417415) (lf 918833290969448500) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957927) (lf 7896107278036934131756) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369933) (lf 698139315498287116) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 1098955282677628940) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3556941843) (lf 1135019267223158860) (lf 3556941843) (lf 3556941843)) (node (lf 16980091053) (lf 9298122879135705120814) (lf 16980091053) (lf 16980091053)) (node (lf 15638241477) (lf 101165472858134) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 1044916484390387732) (lf 3391773) (lf 3391773))) (node (node (lf 29140078370853) (lf 8264925058224903012382) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503909063) (lf 9298167919530025418806) (lf 15503909063) (lf 15503909063)) (node (lf 132507057823917) (lf 138005085356148) (lf 132507057823917) (lf 132507057823917)) (node (lf 3490139) (lf 891802891542118436) (lf 3490139) (lf 3490139))) (node (node (lf 3154468903) (lf 918833285130780712) (lf 3154468903) (lf 3154468903)) (node (lf 1827015) (lf 123159664394326) (lf 1827015) (lf 1827015)) (node (lf 1117027414004498612) (lf 1153003977105915912) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 1134996726899245086) (lf 1153049061109858372) (lf 1134996726899245086) (lf 1134996726899245086))))) (node (node (node (node (lf 1597575) (lf 123151745310760) (lf 1597575) (lf 1597575)) (node (lf 1369129474180087848) (lf 13690830888) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 65426781003847) (lf 9298239994716249522262) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310323415) (lf 891787498379329544) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11610988677) (lf 1008906378532118582) (lf 11610988677) (lf 11610988677)) (node (lf 136902151184567) (lf 9150593961442522431532) (lf 136902151184567) (lf 136902151184567)) (node (lf 2089183) (lf 1107970729880502284) (lf 2089183) (lf 2089183)) (node (lf 141304358904033) (lf 1153011674090078222) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 118209782145171) (lf 17046683715) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325167) (lf 7527172400960118521908) (lf 17114325167) (lf 17114325167)) (node (lf 2023655) (lf 891802896575283236) (lf 2023655) (lf 2023655)) (node (lf 3375401) (lf 9076545764274534137878) (lf 3375401) (lf 3375401))) (node (node (lf 100617059360903) (lf 7896071241543333707806) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 8265105220901695832128) (lf 57729259970569) (lf 57729259970569)) (node (lf 2089201) (lf 108862053679174) (lf 2089201) (lf 2089201)) (node (lf 3342709) (lf 140749837746214) (lf 3342709) (lf 3342709)))) (node (node (node (lf 10000343173) (lf 963877534184423468) (lf 10000343173) (lf 10000343173)) (node (lf 11363716799950764785700) (lf 1144037459110920232) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 794697) (lf 698134917183275016) (lf 794697) (lf 794697)) (node (lf 136905775554793) (lf 1153002877862707212) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10671480967) (lf 1135012670153392192) (lf 10671480967) (lf 10671480967)) (node (lf 2056381) (lf 9150404811357684154414) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 1062934733740933134) (lf 1892581) (lf 1892581)) (node (lf 9482770504547611443392) (lf 675621313334919188) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1269907) (lf 1135043456478969976) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 9150593965840568942644) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 138001058676774) (lf 136904835915977) (lf 136904835915977)) (node (lf 3350935) (lf 1153030366324899862) (lf 3350935) (lf 3350935))) (node (node (lf 7046766601) (lf 8265105202209998159902) (lf 7046766601) (lf 7046766601)) (node (lf 1679563) (lf 9298077857433082495048) (lf 1679563) (lf 1679563)) (node (lf 16175177961) (lf 138005084799056) (lf 16175177961) (lf 16175177961)) (node (lf 3383707) (lf 1044942878038360132) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617368583) (lf 918841538044854318) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 1044920334828765192) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 882806691430170636) (lf 1024123) (lf 1024123))) (node (node (lf 1155209) (lf 1144024267454660680) (lf 1155209) (lf 1155209)) (node (lf 8389140541) (lf 9150503890549486485550) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 85222083919892) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 1062950677062189076) (lf 3293449) (lf 3293449))) (node (node (lf 1843359) (lf 94568603549726) (lf 1843359) (lf 1843359)) (node (lf 1026930679425286276) (lf 123157516910646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930605) (lf 140754334040102) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260743) (lf 1153012775078117412) (lf 3260743) (lf 3260743))) (node (node (lf 95119232770189) (lf 900814488306286632) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 131955086458956) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724918087124272316468) (lf 140753998405750) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 918821190502998046) (lf 1108015263054217324) (lf 918821190502998046) (lf 918821190502998046)))) (node (node (node (lf 1122313) (lf 963877534721294388) (lf 1122313) (lf 1122313)) (node (lf 105015777091735) (lf 112161729380396) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980386013) (lf 1130493675819008012) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 9076861010750892507148) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10000416900) (lf 14362632278) (lf 10000416900) (lf 10000416900)) (node (lf 4362592287) (lf 9298167915131978907694) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 891797948437413910) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 140747421122580) (lf 3522845) (lf 3522845))) (node (node (lf 99517413499013) (lf 9371729702649489375262) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 9372062982216054931510) (lf 1646665) (lf 1646665)) (node (lf 139104127590605) (lf 17181376635) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408225) (lf 9076689887159191650340) (lf 3408225) (lf 3408225))) (node (node (lf 25841409253391) (lf 900819985864507432) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418185) (lf 139652339056726) (lf 62127843418185) (lf 62127843418185)) (node (lf 69827109511255) (lf 1153011673687425032) (lf 69827109511255) (lf 69827109511255)) (node (lf 1144021518340046878) (lf 1044943972181082182) (lf 1144021518340046878) (lf 1144021518340046878)))))) (node (node (node (node (node (lf 286725) (lf 98966985670696) (lf 9076861042636729712710) (lf 286725)) (node (lf 855780147877691534) (lf 12885426216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271052884082760) (lf 136355548954736) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 136905775538391) (lf 1153012773199069192) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1006739467) (lf 1135006073083625524) (lf 1006739467) (lf 1006739467)) (node (lf 135801968418983) (lf 117659287601196) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523620447) (lf 882790748511567884) (lf 8523620447) (lf 8523620447)) (node (lf 17249067255) (lf 666610815545278478) (lf 17249067255) (lf 17249067255))) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 9298276001523035996206) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 1062934734277804054) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 6125057705276382412822) (lf 3522847) (lf 3522847))) (node (node (lf 1026919682631049378) (lf 8264952079822667284510) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436416071) (lf 8855337980866691924032) (lf 5436416071) (lf 5436416071)) (node (lf 9298240007368016167084) (lf 138001863278660) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3211625) (lf 1107975676206120996) (lf 3211625) (lf 3211625)))) (node (node (node (lf 872488965) (lf 139651063988264) (lf 872488965) (lf 872488965)) (node (lf 3691421747) (lf 16107044904) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 9150666047623862812768) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957968363702) (lf 1107960283043332104) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1171471) (lf 1144014371850010678) (lf 1171471) (lf 1171471)) (node (lf 136352328261814) (lf 9372026947921477763116) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457348688) (lf 1130493675953225742) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224751809) (lf 7305793436785970806798) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 819742003734659206) (lf 1135024764781297750) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17248559295) (lf 117659824472116) (lf 17248559295) (lf 17248559295)) (node (lf 15503777959) (lf 1044925281758674980) (lf 15503777959) (lf 15503777959)) (node (lf 3391797) (lf 1044936278686892054) (lf 3391797) (lf 3391797))) (node (node (lf 1035927981061849222) (lf 7896107270340352737310) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 8855446067257749012544) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925295) (lf 1130533262130511942) (lf 1925295) (lf 1925295)) (node (lf 3342711) (lf 1153029267886997542) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13221601413) (lf 1135001675037114412) (lf 13221601413) (lf 13221601413)) (node (lf 99517816152213) (lf 7379481350381815316524) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007709) (lf 1130493675550572552) (lf 1007709) (lf 1007709)) (node (lf 141303956283625) (lf 6125057699778824273932) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1433743) (lf 918844280247222339) (lf 1433743) (lf 1433743)) (node (lf 1466539) (lf 7896071250339426730030) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 698140415546802196) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 738671708118220820) (lf 3227907) (lf 3227907))) (node (node (lf 156136825651220) (lf 774706000279437342) (lf 156136825651220) (lf 156136825651220)) (node (lf 11953832472922519257092) (lf 105565330604086) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9150666052579048063176) (lf 91269867634726) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522881) (lf 9076861016248450646038) (lf 3522881) (lf 3522881))) (node (node (lf 11611234443) (lf 8855446048566051340318) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 138551887888456) (lf 1679437) (lf 1679437)) (node (lf 7986913395) (lf 1130533264412213352) (lf 7986913395) (lf 7986913395)) (node (lf 89620801191966) (lf 108863999836230) (lf 89620801191966) (lf 89620801191966)))) (node (node (node (lf 9597689991) (lf 1116988376039227438) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 105564659515436) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 1130537656016338952) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 882782498147827724) (lf 2056427) (lf 2056427))) (node (node (lf 12013707411) (lf 13691805772) (lf 12013707411) (lf 12013707411)) (node (lf 8389107757) (lf 131953073193006) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 1130533258775068692) (lf 7315693637) (lf 7315693637)) (node (lf 3162383) (lf 882786896194338836) (lf 3162383) (lf 3162383))) (node (node (lf 352291) (lf 9297933719155262193694) (lf 352291) (lf 352291)) (node (lf 12027736542807803314182) (lf 8265105215404137693238) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057873101) (lf 12349300816) (lf 132507057873101) (lf 132507057873101)) (node (lf 3539277) (lf 1062950678135930916) (lf 3539277) (lf 3539277))) (node (node (lf 846771849111306380) (lf 1080958476085461032) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 9298122895628379537484) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104933028069) (lf 828743704423596040) (lf 139104933028069) (lf 139104933028069)) (node (lf 963859941058854942) (lf 8707755023276515573828) (lf 963859941058854942) (lf 963859941058854942))))) (node (node (node (node (lf 1106053) (lf 109962102112296) (lf 1108015258624950352) (lf 1106053)) (node (lf 4362461225) (lf 13422362664) (lf 4362461225) (lf 4362461225)) (node (lf 14430134419) (lf 139654620758136) (lf 14430134419) (lf 14430134419)) (node (lf 140204444672183) (lf 1044936277747367944) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1155085) (lf 918834390481076278) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 138550008840236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523603999) (lf 85221547048972) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002361) (lf 6125057700878335901710) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 5838725143) (lf 16644333688) (lf 5838725143) (lf 5838725143)) (node (lf 12953575599) (lf 8264961099116549947444) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 140754333909014) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 738672807629848598) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 7084369466302363254814) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 9371864829330008408128) (lf 4899528713) (lf 4899528713)) (node (lf 9298240007367613317292) (lf 1130533261996294212) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3195245) (lf 1153049058962374692) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1409392645) (lf 819749701120606252) (lf 1409392645) (lf 1409392645)) (node (lf 12282388627) (lf 1008923970718318632) (lf 12282388627) (lf 12282388627)) (node (lf 1108003719927611542) (lf 9372063005305799114848) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372058511608756486326) (lf 1153051256106614792) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1215988393071165446) (lf 12885450816) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 516147) (lf 98967723868206) (lf 516147) (lf 516147)) (node (lf 843877) (lf 1130511268139532302) (lf 843877) (lf 843877)) (node (lf 141303956250849) (lf 891790796914212878) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 963870386419851398) (lf 1135030262339436640) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17248559289) (lf 138550545711156) (lf 17248559289) (lf 17248559289)) (node (lf 108807751488355205487820872) (lf 1098968479434702884) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424567) (lf 7305793441184017317910) (lf 3424567) (lf 3424567))) (node (node (lf 57727112241189) (lf 8265060166213724373022) (lf 57727112241189) (lf 57727112241189)) (node (lf 127556839325892) (lf 9150666030031676768320) (lf 127556839325892) (lf 127556839325892)) (node (lf 2089135) (lf 140750777180230) (lf 2089135) (lf 2089135)) (node (lf 3375485) (lf 1098969576328790054) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7231862348606289805445) (lf 878301994572759086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702859493557) (lf 8855220876281263800364) (lf 134702859493557) (lf 134702859493557)) (node (lf 1827037) (lf 138001058430984) (lf 1827037) (lf 1827037)) (node (lf 1153058410315284712) (lf 738667310071709708) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 96217938911367) (lf 963880277192015907) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056363) (lf 109962840309806) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 1130494775867523092) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 7231871355800711905300) (lf 3350935) (lf 3350935))) (node (node (lf 1288081172555022350) (lf 918821190502776862) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 125907840344261) (lf 7527172402059630149686) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117024664621465800) (lf 1062940781927301158) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3227973) (lf 7231871364596804927524) (lf 3227973) (lf 3227973))) (node (node (lf 8633859947400709554314) (lf 9150666011339979096094) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 9150666034429723279432) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880275) (lf 1130537662727225452) (lf 16577880275) (lf 16577880275)) (node (lf 783713201077731358) (lf 134152767570000) (lf 783713201077731358) (lf 783713201077731358)))) (node (node (node (lf 10134610055) (lf 1144021519413788718) (lf 10134610055) (lf 10134610055)) (node (lf 11437512784544503578646) (lf 9371810775139363586092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 140754333794312) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 891789697402585100) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7748434236364146507923) (lf 1080976073842098252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123837) (lf 8265105211006091182126) (lf 16980123837) (lf 16980123837)) (node (lf 6778560549) (lf 1130493676490096662) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 891794095449096212) (lf 3408153) (lf 3408153))) (node (node (lf 1400995) (lf 7379481342685233922078) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 9371909859828724056118) (lf 13490512007) (lf 13490512007)) (node (lf 130307900154029) (lf 129754721378412) (lf 130307900154029) (lf 130307900154029)) (node (lf 3211609) (lf 8560172045895129923620) (lf 3211609) (lf 3211609))) (node (node (lf 8707709974640019669132) (lf 1008901980485435432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097415308) (lf 9372026965513663807564) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135043461982863588) (lf 828744803935240200) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 1116982328389730334) (lf 1107993268392165444) (lf 1116982328389730334) (lf 1116982328389730334))))) (node (node (node (node (lf 1138823) (lf 1597480) (lf 9076897092324469669996) (lf 1138823)) (node (lf 7583670313) (lf 1117002666804314152) (lf 7583670313) (lf 7583670313)) (node (lf 7986667591) (lf 9298167937122211463254) (lf 7986667591) (lf 7986667591)) (node (lf 140204310421719) (lf 882780299124572168) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9887797121270128132100) (lf 963877534855512118) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653868811560468630) (lf 9298122878036193493036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 1062934733606715404) (lf 1827031) (lf 1827031)) (node (lf 141304358969585) (lf 738668409583337486) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 47832447049751) (lf 16912449603) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 8265006135112823734324) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 138001058660388) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 828753600967917590) (lf 3227943) (lf 3227943))) (node (node (lf 88859811084653856798556166) (lf 9150404802561591132190) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 136352327729216) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114734823) (lf 1130538759554515012) (lf 17114734823) (lf 17114734823)) (node (lf 3195253) (lf 101166210482214) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4630683653) (lf 918841537910636588) (lf 4630683653) (lf 4630683653)) (node (lf 1482805) (lf 1080987063388209192) (lf 1482805) (lf 1482805)) (node (lf 794711) (lf 9372081028500401651824) (lf 794711) (lf 794711)) (node (lf 8121147497) (lf 6051198665889813790732) (lf 8121147497) (lf 8121147497))) (node (node (lf 10671480971) (lf 1080969474624847936) (lf 10671480971) (lf 10671480971)) (node (lf 1548467) (lf 7896026214343152943150) (lf 1548467) (lf 1548467)) (node (lf 942183) (lf 137998239399950) (lf 942183) (lf 942183)) (node (lf 9482770506747171700928) (lf 1153049057485979662) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 172041) (lf 1135039058432458864) (lf 172041) (lf 172041)) (node (lf 614467) (lf 9298122882434240004148) (lf 614467) (lf 614467)) (node (lf 108807751488355205487591464) (lf 140748495478820) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440955) (lf 1153029266813255702) (lf 3440955) (lf 3440955))) (node (node (lf 2751766537) (lf 136350046027806) (lf 2751766537) (lf 2751766537)) (node (lf 127556839325832) (lf 112163608428616) (lf 127556839325832) (lf 127556839325832)) (node (lf 7584194665) (lf 129752774836304) (lf 7584194665) (lf 7584194665)) (node (lf 3506557) (lf 9076861025044543668262) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2617319431) (lf 900815587818102830) (lf 2617319431) (lf 2617319431)) (node (lf 103915996881045) (lf 7084360466799689891884) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810587) (lf 1130512367248523272) (lf 1810587) (lf 1810587)) (node (lf 1153058410315186360) (lf 1153011673955860492) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9597722761) (lf 1135017068199903304) (lf 9597722761) (lf 9597722761)) (node (lf 4362575925) (lf 112161863598126) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 1130511268542185492) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 891813891221798932) (lf 3178761) (lf 3178761))) (node (node (lf 10671546511) (lf 1134993975837786142) (lf 10671546511) (lf 10671546511)) (node (lf 1026932878649893058) (lf 9371846809433940754486) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925291) (lf 1107976778201088038) (lf 1925291) (lf 1925291)) (node (lf 3162439) (lf 8707610890496253411364) (lf 3162439) (lf 3162439))) (node (node (lf 7315234853) (lf 9372062969021915398174) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947084) (lf 9372081006510169096264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 140754334613612) (lf 2007157) (lf 2007157)) (node (lf 819744752982736926) (lf 1099005864776204392) (lf 819744752982736926) (lf 819744752982736926)))) (node (node (node (lf 13355901063) (lf 12080930868) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957911) (lf 8855337969871575646252) (lf 101717107957911) (lf 101717107957911)) (node (lf 761933) (lf 1130484879725854732) (lf 761933) (lf 761933)) (node (lf 9445872513900345131196) (lf 1107962482066587660) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 434197) (lf 1144026466477916236) (lf 434197) (lf 434197)) (node (lf 1564735) (lf 9371909855430677545006) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 138001058545686) (lf 15638241445) (lf 15638241445)) (node (lf 3440925) (lf 1062930883168305172) (lf 3440925) (lf 3440925))) (node (node (lf 88255274378863047984037892) (lf 8855220868584682405918) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430036103) (lf 9371954895824997842998) (lf 14430036103) (lf 14430036103)) (node (lf 139104396091597) (lf 135252279517302) (lf 139104396091597) (lf 139104396091597)) (node (lf 3539291) (lf 8560181053094384680996) (lf 3539291) (lf 3539291))) (node (node (lf 3154468879) (lf 12080021544) (lf 3154468879) (lf 3154468879)) (node (lf 1630351) (lf 131955757547606) (lf 1630351) (lf 1630351)) (node (lf 1135041812513980596) (lf 828752500516749320) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 1134993975838007326) (lf 9076861041537218084932) (lf 1134993975838007326) (lf 1134993975838007326))))) (node (node (node (node (lf 1204363) (lf 131952334995496) (lf 1204363) (lf 1204363)) (node (lf 1369155862459154472) (lf 1008918473160097832) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 65427317907527) (lf 9372026971011221946454) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310323383) (lf 8560181037701221892104) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13758472325) (lf 1008913531129298998) (lf 13758472325) (lf 13758472325)) (node (lf 136902151184565) (lf 9298167914032467279916) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826975) (lf 140747891376140) (lf 1826975) (lf 1826975)) (node (lf 141304358904001) (lf 747675608838094862) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 100615985488007) (lf 17047249022) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325151) (lf 109963242962996) (lf 17114325151) (lf 17114325151)) (node (lf 1892551) (lf 1130512369127571492) (lf 1892551) (lf 1892551)) (node (lf 3178801) (lf 1153012774138593302) (lf 3178801) (lf 3178801))) (node (node (lf 127005875364007) (lf 8265006123018195828766) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094345) (lf 8855401031261475225664) (lf 7047094345) (lf 7047094345)) (node (lf 17114734767) (lf 138001997496390) (lf 17114734767) (lf 17114734767)) (node (lf 3162487) (lf 7305793449980110340134) (lf 3162487) (lf 3162487)))) (node (node (node (lf 11074084997) (lf 1008900880973791267) (lf 11074084997) (lf 11074084997)) (node (lf 11363716799950764785684) (lf 1117024657037197352) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 991329) (lf 698136016694919176) (lf 991329) (lf 991329)) (node (lf 136905775554745) (lf 6051207673089068548108) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222791) (lf 1144019866924613667) (lf 11745222791) (lf 11745222791)) (node (lf 1564851) (lf 9297978763947629002798) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 1130533258372415502) (lf 1925349) (lf 1925349)) (node (lf 9482761497348356702400) (lf 1153003977911222292) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1269899) (lf 1144050655733727352) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 9298167918430513791028) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 882796796832153638) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375425) (lf 1044917583902015510) (lf 3375425) (lf 3375425))) (node (node (lf 10920940888539839889416) (lf 8855401012569777553438) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 13758980235) (lf 117661166649416) (lf 13758980235) (lf 13758980235)) (node (lf 17248952557) (lf 135250333057104) (lf 17248952557) (lf 17248952557)) (node (lf 3408255) (lf 1062957276547874884) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4764852231) (lf 11678277678) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424759956) (lf 7084369473998944649260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826971) (lf 1130531058946473992) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 101164465651724) (lf 1040507) (lf 1040507))) (node (node (lf 9530605704) (lf 1144024264971190339) (lf 9530605704) (lf 9530605704)) (node (lf 4094074925) (lf 9298077843139431333934) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 137998642053140) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 1098979474081218580) (lf 3326217) (lf 3326217))) (node (node (lf 1843393) (lf 7895981169550786134046) (lf 1843393) (lf 1843393)) (node (lf 1026932878448541828) (lf 131953610063926) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129722466349) (lf 107764488822852) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293511) (lf 882806693040783396) (lf 3293511) (lf 3293511))) (node (node (lf 130303739125925) (lf 918828887084204072) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 136353133035596) (lf 130306960629957) (lf 130306960629957)) (node (lf 13724936103172250566708) (lf 140754334695542) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 918841536971112478) (lf 140753327554668) (lf 918841536971112478) (lf 918841536971112478)))) (node (node (node (lf 9740205152082650513412) (lf 1008905279020367907) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717107859607) (lf 7896125292435443646508) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353229) (lf 747682759690207244) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 1153051256375050252) (lf 2089087) (lf 2089087))) (node (node (lf 12080816274) (lf 14362001475) (lf 12080816274) (lf 12080816274)) (node (lf 8523358271) (lf 9371954891426951331886) (lf 8523358271) (lf 8523358271)) (node (lf 16443547845) (lf 85222218137622) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 1153049057888632852) (lf 3359007) (lf 3359007))) (node (node (lf 125906229502117) (lf 6715425577628246376478) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 7527172407557188288576) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127590573) (lf 17181925560) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490145) (lf 1153030367264423972) (lf 3490145) (lf 3490145))) (node (node (lf 11745452199) (lf 12214255656) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 131956428636256) (lf 62128917192781) (lf 62128917192781)) (node (lf 69827109511223) (lf 828753600028393480) (lf 69827109511223) (lf 69827109511223)) (node (lf 94568939094056) (lf 1062958370958999622) (lf 94568939094056) (lf 94568939094056)))))) (node (node (node (node (node (lf 548869) (lf 100066497314856) (lf 1099005860212703312) (lf 548869)) (node (lf 3154485289) (lf 963875879145439272) (lf 3154485289) (lf 3154485289)) (node (lf 1513271053890756680) (lf 138554572243056) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 136905775538359) (lf 882806691161735176) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9597722763) (lf 1144013272338382900) (lf 9597722763) (lf 9597722763)) (node (lf 135802505322663) (lf 123156845821996) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338079) (lf 1130511268005314572) (lf 6510338079) (lf 6510338079)) (node (lf 17249067231) (lf 6051207674188580175886) (lf 17249067231) (lf 17249067231))) (node (node (lf 2080563219) (lf 16107462768) (lf 2080563219) (lf 2080563219)) (node (lf 8523341871) (lf 9372062977818008420398) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 1098963531296833558) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 828752501456273430) (lf 3178789) (lf 3178789))) (node (node (lf 1026915284114751620) (lf 8855247890182446678046) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 112163071557696) (lf 57729796874311) (lf 57729796874311)) (node (lf 8855504637150434525356) (lf 1044942876092203076) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3228009) (lf 140748494864420) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1409359877) (lf 783720904101576748) (lf 1409359877) (lf 1409359877)) (node (lf 12282405043) (lf 16643981352) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951430) (lf 9298240000213807661152) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372063017957968232630) (lf 140746615816200) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 25840603750411) (lf 1144014369366499382) (lf 25840603750411) (lf 25840603750411)) (node (lf 136352328261812) (lf 9298276000423524368428) (lf 136352328261812) (lf 136352328261812)) (node (lf 17248821471) (lf 747682759824424974) (lf 17248821471) (lf 17248821471)) (node (lf 141304224686305) (lf 882783597659455502) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 963857191810515078) (lf 1135024762163740739) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559225) (lf 123157382692916) (lf 12953559225) (lf 12953559225)) (node (lf 1908841) (lf 1130531060825522212) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 1062950677196406806) (lf 3424565) (lf 3424565))) (node (node (lf 8486322024707295297670) (lf 9298059819944828796958) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 9150593972437638709312) (lf 110514274869385) (lf 110514274869385)) (node (lf 2089191) (lf 1098987171132375110) (lf 2089191) (lf 2089191)) (node (lf 3449251) (lf 891803991053746214) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 1144008874291871788) (lf 11074183301) (lf 11074183301)) (node (lf 134702322573477) (lf 7527055302971760164908) (lf 134702322573477) (lf 134702322573477)) (node (lf 778315) (lf 747682759421771784) (lf 778315) (lf 778315)) (node (lf 141303956283577) (lf 828752500785184780) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 96217938911371) (lf 918844288233209928) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466523) (lf 8265006131814288850990) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 738675560972320788) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 8560027921910960783380) (lf 3293443) (lf 3293443))) (node (node (lf 156136825651212) (lf 783713199668396062) (lf 156136825651212) (lf 156136825651212)) (node (lf 97926681079912863791333380) (lf 7896071254737473241142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117024664621465828) (lf 137999850012710) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3547567) (lf 1153051257046138902) (lf 3547567) (lf 3547567))) (node (node (lf 15772000427) (lf 9150593953745941037086) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710733) (lf 139651399532616) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 1130537662458789992) (lf 16577896691) (lf 16577896691)) (node (lf 774708756708950046) (lf 140750777417798) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 10134560903) (lf 1135002774548742190) (lf 10134560903) (lf 10134560903)) (node (lf 65424633159703) (lf 7896071249239915102252) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 1107970729612066824) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 8560172032700990390284) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 963882481382768716) (lf 14161191059) (lf 14161191059)) (node (lf 1024061) (lf 136351119769646) (lf 1024061) (lf 1024061)) (node (lf 7315693605) (lf 140747891441684) (lf 7315693605) (lf 7315693605)) (node (lf 3211535) (lf 8560172037099036901396) (lf 3211535) (lf 3211535))) (node (node (lf 417827) (lf 9371720695450234617886) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 8855401025763917086774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057873069) (lf 16845832272) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178833) (lf 140749837729828) (lf 3178833) (lf 3178833))) (node (node (lf 1062952877763674276) (lf 1135001672419213352) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062962225558880396) (lf 8855446073854818779212) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104933028021) (lf 7231790284410349322248) (lf 139104933028021) (lf 139104933028021)) (node (lf 963877533244899358) (lf 1044942872669454404) (lf 963877533244899358) (lf 963877533244899358))))) (node (node (node (node (lf 1204357) (lf 112161125400616) (lf 140753326932048) (lf 1204357)) (node (lf 7583686697) (lf 963880277192015912) (lf 7583686697) (lf 7583686697)) (node (lf 16309182611) (lf 139654889193596) (lf 16309182611) (lf 16309182611)) (node (lf 136905775440087) (lf 1062950676256882696) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 5167489035) (lf 12215148598) (lf 5167489035) (lf 5167489035)) (node (lf 9076653869361651925142) (lf 139649520484396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321431) (lf 137998105182220) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002353) (lf 828752500919402510) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 5838921751) (lf 16643981379) (lf 5838921751) (lf 5838921751)) (node (lf 12953575583) (lf 9150404814656219037748) (lf 12953575583) (lf 12953575583)) (node (lf 7986798631) (lf 747687708499165220) (lf 7986798631) (lf 7986798631)) (node (lf 3326245) (lf 8560027923010472411158) (lf 3326245) (lf 3326245))) (node (node (lf 30239724216359) (lf 7379517371482252951582) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 117660629778496) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114734827) (lf 1098986071620747332) (lf 17114734827) (lf 17114734827)) (node (lf 3244397) (lf 9076861023945032040484) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2483134469) (lf 819749694678155308) (lf 2483134469) (lf 2483134469)) (node (lf 16308953267) (lf 1080981565829988392) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553853078) (lf 9372081019704308629600) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 6051171644292049518604) (lf 2039929) (lf 2039929))) (node (node (lf 1215997189164187654) (lf 13087801408) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 417835) (lf 8264952088618760306734) (lf 417835) (lf 417835)) (node (lf 942181) (lf 891797947900542990) (lf 942181) (lf 942181)) (node (lf 141303956250817) (lf 1044913185855504398) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1543675913) (lf 1144037461594194016) (lf 1543675913) (lf 1543675913)) (node (lf 1153027620231151800) (lf 139650057355316) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108807751488355205487820840) (lf 1130537657895387172) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506487) (lf 882787995705966614) (lf 3506487) (lf 3506487))) (node (node (lf 2751782921) (lf 117658348077086) (lf 2751782921) (lf 2751782921)) (node (lf 110514207752328) (lf 9298239982621621616704) (lf 110514207752328) (lf 110514207752328)) (node (lf 1144046262452797614) (lf 140754334302278) (lf 1144046262452797614) (lf 1144046262452797614)) (node (lf 3391869) (lf 1107976775717748774) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1105927) (lf 864786796906020910) (lf 1105927) (lf 1105927)) (node (lf 101716973625493) (lf 9150368781461153497132) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 882790748243132424) (lf 1810643) (lf 1810643)) (node (lf 9445854497302812360888) (lf 8560027917512914272268) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671480967) (lf 963880282359513160) (lf 10671480967) (lf 10671480967)) (node (lf 2056347) (lf 8855337970971087274030) (lf 2056347) (lf 2056347)) (node (lf 1925315) (lf 101165472841748) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 747678907372978196) (lf 3514795) (lf 3514795))) (node (node (lf 1288081174635470870) (lf 10603528222) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 112713432342661) (lf 109963377180726) (lf 112713432342661) (lf 112713432342661)) (node (lf 1117024664621449416) (lf 1130533259983028262) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3260741) (lf 7305658340891777351716) (lf 3260741) (lf 3260741))) (node (node (lf 1417261) (lf 9298239963929923944478) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 9298239987019668127816) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 1108015261108060268) (lf 16577880243) (lf 16577880243)) (node (lf 878297595452440606) (lf 135252279214160) (lf 878297595452440606) (lf 878297595452440606)))) (node (node (node (lf 11208351879) (lf 819754099167117364) (lf 11208351879) (lf 11208351879)) (node (lf 11437512780695877238806) (lf 7527172396562072010796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8389402717) (lf 698136016963354636) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719085) (lf 1044912086343876620) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220629) (lf 1117004868713644108) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 8855401021365870575662) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 747682760361295894) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 8560181044298291658772) (lf 3424537) (lf 3424537))) (node (node (lf 1466531) (lf 95668115193886) (lf 1466531) (lf 1466531)) (node (lf 127008023060679) (lf 8855446061760190873654) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091621) (lf 138004548485228) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359067) (lf 8707745998485074772004) (lf 3359067) (lf 3359067))) (node (node (lf 1062952877763625100) (lf 1135002771930857512) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663175) (lf 9372062994310682837068) (lf 1663175) (lf 1663175)) (node (lf 9298276040563618513076) (lf 7231799291609604079624) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 1116979577060089886) (lf 140750642348100) (lf 1116979577060089886) (lf 1116979577060089886))))) (node (node (node (node (lf 1204359) (lf 123151745089571) (lf 1153056760375722092) (lf 1204359)) (node (lf 7583834157) (lf 1135017065582231592) (lf 7583834157) (lf 7583834157)) (node (lf 5839052823) (lf 9371954913417183887446) (lf 5839052823) (lf 5839052823)) (node (lf 140204310421687) (lf 8560172030501967134728) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11610988683) (lf 1008906378532012067) (lf 11610988683) (lf 11610988683)) (node (lf 106115288719541) (lf 9371909854331165917228) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114587351) (lf 1130533258238197772) (lf 17114587351) (lf 17114587351)) (node (lf 141304358969569) (lf 8560027918612425900046) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 100615985488019) (lf 16913031292) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325175) (lf 9298023803242437673012) (lf 17114325175) (lf 17114325175)) (node (lf 15638257863) (lf 882795697320525860) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 7231871356900223533078) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120682653817520134) (lf 7527136360068471586846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028805) (lf 138551351017536) (lf 7047028805) (lf 7047028805)) (node (lf 1974503) (lf 140750642962500) (lf 1974503) (lf 1974503)) (node (lf 3277173) (lf 1044936279760633894) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4630814725) (lf 11544059948) (lf 4630814725) (lf 4630814725)) (node (lf 64324987297813) (lf 1117015860944044072) (lf 64324987297813) (lf 64324987297813)) (node (lf 712777) (lf 9372081032898448162936) (lf 712777) (lf 712777)) (node (lf 8121131113) (lf 7231790286609372577804) (lf 8121131113) (lf 8121131113))) (node (node (lf 11745222795) (lf 1116998271643877440) (lf 11745222795) (lf 11745222795)) (node (lf 1548459) (lf 8264961095818015064110) (lf 1548459) (lf 1548459)) (node (lf 843843) (lf 1044920335231418382) (lf 843843) (lf 843843)) (node (lf 9482770506747171569856) (lf 9076861011850404134926) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 153933104447496) (lf 1144046257687216240) (lf 153933104447496) (lf 153933104447496)) (node (lf 680003) (lf 9371909858729212428340) (lf 680003) (lf 680003)) (node (lf 108807751488355205353373736) (lf 140754334023716) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506491) (lf 891795194960723990) (lf 3506491) (lf 3506491))) (node (node (lf 7046766629) (lf 138549069316126) (lf 7046766629) (lf 7046766629)) (node (lf 127556839309448) (lf 8855355999663247949896) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584194641) (lf 138004547862608) (lf 7584194641) (lf 7584194641)) (node (lf 3539325) (lf 891820490707484740) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4764803079) (lf 918829992434565166) (lf 4764803079) (lf 4764803079)) (node (lf 134702322458773) (lf 98967589650476) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 85221278613512) (lf 1827027) (lf 1827027)) (node (lf 1153058410180968632) (lf 747674509326467084) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1171597) (lf 1135017065582231619) (lf 1171597) (lf 1171597)) (node (lf 4362575917) (lf 8265060175009817395246) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 891797948303196180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 101165002522644) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140077751713934) (lf 6420241643651337650206) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 918844288368394372) (lf 8265060179407863906358) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941613) (lf 1130538757541249062) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 9002758795676143108132) (lf 3211591) (lf 3211591))) (node (node (lf 7315234829) (lf 9372080983420424912926) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939107644646129676) (lf 117661435084876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727597867061) (lf 1130538762775740532) (lf 68727597867061) (lf 68727597867061)) (node (lf 864780749256523806) (lf 140753059119208) (lf 864780749256523806) (lf 864780749256523806)))) (node (node (node (lf 13356032135) (lf 12080144436) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669491) (lf 9298059827641410191404) (lf 135802102669491) (lf 135802102669491)) (node (lf 1024093) (lf 698140415009931276) (lf 1024093) (lf 1024093)) (node (lf 9445872513900345000124) (lf 140746884251660) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3556941829) (lf 1144026463994478659) (lf 3556941829) (lf 3556941829)) (node (lf 4362592311) (lf 8855446057362144362542) (lf 4362592311) (lf 4362592311)) (node (lf 16443613413) (lf 882790749182656534) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 1098959680724140052) (lf 3473693) (lf 3473693))) (node (node (lf 88255274414891845003001860) (lf 9150368773764572102686) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503777927) (lf 9150666024534118629430) (lf 15503777927) (lf 15503777927)) (node (lf 139104396091565) (lf 138005219573878) (lf 139104396091565) (lf 139104396091565)) (node (lf 3318163) (lf 8707755005684329529380) (lf 3318163) (lf 3318163))) (node (node (lf 3154436111) (lf 1008905279020367912) (lf 3154436111) (lf 3154436111)) (node (lf 122059348295822) (lf 136353804124246) (lf 122059348295822) (lf 122059348295822)) (node (lf 1135043461982748852) (lf 738665111048454152) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 1144003926154002462) (lf 1153051260133146692) (lf 1144003926154002462) (lf 1144003926154002462))))) (node (node (node (node (lf 1335443) (lf 136350381572136) (lf 1335443) (lf 1335443)) (node (lf 1369155863667130412) (lf 1135019264605519912) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 65426780905495) (lf 9298276023513268551766) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 1153030365385375752) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 13758734477) (lf 1080963977066709046) (lf 13758734477) (lf 13758734477)) (node (lf 105565532897460) (lf 9371954890327439704108) (lf 105565532897460) (lf 105565532897460)) (node (lf 17114587295) (lf 140754333827084) (lf 17114587295) (lf 17114587295)) (node (lf 141304358772929) (lf 882806691564388366) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 118208171532423) (lf 1008923977362178134) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581121) (lf 8265042163909842763828) (lf 1581121) (lf 1581121)) (node (lf 1892519) (lf 90170356006948) (lf 1892519) (lf 1892519)) (node (lf 3211569) (lf 882806692101259286) (lf 3211569) (lf 3211569))) (node (node (lf 819750800901554310) (lf 8855301933377975222302) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436416009) (lf 9150548936441364922432) (lf 5436416009) (lf 5436416009)) (node (lf 1974447) (lf 1044943975603830854) (lf 1974447) (lf 1974447)) (node (lf 3252619) (lf 882796791798988838) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 1008900885470511148) (lf 13221568645) (lf 13221568645)) (node (lf 11363716799950764670996) (lf 1144050653250650152) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 991305) (lf 1130481580922486792) (lf 991305) (lf 991305)) (node (lf 141303956300009) (lf 828744804203675660) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1171591) (lf 1144019869408149568) (lf 1171591) (lf 1171591)) (node (lf 1564843) (lf 9371765740242601426990) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 1098963530759962638) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 828752501322055700) (lf 3162371) (lf 3162371))) (node (node (lf 4093812749) (lf 1144050657881211000) (lf 4093812749) (lf 4093812749)) (node (lf 1728707) (lf 9371954894725486215220) (lf 1728707) (lf 1728707)) (node (lf 132506789388489) (lf 1130511269750145062) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408193) (lf 1107967979624726550) (lf 3408193) (lf 3408193))) (node (node (lf 1400875) (lf 9150548917749667250206) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 123158724870216) (lf 1925323) (lf 1925323)) (node (lf 17248952553) (lf 138005219033168) (lf 17248952553) (lf 17248952553)) (node (lf 3441023) (lf 1098986073566904388) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2617434119) (lf 11677491246) (lf 2617434119) (lf 2617434119)) (node (lf 9002839869819446395028) (lf 100067101294636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 1062934733338279944) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 1044936278015803404) (lf 2072827) (lf 2072827))) (node (node (lf 1204243) (lf 1144024269602144328) (lf 1204243) (lf 1204243)) (node (lf 499765) (lf 9371864819434403758126) (lf 499765) (lf 499765)) (node (lf 7047258181) (lf 1044920335634071572) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 1107986673335975956) (lf 3178765) (lf 3178765))) (node (node (lf 15033958558) (lf 8264916051025648255006) (lf 15033958558) (lf 15033958558)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 138001864130628) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342663) (lf 891813892295540772) (lf 3342663) (lf 3342663))) (node (node (lf 103915460010125) (lf 11543085096) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 138552156323916) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104933028083) (lf 630578719991365640) (lf 139104933028083) (lf 139104933028083)) (node (lf 10940039198) (lf 140753864425588) (lf 10940039198) (lf 10940039198)))) (node (node (node (lf 13490004103) (lf 1008905283517022260) (lf 13490004103) (lf 13490004103)) (node (lf 135802102669479) (lf 8265060173910305767468) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553499295948) (lf 1130494775330652172) (lf 138553499295948) (lf 138553499295948)) (node (lf 1720444884832141374) (lf 1153056753933271052) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 98966046916740) (lf 14362894422) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228309039) (lf 9150666020136072118318) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 137998776270870) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 9076861015148939018260) (lf 3408159) (lf 3408159))) (node (node (lf 125905692565637) (lf 7084360459103108497438) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528773) (lf 109964048269376) (lf 4899528773) (lf 4899528773)) (node (lf 130307497500845) (lf 891820488761327684) (lf 130307497500845) (lf 130307497500845)) (node (lf 3514795) (lf 1044925280483409956) (lf 3514795) (lf 3514795))) (node (node (lf 11745452175) (lf 1008906378532012072) (lf 11745452175) (lf 11745452175)) (node (lf 62128917192777) (lf 136354475212896) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826975031351) (lf 7231871349203642138632) (lf 69826975031351) (lf 69826975031351)) (node (lf 107213926793256) (lf 1098987168514834502) (lf 107213926793256) (lf 107213926793256)))))))
set_option maxRecDepth 524288 in
private def p33391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d848af81af1ea1464612985f2a31f1d5c872515f8a32457a8bfc51722fd46361fa8e94a3170e942a2518984fe06928a5c1332295461e0ac82a4a30b104c132812aa2ff13bc8bf51838a22432a8bfd17f0a8d46062e3866f0bd945fe2e08f86a2c318a41448f0ca26b3dfc89a91611ea201548c086db0eee1c5c36b87ab0e96460c02a81630a2e0cec1bc91851f0a143c8bf8194a30b10948ae5183874a3dac198802b0691460619d807d004600ac7b583a509e60d6a8bfc3f503ee3a528b0c51722c145f63258f86a2f71bcc37f517983960b42869d0d30e9545de0159132a2eb058c2878267032d44d689a8f7ea2e7058c2888196a2e3146484c516f8a1a432a8b6c027219545ae0aa8e94a2d316fc7c3516583ee06528b1c33302c614440cb836704ca104c3145135a2ba3dcc8b18f5100ae459489a51679ee614440b180571f0a45643ae87550eee1ea438b86d5032e01f4133914b826a008c8a551658dba1cec3af90e4a2c714648b0cf6122bf42648aec1331e19456e02090aea2b30ccc286841506cd44ae8958194a2af1714300515582623b12895d12b0e31454e1318f82a2a3043c1b3514f869245368328756a2973c348578ec4a2931cec3af514784a603fa8a2c00d002e03ea8a1c7770e2d450622c83e2a27f43f43a4513d82c6065c887819504ca3e140f8851b0d0a43c489dc4cd0b5d44d689a807ca273136c29951378a66001e85c8782800b01cc7a880751ee614440368e9500060004002800703ee446c0ca81490e321cec3af83670826105409482811f0944d60138ec501c6008c07d5133866213a41a451318dba44be39d875f21c50d8e1998362885f0cec1d390c4885b10b422b842ea25b171c27e84d6a05b0ce4816510f84ce443a895c73b0f1614ba894c6371ec2094c7c151278a1a107c1b351258eee1b6a149c06701050a4614882bd0525448e27886490a95448602c80850015443e0b1910ea23f00f488ec06b0105446e0b181f7032a446605591178e2a44563cf86e8a227003c0068124a2230034093510f8a16017c0cb42638b8e18f4314425f84c60ad412f510da04a053a831c49506d2109a58bc07720c529568868b1705ca2952886c2db05aa0b5c52d412d88a6113418b868a825304b400b81288bef05a402181828be30eec1fb458d8bee12fc2f845898b1a12f42c4510b8a1214ca884c5510b5d441e189828aa20b038c0935103897612f42d750fba1f63f22880c73b0f1543fe27c854ea1fb1ea43aa90e283b314242858fa682eb058401781d902e943ee31b8fcca1f3038c07f462b8aa2162a313c627098e18aa0d3c16b0a46069a87bc33908f20d7239cc7c305621d1c39c50f584da43ce3df872d8f4e1cb2878c51b0d0a1892877c3390a020d72876c6250c460a2421450eb850210a23cac7570f561e52874c16d038a0082873c6850b5d432e02b90caa1cb1444871c33306c94386199806306cd1e5e3c88796a1bf089c16850dd82d6147c26b50db8e8a1b5286cc49107ed435e28f80690345435603e87098e12434e3d586d6a1a31e1c390c79f0e41433e3a287828e3b1ea438e50cda1721d9a865c33306ca01f43aa87a90da943261d0838718a9431e0e18204a18b00fc1ad50c389ae198c2e68468a183144c2a350bf82c241740bc50bd85b20c821a3c331068d42ee1998360a1731ea43aa50b788aa119c1f250b582c205d2859c66321651a1e19884df07260d1a2e4c68708d217242f650b38b9211a2858c4df072e14ca857c0e301f542b633084970c3e1a2a855c3010216053a854c5430b85429e172855f0cd542963be877f0e8519e623e8678a147197c33b86790b8e13dc26b40fd81fa003c08150a182d200f427f825103111b0e00586c30d81427e25286830f721de2377c7a70ddd42762798354a13713d42a4509982d609f40d2509789c205d284ac601095e14ca849c4f10a8d424611782d0a11f089c146508d809203fa845c0e30255422619c8169009600823ccc4f907ba0d72364c6c90f31421e3878784a10b14040258358a0bf1ddc3a8470f8f561c22366c6cd0e1d022e09e808a8dfb417c37e508388f242061dd83e4a0ff11dc2388a9ca0eb41d437e46d38dfa1b4c3bc84a4a0fb148c0d2507b82d6069a83cc0e9024941de0718124a0eb1eec3bc5073899a17ba830d061094941c60b58525034d41be3a6906d8f3e1b8a3c7c79f0f1d41ae2e385eca0d311e41f250678cbe19e2832c7ab0e95418e29281a4a0c31ebc3bd505f8f761eb282ec7510eee1c3282dc2eb20911db63a587ab0ed9416639387a70de9415e3a587ab0f0941562eb82e10cd1153e2a885848a9b153425d854ea0a71b3c3da5051811a155c824504f8a36189281cc2e3207141363dc87aca08b0b7c822504b82da05bc1685049838607aa823c7110f521d22817c65b205d411632d84770bae19a2821d0310641410639f86f38f621bca81fc2ef03c91c963d88724a07b0cf419f8468a077090481a503988ee156c3355037844e40d60e182ef05a140ce23b8144a0631ebc39f502f88ee19a2816c4fd06b540ae38387458f521c42368c6d10e891ebe3d887aea0531cf4813c7bb0df940963e087038efe1c0a3dcc7bb0f71408e04681eaa0430ad4146501f85de079a80ec7b90f761cf2367c6cf0df1406e23882d90289406624382fb029d) (ReplayFast.packedGroup 6 0x137426f8f851f0646447b5475589f2457a39bc1630a120ccc88587830f521c443aa9151032d1be61899036834b00147b986db1ea201a40d2837b07024662360c6f905621dfc39b41a58db63d440028f730a121b047628f61227a47947c2875d0eee1e8c20a91df0db644f47c2806902d63e1c3238f830b8a180413281a4a3bf1b6c6908d1f1f0e0ca48d2c06902d6435c28f81fd0402477a194c329234947a617790e903c9479e11a80fe8d831b6c7a8806902d63d8436081a4a3cb1b6c89e8f8500d205ac7b98333224e3c3413e81a4a27b01a48c4512f800a14240d885310b6244bc89e51e38e761c628f0c6850c4d46160b183330e221d540cb918506cd069628f81a4a3bf069413982d0a3bb0eec1f451db81b21b6a8aec51b22b947668678530a25f0014284912ea2d71c443aa8197032a0d9c13281f7082645aa360c27d0d81475e19682a4a3ab00d485890570691474e8678532a0fb05ac144907ca39f1804257852ca39707c409481490165471e0b5827f0a460682081c24b020546260b59188a2d745ac09451918c7a46421a4c33109be0d228d3c333239546061988348a2c3058c0cb5095808a42521b2c33304ca0d948b951318a1244c21b2c7190e760d928aec6850c450d963af8364a12b0ce40028509221644e426c91a71f01422e27b91809bef1d7c002878b8a12438a36dcdf7000a06ec1d1908b082645847b98f61238e45747a8850b02663c3403a84251f0a18d436d81351d8a1e2c13290770292055474a911b000601f23c5c50b02c6065c38c873b0f161e9484a515d962e45728b0c005074606ec199850900ae0d9c3ae87550eee1ea43c486d5231a45847c1518d89ba18dc885508b800a37dc1d181bb239e3d848e381331e1a01d458b8f510a16463438c873b0f1604d476280e321160a047c28635216214cc7b584dd1f06094c8464b1782d62c5a8c6d18d0009474606580208db7001436d87770e2e46368e2918ca39f00146fb8527076a00148e6c1bb074628328e5c41706cd471e02a91c702d63d428e4c0050c623e0c7c38253065a0a9a8e3c05500a63d447868b1784fa2c5a8e2c50b22c946462e384fd232146262919188a387012485751c18aa245f63378582a2031b7488085309eff440436e40059efe3d848be8004a37f0cec03a842506f1427e242909e8f1b1eac3c651bd877611a28ddc4e90bb546de0a48126a3333dac8cac03f010545a63d486e4800b00141bd8f7f22d2153238ec1630e39461e01d80829c9b055409346e983ee065438a879f0dd202bc0428e4c8e631eec39882b0850f0dec0414005850e00140358df700ea457289ac51722690016143804f1efe3dcc7b0800500ce01a47868f51230e144431786430c923e147c1841722b217141339198a30f01a47a880651d2a07dc02780671e1a14440b18333082e0d9c3ab875d0f561ddc3a587170332099413382a31f0a14548ca8f6b02623b141298f83226600c4726c0db1c9900161438f73230e3d442888df71ec200148db51b985de0982002c06d1d2a013c0d791650e221ea436a800500f945960b181af22c946de8ae8df6a327124425551879bee01cc786800d002e04bc07d8ec4a2cf13bc2a885bb0b0d1b8e25690e28d8304c47864287850e37dc7bf86c123261b8a8a7c16b162d452688b80ae8dc7145c1d491970a963dac26c84ef06623e040418023007239341e783490e9a1e7c37181d7012a02148c646c19efe464c3605121810a46da360cf73050e37dc7bf8f610d823c348b88f5122420eac7b580db1c9a00c48a451218d823c348b88f51010614440318163224203641328e9503ee459a360c33300c2453c1d58f6b082e036c726803101b23a5404291b91ea2144436081f706ce041c8c38758a3730184199816b0a3206940d1827f03e23e148d99126a29f018419980830022008c01f803b00723dac7628e4d01c2036474a86c11ea214640d2854b04fe13647c2914f224d4526288806302c60ccc06c8e95010a07dc8dc82a502b2049409480df0826002c1b391490d9546e6288816304ca0a040cc8f850e3245248ac51878f3e1ba40555121a30e444a360c51100c6058c199808503ee448436586c70d821cec3bb87ab0ebe1c5c373836703320454055435b86720d6a8dbd1b322b146d687191b3815e46c688a8758a35f14542a351ad88be116421351ab8a8e164c26b51a981b23a528c7c74b0f56018c8c7471d832a088438e8710a32b0eac8ca51a787c20d728afc339008a457a8ccc75d233218028d2c24b054d468e12982a6a3430a0415242438496090c168519f84a603f28cec4f30a8d462e1998267224e45cc8a1d1430eb945fe19d84ef008a0e948afc3e106b144d6279918a850f3dfc89a915f050d459e0cc912fa25e1c62143d193050d452e30184d68963015c8ac4287896245fc8a54285850a0a1c1685163895a432a8a5cf7300ae458c8a5807ca2c712b489844b19f0213947b591971ee612c428c851522ce3d42258c0571f02138c7c191610dba1cec3af91591f0a171c258516180fa04cc09a80231ec23c34762825321f112c625884ad0dba1b6c39d87770ebe1c5c1b391630826105c8b08f50a26b3dfc8af9134a3370e942a451998eee1e8a3a8c16b03491b2636487508f3b1ea43ce51978a2e0e948cac4f30a95464e8be8f60a2bf)) (q (ReplayFast.packedGroup 6 0x9940938149225e001401f803903f200ec011849d0be242b474a827d0a3e068c0f88f5f00ba04fc0598509222a1d6487150ada15a446c02e91271c8a3d347a980851a4a0644056512780ba3d843ac911503ee02ca88dcf7503623d3a856d0ad141643b48ab41f980ce449c8a881f9010a0de47c185052236016c093812b02920994056911503ee457e38a8198a2af39141e58f4ca2ab415c89550cfa19e44aa8a9cf5d0796391a0fcc1f91eea0e4c7b451519c9e0e4c7245149873a0e447b65147a256137c01a91438f0a44e68329180a26f0f14202512d80b607dc2858194a257137c29851279d2e0e4c748511b9ea60e4c7a651178a1216e487190cd080d43be1ce8e96a1db3d84872d1431ee54086810832ea15b3a4c72580851e9e07dc02d90ad015e038c88a812b0e2a09940c94d2587961a1a20ec6570b8e19520fcc38706fa3db209fc333020a3a5c6928f8b1c9e3b1c02e850d010a00b487187590ebe445405780ad03ea07e40a4812701be1b2c0b388cd083a053c37f813f0d89435e2dc85b71f11431622b845f07ed42b67498f4f1d86392c0b181f700b600b404280af0dce445438a8193032a099425b812b01be1b0a853c4f306b5422e7b0851103ee422a84ec7af0eed425e05791170329422e3af91e30329421628f81a2a0fb0e441c28f688f7711343dd5071a292066282ac5b91ee940e624885f0a05f09940944f85873a0e147ba4f838a4a0de26fbc51706f11eee22883f68f63148c87645c980e617223d5c04b21dd1ea61c5918c8f4f01448e247a180aa45923cfc33922591e4e031918a8f230ccc893477f82c2425a3bec65b214d19b632d866c82f305840bc417782c205da1a1c33106850d16198834486970cc41a5419982c606620c9c16303250d9e1998366832b058c0ca467f8cba19fa340c65d0d011dde32d90388eeb196c82a46698cb619a2335c65b0cd51a0e32e86828ee70e5c6fb47478c72422a382c7470e091bee3a386fa8e6b1dfc39a47638efe1df239dc77f0ec51b2e39d86ca8dbb1cec36e46c78eee1b1a3aec7770eb91d863c987608e4f1e9c39347338f621cca362c7b10d891dbe3dd876e8e531eec39447718f221e823b5c79f0ed51b863d586e08d7f1ea435f444b8eea112a3b7c76f08951cd63b9844a8e671dc422542b18e6a0ac2362c7330561002e362800a8d7f1afc00546c78d8e002a365c6cb00153dce031917289630e342584f6b82d6435a0bac4e702e93d8603190e48cf3197c33c479986721e627a8c33921393c3628c909a81db04ec07645d38cc6174a0e6c16d03991a2e330868a834705ac0d141a182d606820c5c169031506260b48188830b05a40c2418782d2061a0cfc16b033d0d5e19c835686bb0ce41ae46778cbe19da33ac65f0ce919ce32f867286f30cec1bc423382de08ca208c33f0821060e0b4818282af04e40ab467b8cbe19ea762c2e7205d0d6619c835886ab0ce41aa4e9580e641f2690c521237d347e03991708e970c5c856471980ee41c2388c33921091ba602e80631d19069616282bf0519001636d80051ee6069402e91a88b9305ac09480c1033d0d862848333226e0d820cbc3392189017e5188655145e1abc50340059a42017c0028b171ec106468b48748800b3d4400281b1000a1b6c2e483a71ed60dec7a8850b00be47548588ec50f06038c3d48711000a142c0b186db00be019c1b48191024e065c0aa805b1d2917267a880051ec206c48ed80050a161b6c02f80671d2a016c89c8413084a3e1437487191ed609941cb90b123aa1e1476287ab20ee1d2c0a485c90006446a05ac0b500411ba602d8f0d000a142c0b181f70dd244aa38ccf0d000a142c0b186db0dca1c640cb47a5872e475238cc3970e323dac39d8d1f0f4a455c7c151398db6017c897c0671f030cec28e83789e1b1b6c00284dd09be3e0c68f8f6a9a43017c00286350c6e3d847c28f83084a148414082628b93017c07186db00761722372c50b02c6474c0cb419184ca1b6c1d38f6b06f600141b4836b032218d431b8f6122a63e120c8c0050a16099436d805f00ce04ac09480e302923b146fb91d50e92063c3d486e501863a540c880b283df08d407e41e983d20adc0f74d1f89fa10ba374c6db000a16d47c084f9085d017e68f8f0d1ea2476c02f8e948b9344cc2e4405f800a06c436d805f0a16058c3744d1f8db63d847868d211a3e04c476291298076040c8d25095807e0e9c0414f87810a02ba6fbc035069106966fb81a50c5e00147b086350c6e3e147c18f870502171c87850378aa2160a6fbcf0d22aa3dcc002838b1e1a06943178f73000a40dc7a881b123163e146fb84d909ba3e0c2e391290be537de7b98005036206943178509066637dc39d871922e6043c1b3875d0eee1e248978f86a06f06947b0862f0db644f48e48f848f4700fc1d645c9a28e3e0a0d2c0051ee60e2c0d285091a42347c0d890371d8a47547b58f610f461ea43c185330a6a44e48c68f8709b216c47c08f830cde0cb42a886470b061ad41ee83d90b911e8e0d2800503621e8c7868f730716058c284833322d540de36d81a5000a06c43d18f0d00ce3dcc284838b0076038c8c287a90f0614cc29a9139216246347c384d90b623e047b58f830cde154419c858501fe42548f447a3800a3dcc1c581a502621cdc8c58ec51ec2) (ReplayFast.packedGroup 6 0x9943c18e9b0a6a3a3c31791d68e3b16e42db8e971d323a6c903864b1d1d1b861bd83a9074e3a5c748850b036216e4895878520ca2d4425cc0db1c5d02ce00280b30e3a0174058837b09723c1420b83630eae1d6437091150ed63d3c1d580db1e9a39148ab80850062101404a820b015d3d3e058837b0e3a00140598f531eb63d3c31a86371eb23b1c7ab4f4f9e9e3d4a25cc37b00ce036c25c83ab1ea63d3c3178f4b0c6a3d647ad832d234112e6722805d1e9a455c01891b7068a12e489f4f4f80ba14242dc90e30eb242e43b58783080a47d429683c51eaa136426e8f5b0aa23d5c2de917c81671c7402e80b106f63d843af91e30a2207dc0cc8759222a02cc085871d00ba02c41bd8f610ebe478c28881f70eb24454057808523de40bc059471d81620dec002871d1e9e0ea41d38f5301b63d342dc91571c8a3e16202914916a13de627280850062075c761c09520de0d1a60cc4351831269621a8a2e8e3b0014058920d0e3a0eac7b4837b134a07dc02d920a8e3b07dc02d837b1eea446c82a90971f0a44b438e862f0e8a0c7c3c1853109ba3de47af8635054e0a94867825305023b0c09891d4a41b0dec1d483a701b6016c906850b036216e4896907d0e8a02143c1912b1c9148360fb805b1eda393c905c08500620f2c05786e722d241943708767068e025420284ad042a41f2904c4a102bd40be0a4902f0331481e28984ef0b76151a902c4ef0a8d3e1688d8f851ee9480e1e48686a403452420251ff87760f8a8fec31705a147ee23d8672a3f3094c32382a6a3ef1eec8c951f589b616cc29651ed89f20d728f0ce3d026238d28ccc773233146de1988085079646dc3a48344a36f45a435f80ad01be46da692cd251e1d23364668f08a3332d4471a51658c824782893c7832255433e02d908b1ef542b689685b9219d3e1689685b90e8a14da763c5c70c7245725e4c783101742e47b046e988f20f8a058c0b11f0a1ba40348f8310163a1c7638e92901700140588f850dd201a47c1880b0106008c01f80390a32068c0f8898f1d8e2f220c8c0af03220d12763c41717792f2602c8f691c963d7c0429165224602bc7bc86e709d241941a5498f9e163c2471e805d010a0f2c85680ae90171ba40348f831f0a02c4002898f00b2020c011803f007200ec40588cd179234960988ec6979314248718757170341941a448cd82623b02405c0591eea3da47258ec306622d441e5808501c21d243a691690d7e41b4466880b012a043410380aa96a300c4692498f80d23e0c041803f007246624a5c32f056a0a2a374cb51179245cc7498e8d01623a1c7c280051ec21d643b5894b01b638bc89386e9080a09940878219131e05645c05127878a0f2c8a88e9096a32f247c280b1000a2d4402e91271e0a252c06d8e45010a47b405691f1a22a1d6420b8362a3db021402e8333020e043446683630eae1d6436191150ed600c40578f4d041e44dc8a8512796a201740588f850a223d843af91e323e2449c08591eca3e716c420251f19ec21d6488a805d03ee02bc04291ef81b638f28f4c10701552d465e491731e9e07dc0588f0b00b200147c28f5f01b6392c0429165015e45a43b384050b623df4325854c934b036c725498f931e26940858b50931f043c086898e97933e140588bc91d0e3a3474b81b123d23a4c20b8a0e97933e14058800523d2036c8ea80591296446c8f78f531c8a142404285b921c61d6488a876b015a02bc202810d040e0f148ab83cd179229cc01f8f550ae60d628f7c059212e3d84893875f0216478c8f6c1f70331476e2028531078a476a8f4c06b1f01252e8f491e5141e04344a551e9941e043c4fd51e5893a0c540ab51a983ee06528b8d1a9015d45961e283cb1ed2454601f84f306b143be042907ca12f142c2888f74a0fb07dc84b4f85800a41f47c290ef22e60e14749507da0fa00fc838c06901053e16002907d016245948f28f8522a2036c8b88085070a13cc8f580591e9e07dc8f48f7b04ce41c28f5c5150c86152a8f4c5050a1e152c3218f7aa2cb00148b291e5a0fa477e01f911ca3b713641ac51d59e0a016c7858f0f0362422a8e9c5bf0a8947260b5851f0ea2008411680eca38b3d8c0d88f4aa37f12b41a351a9a22a002a8a6d14d06cd466671e8f0f1e163c24284805d006244fc692518d882e10647bd51498ed61d3283ed07d00d637dc8a445378f0614d629b84ad0a69462e20b8e3ca30b13e48ee517380d637da8b8c3851c9545ae24f8156a2cb0e147af5151870a3c2a0fcc3bd011504fe68d8d1d08d102c600280670526003c011803f007204fc0fc81270256052413280b122a238bc74883cb0dd2347c74746e98dd23a348768f610a221d643af876b23c610141078198a2a3017489391511d2a14640d181f101661b9c88a90650eb2438c256850d1ee2394c8afc3cb068d454602e8e451e9a455c04280ad215b1b9c88a90650eb21b8e371834681630a4c0078067024e052409581f9027e37dc01c803f004600147498e4b1ed202141e590ad0a32068c0f883450e9245a4058512f89de16ec2a450ad9d26392c04282651e9e3d7c02d81f7050202ac7bd91150a1e457a0fcc067027e37dc149803f20fa001209fc0050526003c01f803903f2008c09f8e971c5e3a441e58d250e9a1dac2dc8404827f019c149800f0256))) (q (q (ReplayFast.packedGroup 6 0x2c5c74041df9c7a3ed47ba901114e63df480683a71fea01ac1b08f8f007a37446e78183039e180475b8fdb234a077c2288e7a9c8b087486885349c7b29cc7be83a71eea40447248e451c793e1e226842a9efb29cc03583611f1e3dee01e80829eef0bbc8244f7594e601ac1b08f8f007a0ea40414ec3813e0f9a724ca7300d60d847c78287807a0a1a539c0db1c920d847c7803d1cf629cc0c482ef1d8529ce8028f7520220e2c2848a7306c23e3c01e850109fe3fd480a803122661d2485c810305263d12761ce49209240147ba9011071629cc1b08f8f007a41c47da8ec3036207dc4f44f75a00a3dd41c2900c9eeb3b0c80683611f1e00f427a8a73200a036c02e8e7b0a2615242d88e9b06b63fd2724ca73200a0d847c7803d01b2036c75b900d1cf601741c28e4920223d7e27a81869c9314242dc90e31d361d647fa876b226e1c42539d00514e601fc1b08f8f007a37446e783ad1e1213d47da81891fb629cc7fa837b06c23e3c850824f202a3bfc27480351c913b0e06c8eb694e70dec1b08f8f007a37446e78501075606240c3901105de142406c8eb700ba438c3ae878914e606c47ed91a51f6929ce1b08f8f0f5240548508fda93c31c3c3c2853086c3036480689e11e8a3d7c75b8ec302e229cc06d8e7b03d2074c7ba9005070a3ddc1d583609eef019c8ca4361886a10f480884e106c13dd61d3843b14e129ce539805b00ba3ed47bb900494e729cc7bd8f7520213dee1ce85b9222e101c80287670e8a44b47da8f77962e3f6a7bac03f214d278606d89e094e70dec1d383ab200a445c80849e19d8605c473d81e903a6278480691df020a40142168417070a29ca4f0ce7b03a605c40f481051d860e9c1d59005085a404420b81b713c13b0e7fa803709da036406d8eb7201a39ec1c881d3079602147614f718ea61b340bb4f5f836e06a48088fb51a3e3f6a722c37b074e0ea47fa9011201a06c47224f598a26474a785c4ed216a41748c04e819d023d12784c51909ea3a5e3a881a303121be40c34e878a020622740c1311dfd394e15f81ea801741b40054e518a02061a727c03d0305392e24a84269c93463c8c04e458a16035473d85b9032138f68068ff5036233b475b4e35806e479c0bb4ced8a1642b2228c031010a0f2c5a8906f01290fb628581b303290f9e1f3845107d9263e284838721c61d6485c876b0f06476a375c203033d19c607180b5220918061019084832345545a8410380c2469a059c5df09ad02c605880b303223a1c3008ca51946469409881031d0118060588e8e832302c405980690a3e1d4413e8e8e816302cc30080b107560ea41bd80050ce206440348519034607c406d86eb00ba263c8c58e3d18f231ec1b187570eb2419488a80af0262000c71a91331ca2391c3248253234a0c9c153498f80ba021401880af23e2263a375c05d0dd63a5c8d88362832319c400280b30c0201a406d8519034607c405883ab06f6347c74a8ced1c8e01740c84ced80ba39248908f708ce302cc30080b107560ea47b4806901b6392c01880050796021428c81a303e20dec0fe8f791eee16ec2a886711e1601647aa467189de01a406d83a91c960eac7b48d1d1a3614640d1875106260dec002828305a200c41e583450e9a3df48368671012a073c2c246eb882e3c22300c0b301620dec375805d19da44f406d86011f16393c286808521c61d6488a8f588c031bac02e80b106f614248718759222a33b405980691c8a1802081c03b02051806002805d06f614248718759222a036c89e85b90c02394c0428f59815e07c47b54e538c6a394a300c05d0a12438c85c87830eb61dc43ac9115227a01a429684af0a3e3dac3a881f104ca02bc0428e53231618027abc10b01590646042803103213d560428191879606427a7c3c50b053d36185832e9d3700c41e586e3880a1da43b3906521721b8a74cc4f91a4b0f841ae4ced8dd60174059806901620dec67680db1c9e021428f81a30ea207c405791150eb20d8c8ac84171f160a247874ced8dd602c402e80b300d20dec28490e30eb2445428f80db034607c405780851c8d2f8e1138258919b148c0d146eb800a3a644668f7520aa02cc06d8e4b010a02c41bd913d1ef618d428380690a3e3dac3a881f104ca09f47858059231a02bc37591690ee21e0c8e748cd8162020474c80b300d2149489e81a30b5a453c1398279162e02c41d3833b000a036c0b5837b1d360fbc2cf81fd0116008409d8be31e9a00144668d2497c700142298c7b1a6633b468c9081079610645f14f4d82060b42466c8cd23321d343b584050796478274dc5b91eda393c01885b10b72435c6938d231c9e15440fe8f8d05a20f2c74d4e999ebe02cc8a780690a4a068c18980b1074e0cec0b5837b000a020406d8e991a4e348c7b68e4f00620f2c7bc8f8907de07f42d285ad0b3e022c010822d05a23e3474dc32b0ce21ae425090830806160c3b484d920ca0d1a74cc0b106f600142dc8f5d22a63e147234e979e12392402c8f868397072c26b4e93a0ae14d2748c4190c013a363c2852c9c8b09f48e5819e9c5f42e4893471d88ba119c1fb46e1893a055a25ccb5107964802059c0b31d1a001405886e11d260dec38e8e2f1d2e0eac25c8e90983310f460c44b99ec21d643b58405079612e2717c37b0e3a06c47b090ed2172) (ReplayFast.packedGroup 6 0x11a2930c16d02d6081292fc471224d497608c811f0041496e242865d08e21cca92cc339067a0f8a92bc56f0ac6135a92ac5e30bd6135a929c4c7097617ca80bc303202d49463dc923aa49f3f9c71083831ff5485e32d9216a49b13fc0c5524b8636492630584970d15491e2ba83e2a42f485c335523788f648da922c5230341490e20680eca4830dd42f8523f85da419a91ecd211f060a3291dc309091a1a0a91cc3c10115477e07791dea46f1aac833513b898e44ea91ac4730cd51ce632e85fd044a1ce4340523384fa01cc83b41538d0240940a9523180e6067a917c4fb030948b6306868aa4571b1439582688477089411d5017890a405a3bec4730ef90abe15781d1047548a635192278bce19da912c3c10172022a883c19b220d488e2b9856709ad47c624491f0a4430bf4340521f8aa213dc2c1521188f60bcc2498691062e419c345856b2421482e179920aa43b026c04b8020a43711641f4521989f20d6a90bc7350f6940be246902e8e770bcc351847b0ced0f4639d83d0a42b1cb4380520b88f6482a909c51f0341484628d90a2a41f1ee4341520d833602f4102520b8d4e475a8f8c5fb0d0147be0f291e789f606228f0c2e708ee155c33551df8baa0972135c18f04d5476e077825e9feb12fc7fa51d78aee419a8eac579013e07aa8cdc2530b19463e03a9076a2e70c1c184896ca2db0c24340913fa04a054289bc08d02e20792893c0f5028942b61309097858a079a837c2bf03cd0f5622383d4a0ab17fc340502f8606405e2fe8680a02314640d046ed8dda04da39dc73b0f69403627f81848ddb1bcc376500583ca071c2c14ff5899a160a7edc04703053ed608285f9051d3e3e27a81849efb13b42284f7589ea3d1601e81869dff0ea48b94eb789e6466a0efc4f103bd38ae86a84509ba312b40ca473780de1baa072c02921aa472a043c0e507ea021a300c50b09c209562dc8530810f021c80241df8a2616fc3228546810f03940f78fb50a22425c0ef8e2b010e3e3c014825486cb124c345408781ca077c715808707ea3df2043c0e5010e0fd4802408783be38ac0438eff004e03940f78fb50a2209567ba90ca810f021c8088047224e3f6a043cfdb01ca07bc7da851103be38ac7ba8087049e45b477f408781ca1cdc7a280871dfe42b47a280e503de3ed428881df1c5601547ba825503120d94889425583be38ac013918f1ba1021e300816901ca011c07182550312060c260802121d2021c0f5473783be38ac07281ef1f6a01547ba812f1dfe011c39b460183be38ac07281ef1f6a01547ba800d00e201b48028f450c0240441c78fdb20aa1cde0c484d90e6e18bc153832d202d1806072806d1e8a003427a9055031107be037860081cb077c71580e51f6a40bc0f781ab226e011c7c741efa0de077c7158eb700a240347fa802b00fa1b543a280e51f6a46a47ed906f03be38ac75b8051201a3fd4015807d0dae1c3c81780e51f6a12b42859011211a07bc7c7506fa01a41bc7fa500da05e01248069137a05e03947da81df1c5606ac0d98f8f1fb6449c808500da01a44dc89f902f0092077c7158eb700a201f409980291e8a3f6c8ab8f8ea27f03947da81df1c563adc36a8745227e1e9c808513f8daa42e4817804901ca3ed4279900d226e3d8489f9004a31b1c3c0f7518b804e0e648c0509989ea430280ac71706f64632072c0e520223f6c68f9014a11b011c89350159e8a077c0998e2a83df07bc0bb4e3589da38d274bc04301b9172e2e582329d0314040258e969cf7068c37c87509ba3136428091811fe9039628f80e504023f6a072c1df1c560394740420180e64262072d18b03be38ac0dd8eb70a3e01446e88dcf01ca01cc07181a30ea208040fe828305a209547c7802909c239ec03e86d70e1e38d40bb8ff5046a423212ac04704aa43e2072d18b03be38ac75b80511e8a039407e901509ba077c71581bb046a476c36b870f23ae05dc8ea51d783be475c71551db83be38ac03e91d78052475682a8f8e81cb03941298fda81cb3adc12b8f8f1cf6039407f4e7b83be38ac0dd8041009239ec7fa91cb07361c34892919884af011c27f82570311039628f8dd11b9e005c07281a30ea208040fe828f05a2094c19382a70c8e405a8e9c04506ad473e27e835ca397138422851b78e4208728d8c509071e00a42709100a34f15540e65199804a014403e51958a02012c1ad518da24a01f2880d10100f9462e0ef8e2b074240328bec3c5068d42b60ef8e2b025e42b28abc0e31f154556024902ca2a713ac228513f874a0d6a89bc1df073e38aa84bc1df212e38aa837c1df20de38aa893c4f52243093c0c4511b89e219142a250ef89da0d1a876c4ed22bd4346113828e9e170dec78550cf90161b52856c1551e8940be8568efe9eeb3dd4817901103be38ac0d781b51f6a3f6c7c78d1f008e3a067408f44a15b077c09a8e2a9efb3df48025097873e4032837c395201941560ef8e2b025e3f6c1278efea05f077c0dd8e2a9f17093c07c4f898a4a068a7bac1df1c563dd40da8f8e9efb0e248064f7583be38ac7ed8f75035e3ed27bac1df1c5606ec80884f51a3e06247a2824f1d0304bc77f46df8d7e1b7c04a4e498ed6101271ec34720ae14c2539c05b21dd114601781d321690d8627f818883bf3f6c53983611f1e077c71e8fb5049e)) (q (ReplayFast.packedGroup 6 0x31cc64cc04921f11d1e29a85b91919002627c8009027a04ec84481bb0e8e44943c485350b7200123a3c025027604e403e813300aa344c675926d1a1d002601281bb03a6472c072870b0e1e00248368785012a14d41e285b10aa2161a375c1bb02ea04ec09e86370c6a33148448c9d0e8e32646b88d2d01ca01540288d51197e09fc3754c9d8376326c69880e500ae01446d583f519811d1e09e813b21120ce40dd8747193a34d40728055253133166c78d970e8e364a080c175020218dc31a8d0703763312683cc6318d61d1c6334cc582ea040431a86370c5e00ac8cf8cc50e92419485c8785246644ac2dc929d1a0e369c21c88d29b4f4a546d3529d80aa01f2919c175020218d431b850924654a5622e84631b5636b46a086850b8e1ec2919c17525264a528cfc02b09be44e689c86d691a7015c1b34101820206ec8cf86d7224a41943c4853511a642c28cfc1010376137c66290650f0a14d48589287221616e42858d651a0e32246d58d41233209fc39b8cae9a0f32348cc83f5196533160dd802b0ee644cc6628c8116a23592662c07d198a01546a8919f1995331609c807d0266015c662923301fa094c6834cc599ae2c5c662529b8276011c07d410189be30ec6258031020206dc0d88c43188e4a6c3b991331882095c631529ba312319c28390650f0a470429641018202141c2858c672312311a080c03109be04ec29987a50f0a3104832870f22663df46318c4304a6011c08051c18b72315a469c50b0a12141c26f85270b6216e44698c57005645dc1a383c51b7213dc94c91c11bb54a6627b85c70e8e356494bc55121b94a566d58dad0e8e369a469c33b252a234c6298dab1b5a45dc31c8da6a52b0ce419d83b2a50f141c31a8532a4ff05ec0f251ab96a21d343b583cb07261012414c3ab06b50fae262858a830b11741fb4175830a0ae416581eb02ea49fc6c591ab18be00f4414845508ce0fac64a8db5079629ea8d5c18502ea49fc6c58023192a4a1c694804723554a1e0da8f7d0e1a417c94390ed1b694a1e1ca8db4a4ff00fc62f8049235704d4671418582ea0ae416581eb030a4a1c22a803f08ce0fac93f803f03ae46aa943c2b9059607ac0ba8185250e49fa948c08501294a1e0eb82b9059607ac233845507d2315c1e68a7aa4ff119c22a8c3b007e00f41f58829235749dc53d4185a50e0614644807b252506169438175004644046488513030a46ac1c48c8ca357008c02b807d0dae419438791ab18f2139c94851ab804604ec09e9089190a139493b8346830b32440ba801100260ae416581eb035e06d463e8c7924fe32040d1875109ea0614266829923554a4641490b518f1440602b85b509b606ec1c7850922014a1e03d928725220f346cd929387ea0372948c46708aa0fa415c82cb03d6075c53d528d87420fd46cf528788ce11541f4928703ae01ec0ba82b9059607ac1af928d25220e241da8a6ea523015c1af807b027604f46d885b5037646c41c7800514de42241d8528d80ae0f3493b8db1009616d40dd91b100094a1e0ba9287036a139c228870b20da075c011928d012a0024715807b01ba0fd4947c38d073e366a946c1b509ce008c1e69277251a0dec1d28e2b00ae366a946c3c51ea14a2e07a8ccea513434c03e5287a50e075c03d82b9059607ac94492751a6a16fc4f285b700094a260eb82b9059607ac233813b08aa04f484483eb251206bc69e83cf14f54a2693b89dc9ef30f3c7bc528783de01ec06e527f858e118c63c8c91190213d428c918909ae49a42e9527d84fa444a937c13b027204bc6898ceb24db09f40924cc78092331a935cc73025e31da41ac519034520a6414926b192920a60e981d71a5105d615c82cb03d649ec16082b9059607ac9368175040a49bc233813b08aa04f493f81d724fa20a4010833907d620d41e792859a7a07dc655527f98fa31bc63c81f703aa20a293ed26f03ae0ae416581eb24de1ff4936846708aa49fc1f4927ca5071174940c33b07ed49ee09d813d24f505d693782b9059607ac936846708aa0fa40ba927d24ff31f40d481b118f23d7c648527d827604f40eb883524ee0f348448d45035200120bac3f5027604f493e81d7106a49dc1e68339211235146cd8021000a144403184c302ea0d6438390fd86f643f293ec13b027a49f463c81d5106a49dc19c87fd004149f609d813d02d2422401092771021436e86d807ca4f7061c0b484c1004149e617d8320906b04ec09e8833106a008293bd277079a0f246425277991a0f3c6c15275a4ea06a40da8c46a4eb343c0d78c42a4e349c40db81b11a1d49c669181a91a9149be15c82cb03d649b409d813d192a3534937802102d234a40e981a90ff949be15c82cb03d63254233845506720fac6c5927124de34a2938c4c1030d49b6233813b08aa04f40b58021067213041f5926d192a49c40c38d28a4e7142486552718672362c937c1d3106a0f2c6da526d88aa119c19c83eb24de49b24f0c1b713c21dfa937c45508ce0ce41f581d5106a49bc64283c9191949be19c926ea4db130419c926d03ae20d4937c3cf079a360a936c18718f120a609d813d1052209c010526b83aa31e2740c52500ee3a02934c2510309499e04981468acb15942b884d6a4cb0cfc19d8428a4c711bc821866a8e830bdc13483210e5a1d022a9c6650aa6) (q (ReplayFast.packedGroup 6 0x32dc0fb8d489877343c0fb8ca293b3119c22e84ef22ce42dc21783f690b731bc16082cb040a30ec15c8ceb03ca002442d84c3104e074c0498d1b10ae10bc85b485b998e31bc16082cb040a0ae467581e5001205d423384551ab20f9442d916724e227640e98d170726348a6acc13b027a0ce401f802090b7331c16082cb040a30ec15c8ceb03ca00240ba84670276115409e83e510b600846ac916724e1356604089e898df0b2c61d82b919d60794663800902ea119c09d8455027a322463e8c6f18f20cec0d48f0d004200fc1f28c851ab2459c6768c909e1b0b04165820519d631e463e81a918de38ae0fb88009b2f1a3433b4d5988ce11541f28c8522ce0e4c6484d3183a6345a0c2c46706be0612675c00908ce04ec22e813d02d200f4010833b07ee335e06c800890b70cec0048c891afe0f2c06c833b1a820b2c1608205195e07dc42d4cc7801204ec09e8c3b1b360cec6638169007a0082663cd45191a002416582b90582079400281d3035203641028cb318c707dc4ec4c3b86be002441dc46708ba03641fb47ff827604f43fe87ff0041040606c82048013002462b92931b36318c233845d07ee040465481ef1a8904069498009251e315a004c17500124a4c7158467059604ec15c845d027a04041e2883b18c60fdc8b381e52112365c0f78c3b079635fc69e8ca9835e460a61dcc8918fa144461d4c63827604f48cf9089236930ee86581af036a31f463c8c81211a347c935483b82020f1400492931c5605d4165813b057204f461d83cb189e42240f29166820305d400492931c5613bc233813b08ba115409e81011876314c41d8c4321120f94627803106fa15442dd858307ee31ac3378c6309d20d1c3a490b91ec207bc6234a7d818a037241dc10105720b2c0b881e51876074c0ba8009252638ac277813b027a16ec2899167216e0ce42a4834f106e0082080d293251e00249498e2b027604f40808c8900ae20ec0d781b518fa31e48448f0d236a32142d886e29077015c09d813d107631e484491b5190a27ce03e86d720ca458c1a3483b80ae05d427782cb057205c401481e500fa1b5c36a9065217243bc64285510b76459c2c291cb1ec231f2080d0ed107606d415c82cb02e2079409d813d0ffa27743ff89db020242da41dd0ed00124a4c715817508ce0b2c09d82b908ba1154231813d13e6079409f8ca924ea46c40b58d1f231233ac2188d31083e20ec53e926f0042331c85b4ca980ae0094277807d0daa15442dd916721724aa24f9d0ed00124a4c71584670276115409e908907ca32a409e813b02d235644ee88110042011c0bd8cd701ea27ca6acc1af254a3502654c02500124a4c715817500ae32a43af86dd00fa06bc6ac4cc5998a32aa6acc46708ba0fdc90381ef1a72192c6ac4ca9a1da00249498ca91c5533160f78d3c9953015c09e813b21120094654929b198a3d8487191bf1a7933168468057027a04ec8448d1f1e1a16c474d8cc519a54a6e02b874d0ed64a6a786c3af1e194a6e201843506c532a602b8025254206bc69c929b0e9a41b494881ef19514a6e09e813b2112357409c8347095a234c94d8413199e049c0978cf2a54304f409d90891aba01f495086d6a1db05d400492931c56074c95186d5217243b4233845d08aa118c09f8d1300ae4a9c68f918919d61e4469852a98b0a42dc8e592a79ec2343a8e5c3390a2604ec15c8455058e118c09e816b21ba00841a791cb0a8943b60e784670276115409e908921d94a8e00492931c564a8c02b805500a6350467d8d1f1ac14a8e0e9802500124a4c715807d035e4a8c6a08d1b254b358468f908d19f604bc66b52a3842a06bc0e98009252638ac0ba813b027a10143b390b921c6141495183392112343c9368d12a547073c00492931c5605d4233845521db0f948b34e2b88ce04ec22a813d0272324462d8db11b3e00941c4805721da38ac0e98d2302d242241f283b11b0e231c010804719be4a8436b807d035e04bc6a491c11ad14a8683283449c57324462d8db11b3e43b41c484670276115409e8e2b1a4605a484483e5076229bc4638021008e05ec66f80f5163538ae02b8389004a38aa876c0570712009409d813d0796361c8448d231c5706d48b18e2a9b4f0e548768da6a53f13bc19d855121ba16ec292846708aa0b1c231914f1d6e481c30383e50ba6177c2c1526d82d649b294ec399073e360a94cc1e50b1146368c686d6a2db12348b65295818a41ea936c4ef058e118c2a8920709ae192432185d2a46713bc2a451cb8bbe174c31f8676999704d466550eda0ba43b28e0d27d1a0146d6012802b190941ce8398584a36306d4689519f8052009463c4da7836a3df26cbc399071a35fa696cd2d07360e846c14d2d98ae0e4c627400980120e8c1ce8c569a0f35fc65f8d1699ef49cc6bf4cc5825e33da266c4cd0b1532fe02b91b0993b021402e91b48dd706dc8e54101869e0082004c175059604ec15c813d0202002461d8c4f09f242240f28c43036e472c38787850aa21bac31b8c6318d619bc3a3c5bd0b091bae09e813b2112310c0db91c10a6900260dd86eb001232143a385350b72360a3a3c02503761e24892807d0266015c02a8d5d19ee35fc58b8d3c801306ec0ba82cb02760ae409e908903ca002463c84e100521d1c3c2870f02ee08d4099813518ee) (ReplayFast.packedGroup 6 0x324463b8c7d19360e3c3c94c6b8012003463587ff804a1ffc6404c6b8012310c62f806f011e16f46d68c9518d632a46a44cdf997631bc8514cbb88ba0b0416384630ba619bc3454c958a120e3c0c990ca98df154434285bd0b5d31ae1c48db098bf1c74621c07b001230e603880dc959f41843354193811e2b3c4a6819313b2316c25b81b718852b3e4a68acf0a3e30e410081bb036a340469184fb096e00240068189049e04bc66f4c39837635a24a6c94d18de12de02184b6929b064c93a8519129a312c42d8c6a929b064c93a81b52362146469a885b89de192c42d46d9929a1b6462d49e98c3e0a52364c6c9237525364a68d490356348a4a6c1b30372343a36ccc47035a310a25bc4fb03c6061a16bc643235d064e0c9822181b600220c9c46708ba01944f44111807603ea072c2990249023e6da80e5011e036c64a40e598be0e7c6b6813d011e325425b80450596044415c81e701460f1469481b501ca32ec0288029067230e403e86d70daa1b6438787450e421dac4a68da319c610246828d4d235207dc2568193044208740bb822505ae0bdc0e8873108e21bc40a34d05827604f40b580770041338e25b85b10b72370c6e9864b226925360888d29005206d40728cbb00a201f436a90b92116432c1b18d4d0a1a104c6e78dd304fe459225bc1111a52362c276803708aa119c1f180e51976023c64a813d129a317c1ca8051096e01f40ba86d7039e419405180412316338a4a6c2cb057204f401c81e7014512de08881b51a5105d627680370227435485a4111811e325409d813d02d2010c0888d4d022605d484480211b160cec6d184b701aa317c0158ca8896f023c64a813d0086119c09d817502d24a0c010417582ea119c22e83f700ca317c0888d4d02ea368c08981af219e013c03e8027228a338a199c0a507ed05d603a8d0500d604cc62f411382260e7c62f411382260dec0478c95008601ac6d1838706fa370c6c58f5f013e4542089c08f192a010c0b4813b027a4224010833b1b160df46d1411188ce1174088806f096d04460478c95008605a4233813b08ba04f4010833b07ee039604780d71929023e0468111197603940478db881cb03946ac8c5f08ce115404683e906f60e543888d8a811f356462f81af1ab2317c0888cbb011a05d4012805500fa1b5485c87450dae058c2338455011a0fa409c807100da368c68283330a223dcc1b381150226253404786c281cb356462f8d291b4e370c1d081b91b7a353402a80e49b7b044465d808d00de05d26d3c111197602346d38db99a9a01bc0044da79a52369c6c58dbd1ab2317c0d58db89b7b119c22a808d07d20dec7a84db99ab2317c02a84f3004a119c22a808d07d201f436a90b91b720d6400681749b730e947b08da29b4f356462f8d7f804a369a6acc111197602346ac411188ce02340888c5f08ba02941fb806b02e904460528467011a11740888009096f01dc1fb41119a9a06bc046811108ce11541f4837b07420e546e18f511b15044604280511a9a12dc682802523321b540fb8110896f35340128051096e0e7c8cc86d70daa419485c8f611b4636e43a2916104ca35fa6dcc4ad0a16143c6e18dcf1a420e948af8d8a9aff1b5485c813b02723d846d18075024912de0d78d4c8223058c8b48745032a064c05584b702221afa6b2c48d02a1356603281749a630e249464d1ba2920d1a67ec04724f533ae26d81b30a61331e296905716a1331623b82e70cd532768148320990b01dc7c44c6f88ce11740048c6f13d2037263cc387222d31be05f8008959f06bc0dd8d4893d301ac1fb49e5891a40bc81290aa93b300244ec80bf1879276605280dc9023182c21347ff8276009c8cf8f8b18e512e602d907c843f2b3c4f48215148900260ba87ff043e00246428db0801300243ff816b043e147c0ba813b08ba118c09e8751097213ec01e818900420cec6cd8d652312080485082991b7a33f42188db9083e18c45fb44b9843e0b2c15c81e518de00140db89de843f00243ff816b1ab233ac4ec821f070e0e4c6bf421f93b233ac3ff851f034607c463c800902d635640c6821f1afe33142848c9c843f04f409d87ff02d612e401084c113b233ac2dc851f034607c43a881ef18f2119c22a80091ab20f940ba82b908ba0b04231813907962d4447688110e9a16f40db87210ed61024250815f063e0cbc10f918904020a5c0e78431031602c225ccceb0b7205d43ff800902d635646428c7905960ae401e81e50971276667585b902ea1ffc004816b1ab2147c64281a318f20b2c09d82b9027a0cec010803d03ca279425cc4b9007a2764663808113b527962dc83930b3e276466389e499d705d43ff846708aa00240b58d5907ca32140f78c79059604ec15c813d1b0e0f2c38e833b004200f40f28d2303a629ea642c1ef08ce11746424c798ffe05d4233845d03de31e46488c85a53e0fda63cc7ff03de00240b584670276117409e8c79007a33aa63cc16b1ab232141c985b908ce04ec22e813d18f233ae940802098f331e40db816b1ab2321401d8c731902462464d8507228d335e37591b70e15331e6c381b71a2d31be64681d3000927666988c8490b717042a347ff99ae0ae41658ceb03ca331c004817518de216c4ec92711876074c68d86eb0e1a417c3ff8b5125091ffe01f87fe9a37))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc676912d189e1c541f087210146073c10e41a798ae316c1ce85b913b200340228041189e0edc6208ced1896311c5e091470a0e319c2cf827f034d1e4e09f88030f251ffe27687fe8f4f13b401b87a69007200c03582209077027c2c14803907604fc5c089d88fff00dc62f47a7a26608dc7b8479381ae276236ac03709da42d21a4c13b027a20044018020827f1b549478349027e023c16582c1067634143c98c3900111e4e36a837b011e1d5494e46d58daa2e043d346d58f4e035c19d83491a0a1b5402a8051194d1b56160833b069234141658205027a04ec62180210f4e04fc047917f03261b546558e2b1a791b560b4813f011e45fc19d83491a0a064c015807d0dae1b5483287450f261ffc1e290ef068e30ec6e847ff83260d2419d8d0502d20b041658205027a028c0e78175187620023c9c13d1a1e1ffc3c98174988704fc047833b0692341416582c1187301c410285458032145c19d84ef0aa216ec2d784d706da31ac2a247ff9a1e34f4014928921dd1e9e62180090ffe006400d808f027e13bc2a885bb0a26160c3d384d68fff002403d87ff1872002409f8c6f011d1ffe85b8009009e31cc09f8193011e0e94644802500fa1b543a285130e3a01bc0368d4119f636b43ff91751b5531ce09f8c77004a009c63e919f18e642346404c7798ee31f61af8b808f4f1e9c2a882b908aa32ec34290a298ef00241af871d00da01bc02b819300fa1b5485c805719520d8c20b8cee98df006400d84ef0aa216ec28984d70a8a1e9c635c45d05820b1c23186030d16446c2e947a788ce11743d385ae98bf0d1c82e90b49703119c22e89f381ae0fda3ffc46708ba31bc3d3c0d107ed1e4e1e28c768143145c006800905960b0405083f504091b6e06b80088c0303141024349801a00240228349011e04fc277807b075e16ec28985488143004400984ef057211542a885bb09ae16bc66f8583014216121a4c1350691161e28b801324da023a1a4c13f001a002404780410a2e333c42d8ce6831703d40a0413f80f6023c3c9813f06f61d54696813f0f26023c1bd87551b0e0e546d8413f832604fc2c38d490316367c1a485110ffd0d2609f85871a9201543c9808f069212dc691418b827e161c6a480550f26062c6c3802b0326023c09e8601001a01c41a48cb700fa348c36b86d503c641943a280a323520f148df4601867604fc3c9813b027a1804691868782d2010c01046018f26161c09f8d49032601540c58d87005601f436b906509da46022c3c13f0f2604e4300833b1a0a161c6b480532381161e09f87930316361c300833b1a0a010c69184ed0b0d18060c58d870056064c047813d1b3e015c3008d2303c6010c05183c513e518060c58d8709da015c2c3c02b032644e403e43498316361c276802b032604f403e81750dae073c832917d0145062e04784f9008a349209fc79300f6023c09e818b027e008c015802918d6028c0f186da827f062c09f87930692161c19d8d05008a360a2c3cd4500aa064c1fa8cb321b61e9a1a4c193027e137c0c5913900fa0fd40288cb2831704fc3c9818b0b0e18041fa85b9008a010c020833b0326023c1a48d1719a632ac270805100fa1b5c892870f0f1205dc29882370a0e363c3438d92869316e40c9834902721d4c83286dd0f0a01f4895805100a6141c6508cc10512444a343c5510b8e13dc86e46018f26161c020818b0326180403e8055199518063c9858700860114008818b027e064c89287890d0e180489287890dae419419d8193011e34f42dc85510a3a44cc8958d510a0e13dc6aa85c709ad18060c991250f121802343cd171a1e137c2dc850b0a61161e0c5813f06761e4c0c9808f027604f46828587078a0f845c08c7d00fa1b5c36a90650e8a1a1c68b8d3d02d21e9c010807118bd31f609d813d009e015401081691a1d2e063c9818b0b0e04fc19d8d0503262e0404783e1078a064c36b912520ca1e2434386011a79161e09f833b1a0a062c3c98193027a028c0e785870efe1c348928b8180fa015402880d7194d161e047813d0146078c19d8d050326343c2dc80550a1601f436a91250e8a1e243d3912b0b0d062e3c9808f004600ac0148e990315161e1fa8c5e831712dc68b413f8f26064c047813f004600ac0148027170216e42c383e11a0e334c27d81e30316093c6ae4587827a161a5c0c08f027a31ac2c3c0a303c647b468b413f827e31f46cd413f8b0e064c09f86d700fa015c02880d7195d04fe0c9808f08ce117422a8463027a41943878c8d17021a1c1e280a3039e078c3bf8c7d027d323674c808e9703064c67b4587811e154404d809d0086010402281930272161c36b807d00ae01540298d4119f649f46b045878326023c3878b8119a6341c68b85b109c205dc2c3823709ee363a63ec19324e531de0e780a298d70f846c14c5f827a32ac65183e103c6028a3ffc02321951e4e0048c5f00de310c63b87931b3e32446a4802519511e4e6218c5f18ee0024027800d03261e4c38b91250ffe01f23c9c1931886317c6358c7718fa023c2a8800900da01bc027801900360ae422a8c950a12432c87191b5004a1d6427c8c8d0f261dac2dc851b18de428c7a78404992b064c6218c5f18fa023c004806d00de350467d910f1b56146c6378dac98fb02f40044c779a6236c41c78d9a8f27) (ReplayFast.packedGroup 6 0xc246b245378e8a0dec29b5283807e0f9a83ed07d177d4a062638546a0530c848149060a4fb157c5f351db8baa476a1ebc34107ad49ee27a84f104bd49ce1b4903b892a40ea938c10f021626ea883c11d220d49be27b85849a5b34b43415239839248e2936d21504d144fe91d8309091a44fa935c2270bd2178468751798cca45e2934c5a50b56135a933c11d022e0082931c0d318be49169168073040948de12e923584b6011c8574d618cc63582916c205234f147c3a84d9785e2179c6cb40898112469a786c47d0cf215a4786521b95f210e45765207881a11a2845c315211547b63d6866a9d37123418490270f723a6a8f2c3172459477e12c84ff04b9476618a828ca3a301d40954d29844e34a28e5c7850a5d1bbe12d84fb1b1d04de38086ef026d47063e0868081cf039c07d51bf803a03ea8dbd1f10f821c0c62351b585fe1ee433f51b18932055a8d7c60d051d46a62a18656a33f40c476251998a4218928c5c2ff060e2dd28c2c3110d3a0cba8c1c305060e272a820d041064145d62d09174a2ff01940348204848f0b1412381e69e1b197c61d849f0a363c32837d06f065d45f632f82ef1a82079c22a82510cf545261778241229145de0828c5ea2370bbc0bd911aa2eb169c92a516f85de17ac2be8674a2d714642a35165837606bc7cb516385ce40ca8b0c40b0c0a17846c9510d86121234886923aa2bf0e0470d50ef861243ba714ce05036238a28a8c22705154536813906090a70b9c23b8852a29704c46f5514983ba0b428a3d0532065450e0338124a1e70b140f2426fa1e609ba89cc0fb04b144d628a86248f27169c3c9512d89160c24635811522191bb617386ed2065449e113860d0519446e01c81e4a22f481c1d650ef8386081405290251ac943b60be8b80a1b701a446650d580d21d42867c37b0a654096812923aa16f183461d509f891233ba84bc3192069422e3098121051d4226085826ca0fb10fc5ff5061891a42aa82ac473079a19aa81dd0c508511c669228719033e01cc216502f85ee0c826c3c0ef1b0d09be08785ff04dd1cde24f831d0e6d3ed616d86689f1715dc3508c389f13146c3164f838a860ed27b8c57903d11a1e2c786869ea30dac1d74f4f86d20eba786d03d21453ade2ba86789a5b34b43e14e9b98e63ed40a74e9982de362a728c3cf1f713936226921a9c6b19940e382d09c5f0bbc0be85e904b538ae3068da2819f1bf433640b5819e02d26e9c4770cd537463d7866a81a303448e84dcf827608a481a40cd88ee0b9c6e78144818f03340634dcfa0a63b126e1c5c50c621b226dec5ed04b536e603981a29b6b17b412e4dad85f632746234daba05205426d3c2f905f625ca122c2ef058a09140f247378e6e067c03981569b47126c34540c7818e00826cfcb65021a264a6c9c22b0ba51b263648ca69b1f096c12e8047030d29fe2ad8a7e9b1708a40104d878baa0982698c61d1a6135b618d86610c3a185c0e5d04b03960b426b4c0431ebd358611582d09abb0ce419d83ac83db07b41304d5985a2412c0e384d69a830bbc6a04d5582fa07a26a8c01d025535360e182ef014240ec0f24d49811207326a2c17b03d135060f38d3d84820b4269ac5a909ad34c630b84d69a5b1b441904d29862a0b42692c1150916053a691c5592469345e04691dc9a1f135c683819d051907b616281ec9a0f181c30884d68b2316442cb84d69a0b070c0f3459986d210b22c9c5930b32135a680c37d1d3509c61c0827099d7142c6754cfb85b6498a67bc38d22dd0abe16e82ae83230e4c0c84ced872633b2677c3070d05314e1dd8c52830b13740c24ce785be449a65fc1b9197d338e0368e4c99bf00d48c04cd380b646a2665c2e318f931ce2468c7298d70c0c6354cc18922312a61cc2f11871276617389d8996f11e48ee4cb3806e43ba657c4ff24d132ae28b8eb699530e648bb4ca7806a44ca651c067220932860d8912c8f2301843c84c5f893a317a2a2c4fd0a89326e19d8d04992b012c7284c9185da48da646c3ab22a1322603b8f82990311b41fe84a498fb11d49334c7788ea0c84820926698e70c243404c6f85ce11dc37987af028a477c7624c6b89124152633c493062e1a2a62fc31901a6055a629d18507c9313e09091e4989711e42554c47891604340a74c438cba427a620c0a502a130f61dd847d0b020fa261dc49f063a1a2a61cc5e70ce92e06177909704b5276623b814690a7051c37d87b70cd5200e2c086788f27168426b47158da60542304c60922951a1e18e849f0d1616548a543dd863a45aa1ecc3d907ba11a2156c4f7252d09c6284802b09be09c48858439229a4602138c02b228509be13882ad04dd0fb602a83ec8b0f1c3c71a454580920d721f0c4f3085d069e09d813d0d0d061628386310a6504fe8ec81948143023c165813b058204f409f880313b21e4c61e8c57034e0614629833b22fe313c1c883e1188e08140fb80a10b0e214c2a280208b0f04fc401818518a6069c04782c10f260b2c1f08205187a311c0fb80a1067604ec09e885d06da00821f0c13f1006069c0c28c53067634142c38c4a830b1e4c0c241a7900604fc62b8793187a27640c9808f18b616e41ce81a718a60ed402e85090eaa438c7178c4e834f04fc4018c5718b60e742dc8793187a27640c9808f027a0cec0d38d05188e)) (q (ReplayFast.packedGroup 6 0xcbc07b820503ce0a8c8a7857d252e1eec9864569831605644c99315185a1c6c09b800b10064d3c3789027188e2d9424a82eb0ad1002e175800b112e0c340e1913720a24aa244bc20f01e625ca005c1cf112e226c4c98b730016414455b4c2d826e1c6c0c58159185a0854079895e985b08545304c2b841e2a6e10a8a4a826f062c0ac813705d627fc112895105be03d483086ff204e1bcc11e9033147104de0c5871b13fe08940ac8951262a0b7c32e8a9b265204dc18680c525be0bb411e471b8316056438d42b182e6070411282b09537278c10589ec8e3730a451a89c501e62dba0c5c18b164d14a61078aae84e7325491785f707cd062e601830b0316197c176832f037a05645fe88030a52206c139820f0e3509ce06282729037115497081928e37200c0ac8973047e2b5a294ca3b12a2287411fc309091a11d46738223a41e1bc20decbfd14460854543418b97fa062c1758159037a28ec10a8a9e837b04dc9a2821524a24aaa0c5cbfd06164bc41118159047e206c6168a9b02e2416497480c520a243bc6159251031a14a4378871b037a062c03d907f811a037282cc48d19de1ef437992ea9537083c97481c303ca494404686f10315206e16f89c9257a03d48a3423f839e28ec4a8881b102e28e4005905113d9088e9788bfd026e085454e907f255e2a6a09bc2df13c628e407a934a81ef0bb432f8171266e010c07b92ff001a0774111800905a103de17680f505be19d491f85d508d6416411f40f3844a03d40548095035604da054c22505be03d483092a304710256184810b24d9002e16f923b0f7a1f0437987af0e0627648198d231aca021407b80f3012a02a40054dd385ce1bcc3d789d91ba60234980509da13a1bfa9a3c22521121ca411e52b1865e0bac9a392b125a7082c969467999de41346914569891a2adc67787bd0f821bcc381934f1aca19e405285f10ad214742d7423d8de21c8c11e534f96ae4d3623a8ce6847b0b7c07a8ce7047a11ac2ea8676a4db49b483041fba04e1ca4398814b03f609a2954d2a913254d2e81990530eed4d26826866aa55741fc955534795f6082c54e534592be27249a1c477251e1dda9a0c225262509ce0e182d104e60812839c9f720e6278a938caaf12e62adc1368aec9b3f49c46cf454f89de153a99fc4ff0bdd4cf660085d7164d4cee27f85f4a673377c09a8e38a66f0d840c484fb0ce94cd60c48017097e08ca999cecb1db206b475f533187ea0eb2997c16f003e006409382948bcb15f42f286749e1b04e4330904b1e194cb617690c109e213bc33a426d844a0c04136532b842a254296ac10b25a94ca64a8810b13fd4c9e0d68e20a64b28d40b98a98a0e728d451b8a390bae156c839500da01a48bc33a4137860612340858137029d4c8e3098126a5e30c2c97852f385da0c2c97953218242317a98fc2db0cd515963028564a63b18142058426a637181430792228acb183c2b241f383e609a2861c52121854c6683085fd0e024c5e3969088a62b0c041848b74a627070416e86c4a11308948445311861246da839cfdd20e63f7a987c54f0aa24bba93eca7f17d22a742ae8c2694ff49f42ac8a7ea4fb49f454c480385e6200a986c2f30bbe19da985c2f305a14c260f28551260f13ec2c15305984a10e46085303a2f6339a89bc22505be070c4e480f502164b543788723031644dc11c53018aae07a2158c0f505be4bfc11c84450561416682c8ce68d83089436052ff85be03d490ad21519cd4b4681792d10e7917462e8840d046541461759050a0530c2481452fd845e0a32696c2fd1a594bee20785d28e8308943a040d38632034c93052ed85be4bb4613418b85be062a954c22525514be61b483b4a5ef0b8469152f5a082339a979c6a525e30a6c19752ef897616ba967c10f259d30b6617929b18594bb607a9032a5d74ab460052a981ea0b7c23b92a9206546d62fe91b4a5d34ac457d52e785fa0c82972c2f705fa2dd22bdc60908fa15ea971c48b182d4b862ab923ea5bf1ca43988269037e0634102457b8af6179433940b388fa19e433b85690af602ca96ec51709ad4b6e23e857523b942de34690b698fb08943608c7c85631c9c15852d9862e183496bc6990d15408618586990c1a4082715c3171c554b561808729204e09a40a5818d014a08126d1c3170c1a1a646d141ff8d2a42da044c1ff01114b4e54d92b3a5664ab2968c7290e6206fc62f80d3020a08140c68268a59f0c0c87ac5ff21ea31aa839c4f720e54b3607a823ca59713ec95f52c983360812141c28304094b1e11682d0a58b070c82492c383ce010c960c4f503114afe01e8188a57b261482289c6985b2cfc8228c2ca0a3414495dc7bd24754ae607a86eca56f13d40f452b58aae0f9a959c6fb0f6e4112958c47715f24abe9479044a55b11dc673505185ce11dc37987af20a14aae3788ce6a5531bd437d87270f6e08e433581710aae079a692c3011a4941464ec90510cd54a9e19085d5233d498e18c9262a54b1bcc0a24e8780963a1a90ac6f50e4e08e2136c115091609b490a814ea5471c9c38052a189e217ba94fc1bf0e614a76186832e9d8b3b1494dc477251f1ed43678ce6a51b07ac0f3804306c117760db81b51c191766021804104b112be2ee84af0bb134d62d18d34a5130974023825aa50b1234184814e9acb) (q (ReplayFast.packedGroup 6 0x1d7c7b047a18a22478c83b87a11d4541de03691e302aa06bc09a8f731dc2099483b51f3826a3b825e7c63f0c863f0c31d8fdf23e6384465487530dba00ac5e79357265a3e6a9abc055035e01f29a5c1331e554cb60998e951e5547ce5e786430c7618fc7ef8fc309d24c9428a8fd101b6398c1e583430e921d3485c876b265a4d2c7e383a923e615229a5c03121c23e6c74a8069034607bc79581f11d4601847aa50e18a224382996c4131dfe3f1c20b8f2b1d2a3d847cd4bcf8c8618fc5e78fc294ff29fc27986430c7e4d2a992d32514fd05e601b817894ff1504506932d0a8229fc10c8b7ea6671bcc8b1532d8a8214f45e093258c7e190c2798fc30c8618fc5e7c3911fa12ce69928b3894ff13bc29e84f50a82190c31d863f266629fc996906f26ae2f3c10a8a76a6af4cb40ae843b180129fe53f853d26ae05745fe535794fe14f42a0935588762f029a9ca890abe2f6a22bc45709554d4676d81351c1d4d3e17490ad065d45067078f6503563e6285fce0f036a3d9253fc63f0c8613bc7ee863f14fe150427a84ef09e6156c9a3914114e210ec5434a7f89de14f427a85410c8618fc9a7815d0ab6156453f906f087629ba53fd06f14fd0d2e85f834aa69f13bc321863f1fb94d1603481a2a66f3224309914ea66713bc29e85410c8618fc999933719824d12837c2eb20dd4d2e70883991f854d1631f86430a8213d429e84ef26664cdc9a28fdd0ab64ba44f19347813e07a29a2c5410a7a4d1299bc15d266e4d16509843b14694cde99b85591fb94cde505843b14394cce31d84ef0c7e4cb4514514188f24504255532d85da19d2995c6ab0ced4ad63bd86f30f5e2764662808d256945ee8b1917b029d4ca6673917b188d4b3e11292cea62b08ac93452fb8d4a48fa059c68d01653ade17686a91d6d497e16a8320a4731a4c3a5406f80de20d2893c299224d09c602b827098f3017463c4ced836233b22f2c2f30bc90b2e16f925e8197032c91c423184624bea15cc2cb0142155c15c81eaa60b00a400252fd8612310a90bc2db242d1ce618187388dc70df4371467180da19c2567c46f159d48f603a923ca54b4a9439f52ed88762dfa820c2d920814bae0db81a91f5143b627890eca37f46fc0514abf85fa0be417b8abea5d310ec5064c21886a3082970c0d723b94b7e12d915504b14b4e1718146a5a30acc1474dd185b6374252ecccb14b941068208146a57b3e4c0d78e06a5631214243848313854abe22d83f6a557414c3be52a985f6311a811cc6f13b20b1481152a385f642f293bc495085149c603a837895332a64252526d8a4a135a910c1b903563ea28fec5e923f9486e0f68356a3fb05f4281516585e219ea8a3c485244144de1e083f6a15b0af4159825aa0eb06a40da8e009ce305a4738507385fa310a82cc4f9009934a609c8d2898ef0b8c63b5033989a06ec6b54f45867e134c2648625084d3c3616c81469ce305b40f34e5189f6162a706d19507cd36f60ea81d31ce136d60da8e0a9b5713c427a825a9b1710d45c74d59886a2fe20f6c04b03d9091e17782469aa345946a881b11bf935468b28e0c8da711f41f144cd897e13320a6c4870da605321acc3590022135a04ec09d004127be27d8f4487d712ec1f549e793de08244f34d3d85de3562616ce511f9530ae3798cca811f49dc0474b8b85de42b254ec4f906a9172e01d82608a5314a42e54a9b862e185c97e4a99a0ea053a4acc2fb1b5525261248d3c928f198411391fc928b13f42f641ed85de011402481ec913b0b1444dc2b704c1225e21e843b1785206e036806f22a1200e1d684f90b151cae237846d17151ca68258d8b05a11c6e0b4816f0e351c8e21e89b48e3713542618dbc8b9725244b5820712b115ee2af8cfa8ad310f45ca45298a52251c10489448a530834109895684db09742e3826c888b10d4158c43d17ed09b68ef8db4847b10d421e8b9e802b00546a841fb860a07ea11cc31d1e1902ce2d3849b0b4202ca0c5c31925a102ce059857b05661a2a005c00b0b5a062c4fb85291671062e00585ad062208e40c5849b02b21a2c2fc823d05d60cbc151924904d908f6222800b0b5a126c0ac823903160c44151823d05da4ac211ec3110d1617e42b482a3242608f42e582b11535172e806932d01fa03d499942b1860a4b4c5b982b1153915a6151895113fe27b483982ff05da4d1a222c00b0b5a126c0ac83110472062c34592490bf209b6136820f24e109b64a889ff04da28b211cc00b093647943a5818b0b5a08e4107921a84d70c14623423da656257a11cca2d087228da0c5c00b0b5a2bdc24d8159138a0c1451a83110d1617e40c58b6f044a09ac39587290de6081c54c82eb047a4bb20c5c00b09361d2c8f29304826f0634877400b8016056459f818b161a261498a848d20c21c0c07bc7c10d05002e0c581590e36002c51d89cb16ea4c5407b82eb04720894085813704d108e60c6818f15fa0c3406290c6826f03d416f872b0e521bcc11e9033185d03de51d8a9f02e62dd4112815913964c5416f8c2b061a031407a810b04724bfc391844525bd002e61682eb026e1c6c0c581590016197c40d80f7112e0c3406281c305a248b41028017229e172c3dd867681ef30b40ac818b0e3604dc005880305d622744c98b57269e11d437890271aca02942b4830d0386) (ReplayFast.packedGroup 6 0x62631b8d85079e062432f8bde8313361426f936920ca1e141e78dc1031219046df85070a5a156c53d418983ae2a02032c0011b3a480c6d98d8526ce0a1c25b80430bee36dc0c3823509fe36ec31b8d67049e337465386c900ca1d3c2e287971b7e370425786410ab2156c540406589be329c3649065096a3a32000c81500ca00041998db30dc636ec3b48287096e13ec0dd81b118b2359c6a3803d227a011c0c48dbf1a3633723b4c0011b6e205403283331b661b8c6dd84df0a120a1c0dd81b10b6a31646b38d47227a147c6df82010c6233fc29680070f211d9e6578d668dc706ec62c90a11acd0cce000835f066616fc6e043338cca144c232845b0cc21d9a000c065102a4d9c1af82870cca1194331845b0cc205a419984f50a26135c0098f5f0dc600043b3c5af018a0fda000c2cd057616c42df81eb0ece0f240008cc303de49b406a8c6c8ecf1e2c0f78d4f035e035463046e38cca197c9c2433380ca0ccc1e483cb0dc6371425b8c928dc7019419983cb1a010cce032936706be0a1c1998dc30dc637142e480a50b6e2edc1d880d51b96324c6e38cc68dc74d9c1998dc300ca0d7c14385c903de31fc5a887490e9a42e43b58f61080a16cc6a7433399c21b8c25b8c93066631fc63846e399c216c40328815050e37246e28c93000232e40f78d4b035e035462e400189ca017420286e30ed21d9c001878d20ca42e48b48001015e12cc10385609b933384680c35f08ca116c1fb8c7f902a07bc63f8d01037603546244d018362205263fc1b118fd0cce1af846508b60cca670cce100ca16c46809367050e170c6638f851b8f18bc04682cd057607ac33186611b8a32e4272936903ae07bc3a48a831a9642e487084130bf645746e44cc7811a0b3415d81eb06be331c6e281d7075a29ba670c0650b620a1c2de8ce11b96331e28484df198d338627d8815260e356c0d78d5b102a06c462e862f102a0a1c0d88d6b2142011c6e3937919c244846e44d0180ba3402983c35f255f119422d93869b87199432f93069a3708d46e14065a6ce199432f80651b1213d468d93851b19346e3c5855700ca362427a8665059a198c15d81690a26135c009818703d607bc69f8815035e0354628478b86be172623292ae80cb361440a82870a120194656878b0eba1e2414381bb036216e46af8c511a7e428403491891a36365499f852c80cb14246c28815050e06ec0d885b91abe314469f80652142462468d8d95267e14b43c190b921761e442098cf904fa17229c4c0d719591e2e02e878aa70f07bc1fb481586be0a1c506881507594da60189368a70b16ec2c1481589ea19943318169102a144c26b538381b6325a9c0c5431ab94dce27f9372a24344846c4537f8cc61984291827f0c4944866538749217244842918f611a95448633186610c461894209827f21c2352a023c04722414de66e586311bb14dce331865f0bd949b60d78d5a850f0dec14393730e2249b49bc8389070636129bccc5906fa3142936c28706f64dcc388926d18aa36041ca8d9ca6e70dec8ca936788ca114c1f284b707c543268648c59071e3672143c28700ca116c936846507ed4cee99d839106fe367299dcd81070a3612936c37b24da447c99d4189859a0aec0c1818909f607aa936d26d24060dec9b391951b114d9e936837b07424d9a99fc62f0c62357c99f8d90a6cf46546c2533ba4da0dec9b3526da4da0e4c1cd837b223e3162936d20326e631741bd911ea40705a427a92dc99ab16cc298878520ca430c66a812f19f1430e01592029d271994331833b24d9333633186610a46188a167c33b0736199423282cf08b6114c0b48ccd1aae430c27d84ff1a9e354c2da8ca90c6e3a4a8abc7850a6933361cd84df0056198c32f85070c6a4a1c3d28785199a419412791332676354a724ce490f0d33c60258133026a33c48ab8ccca333198c3309198a67f198c32f933ea16318dc858425589c6140419c866508ca0b3c22d845302d2095426e93791b520e842dc90c30a6a18d46eb537d8c6e364212ad37d074209529bec51d1b394dee6508d9d07ea32d29bcc4dd1b754dde12885f49eff14c47bf9356a67f094499f53758a3a36829b9c3951b654dc628e84e2a6db198c33086230c4a104c132936ca6df17ec6ee536da1ca438296ec6650cc60cec96e536b8676430a63ac025004e31d29b4c3cf068d4d9e8ca8c50a6cb099c67a53638bfe35da9b0c38b1ac54d7e1cb839d1b094d7631a8d76975b2a8457f820917594d6e9ad8387072636029adcd9d070236129accd4700c63672271c6650cc605a419c850109ad0d0e27183c906854cb669d8d5f0a164cb4895534b8a12142c6a1532d8b72359a68dc4df09ba3642204c3c909ca346c204502b8a2206a4669902b0da94cae176932a827f06c4031813ea64b075485a52d780b606c40fb813ea53b1abc14e929ca4530ff42ac8ace8a67142c299400186fa0f2427290e300020d1a83bc5130b7e152209fc50b027d0a0e16282829f8f0b942ad8ace979f0bc423d922890530c4496b434b89da0d2a3d0c067230d0f863d08bcf0c8618fc1bd83e11c220e347e38d2126950f861f08fc7070a3f423d0cbcf0c8618fc99287a11c2200fc4144ea383ee3a8a3d0c63f0c864d2c5e786430c7e1e847e383a51a411e8631f86431d2a3e6c321863f0f42)))) (q (q (ReplayFast.packedGroup 6 0x242c04786fb0f6e16dc662408f93b20234472879109220ce40478939079a3fdc6c6893292730ce47358c87126523c619c88f0894f129c499c4a9207923c637987af0f3e2764662808d0aae0f9c47248eda4ca0cec7a281210ff519f633e8815886a23fa3cac8ff0866244233ec33b067e19f43ca8711089a1e76213879d087a24423cec60b12391e56472833906760eb419f83fd0f2a1e74831479f85ce1bcc3d7905513b11e762a1860b12711e563ca83fd087a24fc2cd89328f2b10f4478467d8cfa0ce419d83ad099e132421e89110a86242c1fe88e5092a17c406285ae8f230f2c1e488528f1b414c66247698baa03bc066476781860fda388c33d067249641f28557011a214a2b0c33b06720e7c1c68fe0896716dc66984b30ac11b5e03491868d9301441d0807c8227015c01481128bef0b942ad846f0cd5176e388809f1929138e2a892ef0b050b3e01b9180850f11ec99542558a421e7a032c04b0002326c740400180ca359c2ed806500023a1c11a84e3050e09446dd82cf1b66137428e851f0a3636749ac82551b7d0b3e16780008bb7019400084e31d0e359c1288dbb0c6e18cc6df85151b6512d630784268207040c67a434385ce410c6624333836234ea12ac5c522b21e542ed406580ca095406c85c884ab00041d3911e80cb0004199806526e2000427185131b41019625a80010a020d0c0238e8704a20ccc19c82870cca198c0328da919b2137401384af21ba350a032c1690002140474984b5068633c400084e31d0e12d40dd834304a20ccc0328505050e01542fb807d224a1e2412a44b580020ccc271851d18a90d0e1998d6326e20002199c66500020ce4331850121ba0a1c00084e3066612d403285050a2637146a584b7035e0d0c86544b58a263172199c0650002138c28d8333037612d46a78d57096e0d0c67b44b580ca17dc02b8287096a4d5a2fbc0010a02009c1a184b719ca011c6b744b5850e44c21a1c0010a02009463a804719050cce00084e30a363a1c1438c4918d206c4626825118ca2f240c242cf8a26138a0c8c4290c4d01960008c950f5611942298557013e0fa2000c16900020b3c74984d90666480c0c88065050e0d0c6c4802b07920d1c2db920086870ccc0c88065050e0d0c86190650f0a00ac2d981bb0a6a10f420443439abe01940c881bb066616cc0b48001059e3a4c26c8c8503e2453c1438b1704fe365499f85071c8a33540e786c8859f0ccc00092030322019414383430b66136c167878d1a7d0b3e0328333050e06440009203068616cc86190650f0a33ac0dd82cf26590d0e6c48d4b005613941e485f7068d0cce00092030322019414383331b1a371401584df0686353c257c1b30a1616e47bf4343866605a4331866500020cec28e84d709fe37340c88d8d00560a1c0f78343197a014403e86d720ca32a2199c00106764d9c33181691b8612bc19943438002480c19d819126ce198c0b481bb035e37146a58dc3066614949114001832201ec032936700020a1c6c083431b420ec425a8da5096e322c1e581bb141512d60008d8106863684032819100f60ec49b3828708ca116c1e48a0b03664e1c6a14343832200046c0807b00ca4d9c14386650cc605a427a84b51b4a0f2428984d7075e231a0c8c06526ce00040b4819109ea480c6c08343096a36941e486650cc6144c26b88ed0b7e36ba25ac00124064d9c6e185c11b5d0d0e0008191240601949b385b10b6e370c6d2419180020d0c62a8065000236046d084b51b4a0a1c0c88c8b255e350c67680d5196106462d98f79032112d60008d8100ca4d9c25b8dc30666322c2d881cf00620f2c5a8874d20da4a440c8ccb103de350c9a5819086870d0c3b38769096a31823b4c4b527061e7425a879109be01949b383cb16a241943c285b9050e14b428587691a9d12d619d86650cc605a425a4191836206423cec33b0cca198c0b484b51b191e4619d93670cc605a431793730c6e18d46e68dd71b860ccc29092228ecf0d0c19d86650cc605a46e284b589f6147426b4343850e1d9c1a18d8901b232e406d8f7919250d0e1a18065050e12d469f85b309b61e3696b83f5195912d60b486630cca0cec28e84d709fe4df46c880650b66136c0358287229e09946af8b17231233e46ca85070b8a12d21a1c34300ca0f242d993670ed332142cf8bda868701941e485b309b6155c19d9367050e199433181690a3a135c27f87691aa60d0c31b878b0e9a286c5ed8bdd09661e3c2e186af0ac2084c5c3476983621da23c5c3430c6e41943c291f48ed3142c1e485b309b639242984767867601949b382870cca198c0b48c5d18a216cc28e83c909ae13fc63286370ece39248fa476798ba142c2838c4918d201dc8c49033076e282a371c6371ae51b261278fda8bef434c9ab4189a266415c858406580021994331865f02d24d9c6ce833b00ca06246db84fb0b0612be28e92228313359c0008d9d240636cc0c48dbb0c6e361426f8287095e351c8a78b1704ca09fc67f8dbf0b8a141c2da84b58a5a1e0c3ce8e90895f00046ce92031b6606246dd86371b0a480c6d984df050e12bc3c2906526d2323c2da92d701ae32d2257c50b0b6a14b20c4c6630cbe13fc9bb8d6680cb00046ce92031b664d9c1438065191e0ccc6db81890ece36ea0c4c1891acd0cce332865f1ca1) (ReplayFast.packedGroup 6 0x343421582950832099c5b4813119aa19321acccd71bba000469b845b08c20d646e584e119ba4a1c3c18745193e3434215910f1912356a64fccd71bba0d646e580011a6e138466e8c99a50e1e0c3a287850e1e327c63680011a6e37746e584e1250e1e14387802902ee08d409a8c9919d1327e6be80011a6e2c5c6ad8ca10dd6330c06a8c9e99bb0d6466c8dca86b3004c332866309e6135c1ac8cc1101a10ec40c4cd799ae28346908d0d195e04c46744cd799ae372c1f091971962366266bccd719b30e746e04cd79afa335c636913d1ab6000469b81ad09c2336429987850e1e036c3758c9e99b335f46908d0d0cbe18bc31b8dd90262466c6744cd79a4204cc6864cd5a2aa33a2663c6630cc244d265ec3851b8132d628d86630cc2413c316841306ce0e2c1f08dca99630e446e04caf800234dc0da81a918da1b5c6ad481b80260c4c0e182270df2373c09e82b90bb2008440d92c8994f0b1415b8258988706dc0e98cd6813b004c04c809c953703d44fa493f9b162e42482c01309f64a5a47cc013034e002246fc00f2221232e0098a9b1a69231e060815e91830b6481748958e7a49e243dd027255121b6852880a883f107c6ee482585b60c82405c2d925cd1e5618587948fe30a5c84747dd890a33ba3e7c3071885132618884c88f3b1a9461c4795852e434233ec309188d13068e281b703523e5a23fc6af0a8619521c7c00103aa00121c1c2cd11290cf683a8004867706d40d481b71c050ce600081e4811f3d2c0d78df48027004c3ce890480270ce423f84710026023c6218309060e05643e7433988e2004c047848510161292009c67d0fba0ce419d8013118d0cee19c83f911950ce623f8339270210f43f84339811e121423f833b067a48ec18487c10e06054405283f7092a4e043ca408f811e11fc2cd8d5d0a8610f449f408f88fe166c46f87dd11f20fe441288c106721aa40474339870611fc19c887b01b616ec260438388fe0cec19c838f0b7e3fbc80183831c4d209623f859f08fe166c436820d1049202e23f87790f72202a48fc2e9123d324e0ea8e5499173e340d88f5a90230c0c62147dd88fe1f7440847cf8b3e1f3a428d3492475202e34182fd060e167c428476790161c1c3b34943814a41fa47fc09f2105225600081e690f70cec19c8fef20060e04805481585e2489a267c2e303ae051a047c08f128513261768693065d130647f900e88ff13043ce8905099e132423f85af0f3a241419d833d018a0fdc24a881488ff19f423f484d85b6348a414c2d5205d1f9e37982ca88ff482434c8311249211fc21a87e688ff16b46d1847f0602213223fc487093620a42fc86990622492423f87010e5a31a421a8895211221ea634c2e918d111fe8558c4711290e3e19d833908fe493c1c0838f1c2911fe19d83391fc211fc7fd4c8398561dea63fc31d249131d60db8fc8909b0c144264c71860a4ca2634c29d065d315611292fe89a70a5c2694bc985e615dc33a4a9985e6475a3eec47d0fb9282e349800a92731aa42bb923e926715dc682492ba06249e248fc2971e99247616d8dac922f0f2c79148f185d223c2488c5e705e20972485c227062e46ba47fcfef079e39da478c227052e0972476c2db205d2396113829711b30c2c14548af862e449a3cec79d08f6204604789168fbb0cf419c92468f3b1e743ee84910b7e12aa3cec4910026133c264833b067a0ce426083f7018a16bc34b84ab01b20ebc3ce47fb88ba12aa260c7dd099213042a347e388f6124c34884aa8fbb0cec19c83ad0026232a3cec47b011e2362223c48f0851006e18690c68027111c1bd801b0026020a3c8c4e726491e3623d848f09551d9e0ea86d48e230e341d183991fc517ee24b84688ac30dfc1c58e1689a70ba48c2434b806e0d2a253c48706022a62223c44706760ce4253447f8736457a047c08f06f6006c0098083011e0cec19c847f094f120c70983851c29120e1c8837f1c3511fe04784478732158220dc78d22c50f469558cca878f05940b386c4867f0ba494e415588ee0f44662408f811e2414388815505ce239420d873f02ba056c45792790fc5023e0478477078e12942408483090a0cec19f879d11fd0f1e1e388e506724ad21e3c155078e1dec20dc6f30f5e27641e78cc4878f023c46584770992130419d8339094a12042438483090a111c1e3859b0a8e0eb21e3c8ed125505560aa808f094e232c19d8339067e3fbc7f083c7075a18fc7f6841520c6247a1e3c33b011e0ce47f08d831b0a055425384770cce196c22384a50ef21dec3dc86f30f5e2764662808d0aae0f9c23f903d0936125447f849d08361dbc1e387dd247623e220dc41b0fc631cc48e444786760cfc24084870906121433e87e710221fea0aac08f094e11dc19d833d120a111c4ec86f30ef6129424084870fc61e541fb815524c9111e488808d011e129c3b3808f094e241447284470672360c6c286670992134c23f890b207a166c24a8623123a23fc2fd8fec8ecf0ce47f7866707ce16f435e832d1f71111e17384772452348c2ac844707a1129e19c8fef1b0a360c253408f811e232a33ec33b067a12743b3408f8cfa0cec19c83af011e03648fb408f811e19f4478873f05ce1a6c358891d25ce22ba33ec67d1209023e33e8905011e1c4623c8710811f199c26784c10b06)) (q (ReplayFast.packedGroup 6 0x1dfc383870f0e8a1e149bd8d4702d63a4c27e8dbb0c6e14bc2838358830b0fd40ba800100a606e462281b7043a322429280770309087661f82cd058608146318c48830b004c332866321ba13f46328637043a061483d421d800231140db85b903e20e74722418588b611840c241b9874206ec4ed41ab8b3e41ec0c2c27f04fa10aa0bad293010e00046938db31b8a31742db84e7036a00a485a87070e161d143c78721043a07c48e983c507ea32e42598c851a9504fe000813f035634aa09fc1d503a6325a043c0530cca197c02ac4f90e8d014e00082cd057607943aa8382809f065c000813f1a4e36cc6c484ed010e073c0c28c5d072a06d40ba8113009e014402980551b4232e46818d4b04fa149494a4185859a0aec00080db03c9021e0cb813f1b1236cc1c88087000e283453882150b7a2f0209fc087000e000409f8005036e361400080050cca197c33085bd037231641cd82cf039e1624987926f078a07c46dd8cb30e9241943a2878507da06141accdbf0c82107a167c39b0b7a000400280370cca197c3ff877f078a1c342c1905f09ee32a46dd41b98372000416684650576114c32f82ce827f021c0038001059a119415d84530cbe04fc2de81b9059f0f9494c41b9859a116c1618461037203542e48205191244f458b842a8373197c33082cf261d06262de8588827f004c0038087027e0e4c26f85b90002198c1ac8189188a06dc1568c65037218dc8ab4189800e021c09f81bb000e0e4c2dc818886b30e4c2dc800106b234440db818886b30e4c2dc81b1031316f4509413f8b72000468c84e1027e074c64381891a7e0d6462883a1005212ba1accd3f00023464270935f25ae035465641898002346409f81d3190e062406d8c50831305ac0008d19036e16e465f8d811d2613dc0008d1900520e849be85350f1244943649388827f000468c84e1036e16e409f8c51074200a42578cbf0efe34fc6c0870f02d63a4c3c284f726fa14d209fc1890b72004c16682bb0002079401c84610b7a0b3c09f851f04021b5c034809723910b3e32f8661013e138a09fcd3f0002346427082cd058607c410283f51b024d6c09f4189800234640db935f13b5021e0cb80871b124d7c6c480011a3206dc6c681d5059a0aec0f389da810f114c23283e3032e001c000808709ca0b3c2818359096216d40c480051b760e3c01b81b70efe1c3c31b91ca831312c4000839303121e2c69744b18026000416682bb03ce19943318d271b6607541e48a6f10660df49ba84d686b3004c229846507c6000416682bb03ce1994331850509ae0d646938db303aa0f24419435982d6142c9af8d470792230a167c007032e021c229846507c6000416682bb03ce191c1ac82cf0a0e142c9af841f079229bc0ea8d3326fe344220fcdbf26fe351a1acc001059a0aec0f381971a4e36cc0ea83c9072229ba167c45308ca0f8c00082cd0576079c167839326b60e6c0028c59036e01ac1ac83cf191e00e40414359871e2772167c5b509ca00040c48005079229bc0eb8c7b059e06ec06d8c44859f000432f8e3d006a466c66441898b6a139401b81d513c1021e000865f1b6e34ac6e285b9006e13b40db83930312191c043912b0f0a1c3c0bb82350b19021e283850b010e4dfc6a741898026371400086650cc6140c6e681890a0a142c26b816b1a9d06260008d2b006e06220d5c1d718f5065e003864b0cbe19842df832d0d69001e0008d371afa0d646d780071b960b3c6578ce9032e3664276837f19be1d2485c81ab1ab6018c870915908261b742998ddc835735f41ac8daf000e372c1678caf19d2000469b81971b3213b41bf8cdf0e9242e40d58c6d1a3e136489e8d0d083e2ef20d5c0011a6e06ac2588d5b1bba0f849bf419780260d646d780071b960b3c6be84f323d637746578ce9000234dc332866308b611842138415032e233c26b85191ab606ac636803f052604c46864197800e372c27983591b5e0e340cb8c6c859f0b3c1ac8cbd1b5d14ce33186610a2a188a167c0071b960d646d78d7d0cc20b3c20986dd0a66356c6668a1926de2852299c0131afa0d646d780071b960b3c36e86650cc61984289853309ae1b3446d46dd8c8610546ee46cd8826198c330862326de2342299c0011a6e13cc2778d990ece375226cc45b08c2347c21442cf8026283c0038dcb06b236bc6be80011a6e1994331845b08c2144c406912309ae376426c84f31b321e9c67481b90eae43846ad8d1f0dae10c453f937e8373419416741ad8ebe1b749ab400786b236bc1c585091afa000469b866308b6198423081ad1ab6147c29987b104fe44f431e862d18da376420981b911a6001c3d4453386b236bc1c5845b08c237742138415177906b61c580011a6e13840d680630a663774943800722b114ce03180011a6e06b41c5850909c2146c9b6862f0a661b943c18265217232d21acc0011a6e0d6436681b71b951b361ac8caf19d2335c6ee8d7d000234dc15d865f0592145c8918dd904c208dc5b48d99165a21d496e84ef1baa1714275863323762cac3cd853d0d9a2ca42ad817896d3004c67480011a6e376411b82c905760984332866309e621d426b435986b236646588a0c86b30d6428b8dcb19b2335c1ac85250a2e2da40008d371b96138464c8ddc96d337746e586351ab6116c16182c908c2) (q (ReplayFast.packedGroup 6 0xeb23d8c4c10ff90b3618682e9065e05743d882c90002096c33282cd0cc6197c2f6929d0c721f2c1c1883b03c91f2e164800104b203bc12d8665059a197c93787cb027e17648ad80d701f6434400b922c8f97175432f80cd15191ec6164800104b6197c33085e90b3e1aca3d3c2271036198c0008383055a096a3d2c49506d217c23cdcc9d029d1e4e17e82f916f216b455c478fa0760414886478b89e241aa3bfc61b0c2a087a3b3c2fd0eab47c480e880a88571244215844f09551d1e1b492768e53070c1029049120a0792390c2d9254a202a386c0ef26651c2e17e86e585aa1b8e23b92f48dbb11ec8c946cd892611ec12ac2550d1507860ee81e105a106b628881ad11a51b2633b844d08aa1a2c8258452898b43148314405898a0a6411384c709761012343cc9513de0f9a338c2f3261a1794833856b043d095628d90670aa20952329c60d18cd18c6289912e8c13154428e821e8b93150c32645938de21eb42c8458788ee41042c383428b2327646628587811a155c65b401380264c522b2c0131a7914ce0098e988a5f004c39440b3802602ca273c01324cd1396009856489c7004c98d44df802649aa26dc01324d113660098d3489af004c8ba44b380261642258c0130f25034600980d0816b004c05a40c78026031a0e5c013039512be009868688cb004c6984461802635b2229c0130c11069e00981a68853004c94b42ad80260ab220fc013244510160098d0e87db004c2c943e58026341a1f1c01324b90e6e0099256871f004c92a4389802648721acc01324210cce00986708587004c87442718026437212ac0132145087e00984d68043004c01041918532423a089d3651a75040638786ea804700fc1ab40078226008c332800702d604040c8935d0dc6095416141918202001c08985270046064410f8653266e4aba10fc0130cca198c27e90dc832306445e14103919a0a3c0cf41018322001c0898023020206146af82c31ac606dc28484e104e2442c3d28c4d0f0a1e0c668821f2172040a161c66308b61984230862f0f624d7210fc0e30076161a080c0230002345400381910226008c0db8c851ace16e42cf8a12800f044c011800702020e8c62641018226008c1998a0c80bf413463940538f6a1b3c165400780460004089833300f60aec32f82c9000e041403387a104b2020c01f935f142e4ae44f8400780be008c089833300a6001c161865f0cc20b2414581010d5a06444fd8a1714320f8c5088a030bf2451c16d87c30da240ba0c8c02306b2044a080c2c305920a2c199845b0cc21184080935d08560f8c51f8a01146217fc1ce8dbe80bf014c00386af063e008c0008113066616c415d82c902b2017c03387a1010609641c4803f032e4d7c4f8405f8a4e0ccc22d82c30cc20b24230828b02024d74215805f147e254c8968a008203116c33084610321014e0898023059a0b0c199839b00a60e3c50989db0416040410f438f807e0b0c164838f05160ccc22d846107ca0fb488e842887db0b2401f82c30516198c330862d09760d6a1f2c52708b61984230935d08560f943298a01147e28f451885b90bfe36fa1f2c46108b610ac01f80530cca114c32f82c922aa49bc076835726c201ac1bc84cb013a47720c8d19903210f8e3308a1905860b2414589fb08b611842159363141d0e6e0118113066628349af8112871f000419982bb05921e8412c838f032e27d21c7c7a100020b2415d8259059a198c32f85f509ee079c1498039027e277a1c4c65f0b190d661ce8d66830b000468a411382260614003802320ee13cc1af835914190d7e6268001036a34521accd5f0732313210ec6452541065e0008d151ae608dc66841858026044c332866301b6065c082818502d6146426b90d509de03642e48c890242087416682bb00020794330813f151d087688682cd057600040f2813f12b506160038023032e0b0c33082c9030a0a342fc863f1a4214cc0908f590b9213cc052933b134645b45e341858cbe19840c2821d059f16fc359421d843a0a4a0c2c067030a020c10ec15b222506160c2806708b6197c33084610526003c00891130256109c96e853d02b21ae20cbc023000e116c16182c908c2065c31f81850a660a2c2148c850b3e15320dcc51921a9065e06c8196835706a469d419788b611842158eff0b91061631f8cc68227008c6b5404f800206dc0d88d108047013c011803f2432044a0bac4772081044e0278023007e119422980db07d20d5a043c1b70352352a02ac7c50f96081c3e34023809e014c0cb8007000205d402a80870226001486b8d271a56311468e81bb00ae4404011898e8227044c86481b713b5044e6d98dc518ba368427381b50712044a02ac0530cca197c02a8001030a06e40d58d2b1b8a36942dc8cbe835706e409f8045000207542db8d271a3a06ec02b898e82eb013c0cb80070002021c0ba81b90356349c0ea8dc48373000462281d518c106ae0038197009e021c0ba81850b7200040dd83a1037234ac2708029095e353c0d583a1142506ae2928c8900ee116c23081aa837306141d081bb0b72000426d81d50372344496b83f5194906e60c280010cbe05ac74984fd1a5e06e4317863126fe34ca0dcc5350f0e1dac202855f142d06161c78db682eb021c1af800102ea06140028db718b206dc27080290b6a) (ReplayFast.packedGroup 6 0xd7e0618c4e85c70c540b5816f024227a216ec2fb05ee1f52143d2790e7e1bcc3d7883705f631dc47085911225088624286828383155c67d4153927610e449240878cc20c74825405580aa209c427821710c5015602a88310422210202ac209041622d2027c04f010e015415982cc80ab013c18683110382135402783110616132c3128221061a0c3c17a816b0032007c0928055091a0a1c400881f0bfa042c78d81f702a50a1e0b58169050e17f408582af9e2206a478d42879086081c4324221809e0c2c416880706160c34103884a810f013c1878087061a0152043c087009e0c4418681c190d6211c1038822810f021c027830d0382209c185830d1096212432e810b04421bfc942422186160c34425822505ba0bd439282af0d8907060e0804f0616223c32e804f05ea20dc9a088748383123402787bd05ea1a0a043c04f061a0c2c188830f05ea0a1c0438845128222143f988a30442219a043c087009e0c34185831105ea196c171848706be221c42388a510d60b840e082250d8a1bfc855435f85c648ec1718087009e0c2c3e087030692418443743498fce1ef2171c04f061e1f7a043c087119e013c186830b06220c3c17a883f125e1fa444c8861044221fa143c5d5010e1a9402782b30cee11f4235830d06160c4418782f5106e246414387d110de21cc04981ab25a50a1e16e865d10ba223c47081c118f90886112865d26261bfc83041aba29a1bc2043c5d5009e0c2c188830f05ea280c1438087108e20ac42187c7105a20fc2fe9017262e1efa043ca03009e0c44185830d05ea021c441893d1142219416e865d044a070439886f11996082c4778eb71261021e2ea8287061a0c2c188830f03562464242887505ba2174043888e835724bc3f4889910c206ac43f41d18fda175c3e841ab85ba1234043c1c10e71013e1108087009e05740d584c309aa197c2f78a031bb106ae00f801101f2130c26a865f0bde0cb40cb8113910610f443f404f8442044c02781d10ff9013e1108113010e233c027829b035607460b5816908cd06ae32c865f0cc205a440288211046206440382e108de08941818d3703a2075439891ec82270cb4027c087119e088415d865f0cc21344261832f0d5e1614089804f05c620844118819103a12142ad8fc70b723712089c4d10986197c2c2816b002213540b7821d0c7e0a340d5813f0692201440381971aee43e4089434981b60d7a0d5c16b02d21ff40d58d14810f088415d816f02d20d24043829d065e191412d408784420aec32f871b0692088404382210996130c2a3816b02d216fc233cd5b035234da043c297010d0d2611082bb059a013c15d865f02de05a44108087052e0c9e12d876904b1021e40f82bb0cbe1c6c40384d50cc2132c31288230bfa0cb46ee404f82d605a402780871a4d0b36008801f02de05a414e9138844305b40b782cd05da0b4422a80a10aae324497d822102d605a493a8a0c859b0b3441b42e382d605a43d842cd859a0b8c110c16d003205bc11082d085c70cac166856101b605a40eb8c92859b1584171832705d20b343fe89fb10550b36166816b02d2075404742e388ce05ac008816d003205bc0b482d1065e002493a81a702ba023450681390022006414d829d0f8a20843fe8349100e2014171865b13b2070418286c088cf05b40b7832b05a20cb40b4816b24ea05742338a0d903210f440f4a03922627ce4f988748ac302842b0904a9403030410248819eca074c730456185d205ac008801902d20b3419384c11102280406c80db01060dec1d583a9003e004407c816b140605cc2b08ed31d063b2c8158ed4940705ac0b480051d1e3afc7a58e471eba07dc02d802d1ea9280617482cd064e22044fdc32705d205ac0b4808f003e004407c816b02e606a40da85611bc52206415816902d613040b68207042a2124440820501b216ec8a049f38bae24324f8c477251e19b24f7c47713c34a3c66249dd81ea3b6a166c82108ee0ba4402832702b205743e2881919ce121c37886fb204e1edc8559045100e0b3440f49db8b020bcc73848db82d6006400f816f024e476409548d98922236a166c16b0032007c0b7830b059a23624c7c6f30f5e164246cc16b02de23624a9c69718fd241617d82fd0fed236e35684aa91a705ac0b783150242184c14a48cf919e234607a8874919f0574461887511560b7c0ad88cf0fe61c2c8b187f70de61a5c329873f205e1f52467c2fb101a11dc48948c38d461b72419c6a31981206e907873c901b0b7c97a47ff8f6e1b4492f44678022007c38880f90ffe21d400f80190272119c092816b02d234e46898cf3199e099c11b8d751ae218e46bc47ff803e119c008871101f24a2c4374467858204e40b58019003e05bc23347118022007c0b781692271158607a882a88cf0a2c166d32305190b1e222907c848b01b403a87ba834f04ec09e80210db64982009c30d05d2070c1228013058e117423382b904b2069c2b089f280270b3418681c305d2412c81a8013061a0ba4122871103c6097c0e18d6109ee035c214c4290409004e80f817d00251c4617481c303ca0c341668f7709f6358482584da848b070c16682e9061a1ffc12282b905a1158603880770409120e38884830ac2384a3ffc30d059a01046e780fa8bbb17747b181bb1be91f2e10f86090a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24b20a9c433124a05643f98305090e12940a8814f07f20294082927311a901560b6816905d607940468e710aae214a00cc59102da05a400c8e71203e0bcc02a88aa8033034c2c8816d02d2155c0a982d305660bd40f2808d050e00644ed846708be215a143c16d02d20794046857908be0a1a169c557014205b40b781130c020062089c65f2615006626182d305de044c00c82f904221b8c49a40198032219c4308053198918062ab816d02d215dc00c860110ce21844298cc5011a1ed40f286cf05de18f2300c577041a1804410463d8596044a300c2f90bdb155c1a1428790ae083440741538aae034c2c88153011a0a1c42988ba850f213c2bb88b5041e20220a9c5570b2205b40b481e505e60bbc45d89ef10e1034e0a9859102d605b40b480d305d617bc00d40d382d2034c14388bb0bda180437d88a90f6e027c9808cc4850f1f5c0b6816f0cbe0bcc738855701420b44189831b111622fc0af89e5050e22da300c2e70bda1bec3db8d230b3e22d22f6c47702da05a44ec8ce7011a40fc43841538b2205a416c85ed0c020bec26a92790e7a1cfc81386f31ba618f40a990190262406a31ec16d02de05a432f82f313b639c40f28557011a028422f82d1063623d2300c0d30f8917b616c80d3043217b42cf87ea8bff0c6c16845ef81ae07922f6c5ad09aa08640b4893724f20b8c39f8dd31281164602788310ffa086410688410b3e209a26ac65924f1131616c8dac89871344261816d02d2079441d8e7088cf0844475845f88ea4102193c1a9036e3eca047c08f035206d46fe42e385e624ca16ec45f07de109a157c36909890a1e5e788ce84c70b6423a814482a70064496411380aa21c2043c16f02d20bbc12c405580320154089805500322404501890d05b2244c2f784670fbe0bf417b8919111e10cc17188fa80ab015443a8471101a0bec17b87df111e10d446988fa80ab240400cc0870032244c0a9805502d605bc0b485ff064e098c159828d0c3e2462131c1690bfe093441688a507a2085c4468591113d093616c82f7205e1c3423340559226015416e41539226015416e89130032054a02ac019119e1c441778055108a084c4104055919e006438882ef0566021c0b48055249209342ff8846849b021c00c88cf0e220acc177824d00ab0c7c3568054849b0f4424782131896203a00cc263055e17e40438913119e0a64008801f01f618f412686470eea006448c42638e4a056c16c84c30022007c26a80fb0bda1f7c1318286855f0abc04389130d82180200cc019003e254c092842a8d83233c16c8011003e03ec31e85d5049a191c2338ddb1bba0bd4825463d919e05bc0b482610566074446786c10d5a1d52300c91305ba244c31e82fd05f60abc2618011003e13540b7816901f617b43ef82610c02246434d8c3a8c7b0b6419084670e7e1754379916301de0b7413185870e710abe04382af119e190431e89130eab123c008801f189603ec131873991c20f4441b46c18d8224dc10c88228d831dd440582ef0e7e1ebc4838777106d18061778907042e20da157c4c309aa0abc2f687250022007c07d82630c021cf43dc891918e61b02392c2dd12251b060ad87de8c03202c39242af810e0c7c30f82a483a31a5c924415385de0c9a043c2af010e054c0ad859b0c0211dc16c86c10f6e19a40e882fb1b5a4bd443c46c185b21b4437d927922c603d43e8460182da05a436089d9011a40fc30046c18df61edc662855702da05a480f86018d820bec30046c185b20c8439f87af0d8236b4300c7eb042e1f1a16ec9f311a20332131c16f02d246e20a9c087055e124c2658011003e05bc0b488cf0d2e47940ad81530c021a2c16e826301f6098417782d9120e085c14387c685bb0abc34b849323ca056c04388cf05ba0b64008801f02d203ec953825e8c030acc46786970926479416e82d90022007c0b7816901f64a9c13041538b360aba043c087119e054a043c925055e180417780870fe61ce43aa887b0de11d56479847505b205b40b48147011a079239cc60105de05b40b4809f03c918061578845042e082449a859d10cd01560b5816d0c020152386c5d50e7e1c3412f432782de05a419346c190721ddc49042af8d82233c265816b0032007c26a816f055e18b414c871105660a2c38dc15b024d17fe17e82d908ee1ce2157c6c1119e007c00c871b025605ac0b4875505de1ec44518925128220842ff810f055d1ec6467815b0f611dd617e87748f6324143ba89188eab1b04467871b05b21d540ad89050f621c9639288468f630c8439e87b918d636b43ea477585b205bc0b4847708ce361c39047558d82233c38d82d9112624a4814815b0fc91ce623391db0e411c9610988228e3705ac14c87248d831b0448c82fd0e36248c244881b10151c9646d82908e37246417e871b0eaa249238dc91905fa1354265862305b205ac0b7816908ee1d9c23387210baa175c077887904c20acc0ad932e8d831b0449488a511821cf48138d2502b61fda360c2d902de05a417e880b0e7a1cfc3dc86f30f5e1b048f889250686119c8b189d9208a155c2ea80ef011a21e41308cb705de239c04988388d83248c63588a08b23124c2c84659a4a21cf2312c2db24f117f63568c4a8bdf11bc16d892b0ee9164634d8c4a8ac3121c8554467a33e0c82043c139010d) (ReplayFast.packedGroup 6 0x1a9c96d86d30ce60114816415588f6236207bc0f71212166c0aa435988ea2032198c2db066a0cdc32e880682ab056c48d865d05fa1f842468337066a11d43b787050de204c413140f782aa05241e280f682ab1a24198815508ea1a2439a815b0fea1fe43ec82fd101a1f4c5e7843f0fdd05560aa868906630fec0ad87d882ab055418e831b04221f320aac73508ea0cc419a8155003e0d6417987db0eca0f4c049815b0f911f6e16c86d10df6332c817882e8e6b0cc419a873486b30d640ad82170f9105560ad87f481ef03dc4718155122a12343f1891a82ab05543f182110b5a21a20aac1550cba246a0aac47505b20cdc19a880681ef1a243ed847705f61a240aa8559101e03dc47b480f84221a240aa85591025055619b8335242e1234108880f02aa23dc409c5ad10b10556198833507f60552407c8550b5a23723edc331066a1f643ed83fb0e691a26344815b0fc11aae113908a8d3f0da493b903b081610342df933109660d4405a46898d121f8c48d86890d3e1a8c35588011172202421c88b09003494439e880a8d3f1b74344c6890d3e245447e865b0916043448d847708721c1448783010706224234fc6890d3e043447e469f891a0c2434f89150cb6200438246898d3e245432d848f0956113c235836924ee04143448309091a1c12344c69f1236123c25583690f76113c83185a10d1203640a98f4f09e60ed2382c337066a112c382814e90131234402c3090f1f1e3c399c0a5204a054234fc9150d3e1ccc246891a8e671a7c399479b85f61e6a399c65b066e0cd423b82e70ede1ccc378873d0f5a1bfc8b18ce70cd242ac2ea880524f222b2402c0ef02624a1444488f1114d1a7e34d88050d3d201e3b78894900b0bec484858706861564471469f8d3e22b2400c46b23251ff6305906281ef123407b47fb8ab2331239ac55902a903de32d8337066a1cd407b478f86d21e3a3fbc4930d2e12aa3f9c2e921bd076e0ed816e818f031c0ab44738cd611cc5f047f185ce2b3a038c0711bed1fb623d867a8fd74cf45ff47e980d60ea48c347e5894a1f7e24284871371021e18882ed08fa021a3ebc419082a3c823eac09f1c991f4607a8b1c8f9717143198e908c8f06dc0bb40118022191a15dc0110575021e0088086828700440a141538022054a10dc0110435182600886088eff00443bf47c780221f2a338c0110ce1007e008801e880b0044202409d802202723e2c01111951efe00892dc8167004405947b180224daa273c01109cd139600884e489c7004427142cd80220b3226dc01109b5136600884d889af004426b44b3802212ca258c0110961034600880d0816b004405a40c78022031a0b5c01102d51196008846488a70044229441f8022107a1f6c01107d90f9600883e487c700441f1439b80220e6a1c7c011071d0e26008838886b300441ac433380220cca10fc011043d008600880208f4f07840c34775836a3812027c1af1bf500463ba804f039e00423bac8ab1026084c00847558ab20d0a3a0c6491dc11ce624785fc8e5f0bbc4a347259f7e3f541c98fcc8e3f0c64089471188fa19ea386c5510b851b8e35191fa8dab05ec29946cd80b202148b846c1845a490a0b4c2f509ea05a477f8517075215242a591610965196603b84ca808f140402346538ca20f8432b463d84a20d82233c00f001a04aa22dc03d20e10aee09d8389057109c62428d2c845f3a1c1f3418598ea00120a0c2d30cca0c4c0e182050cc609c427782bb0e52050406d903282830c4c93082bb0cc61ca40e1820505a60ab42ab863d0c8e05040c2421b89ce317a0c2c08d08b6086c0cb846702ae214c4aa414185760c4c3318729011a0b4c33281c3040a09c427c82ad0aae1984930863d033608bc323818504360b540cb80ef08ce0a3c2fc814110a629020a0c2fb091a1a043de86f30281086e42989f8830b073c0f88d5f04361c7c38786d5030908be18982b5045a08bc1c487288c8f0c4c0e182050336197c1798647071204ec963464785e6197c18981c305724244394463d85de1e9a300c369014a041481d445985b21cf439f90270de640640988144859b0a6416642dd88b20b722e4c6ad0b91078600081e08b230b546d644df8272425a268c4550ff50a0e15e82828997000478444c38b76153a257c30b0fe1119e02090f888670a64485417989da05e21c1c6970ca50bd627a92be85a70aec1c1418b85ee062a166c31309bd0aae54e921a85530b543a0428786024c62134c0012291095627790ec82df00044a4416d853640820b5c695095d054e24b877f0d15050e24b82ed0622021a069c22f0ba5021e349825480ab0c4434c9248803f1a443664019813e3dc2008c59109a2132c069801905d639c42ab80a100aa00442bb85ae802305b40b482eb03ca023473885570022007c4298866803f0bac738855702da05a40f2808d10a6007a02ac16d02de198418882d0803f05b40b482eb03ca023404f88f308ea007c02a814702860aa415580ef010e0a5c410816b0e5e1c0c3b1815282d7228c0c78269021605643f940558de21bcc813877b02a5007e17582cc80230154433888505be05b40b482eb03ca02340b58011003e130c04f88f308ea051c37886f3204e1dec0a986af104203e497880f51146063c768415382da05a417581e5013e23cc49d815302ba)) (q (ReplayFast.packedGroup 6 0xbe4238880d12461a848398901165d248e2389073120521b643684a492431b4440549038876240c5e348b790de2444238843d20e63032437c8b710dd246e17b8c7690df21bc48ac43d15cd22de488886f116e245248cc2f90641245621e8209151522de061831d0b3621bc485885d112e020445b491192222b0a489c0f516212446488891290d71a84435491388e22422488c86f0ad1243e1778830921b0be485e490b863a026c04b80d70f9924263e78b98920f0bc42f58674920b0da445449038aa6183c1574901987245842b784b281930da406485bf10f523f621e8a8091f710ec5da48f7954a156455548f5a15a23ce8b085e9043d23c6881860891df0b7c52a47a38a861e8c7c148eba66a48b2418c7af106123a601e803b194e446a473c2e72451238e7cd81af1c21053605281050299238664291c704fa10b246ed2eb0009236e01f835c90634784418455386d21c742a94865843e15ac432455386d212543dd90c50aa5235e0dd81af1f65054e2c781528c4316d480742778c32188413b48d58aa2144c2dd85ae91a713dc13042d385a60bac6a0832e82a70c440a948d1887a2f72364c3110d91233e8558aba9197494c33a48c9a1562d52119c00f046523160369078903b05bc0f2427784ee20722fdc6610bf5217637081190f9a0f0442e48bf887a289a45dc4ef256d22e616280ed058522c61da88b1075d22de1b483b5116b3d3c458c513233922b630f884b096122ae20588aa80f30dc403c43ef892a1eec1fb90c508620fbc31085528b0707ac44885828f770da43dd46c182361b02454c49507ee46b41df88a89157186406948a98a36439a453c42d081643c2452d2c303d51746331856d05a512d6227844d0969118e23185d083673f5c70881b31f35228e8f98e109143070c17591ef20b5227e0e182eb2612416a44cd00503d1225624a854306d2170c98e8597083d224e70081b11c41154e2a985ae90bf113c42f918f084d22460f584fb03c9223e7d881af1c4d2236417856c911744ec2d7856d10c92226237846d15b9174620585d1103b38d410f47df95ca1f7c5748ad5103a2ab2443c225259922161d183971c290d462cb84b310860d44155488387fa1f3a43fc5e7246a244243dc3ad007e0ed243cc2270c260c4c14c923721a121de2f4853d0cad21d62b58c388f471e8c06445218a4214541da42ab86aa13f415548738b4e12c42b68d5490e31a5463f471f83861c7a437c68d18fd21ae2f2869f9792177c25940c986d2125434f83e3019244da434c13b240d219e1da83af09e60d72432c1c703d517fe33081c30bfd112e1b48f4f08960ed2431ce0b035e3e5238ac4870e290fbe24b83ee90c3048c08d8020898f07bc14a42338466131c3a846ab85321aaa42fc44f1f0d0a5611382948adb15fc2b6821e8c8318e4320825c90bb047c1f182c30115216629d8541043d215e21d8bc6818f0c6406348559e5604cc708484f8816174a425c40b20c521262bb9048908f10f46064845845a044a421c41f096614f48fe47758eea3d6a420c2cb166503fe00b800d01fd20fe21e89be907711145f940e981d2081241cc5e508a520de34685e5261a1362301c60309b120ce07591d08823173407584108ad715f42b5821e903f0bf440f482185f22082418c6f3204520be33190908fb70bf417d89c28d9b1f6c7c040f781ee1b32365c0f70d951afe07b86be8d8f03dc36346c381ee1b0a416ccb72432420a415c2eb0669209e07a8b24904717842f484b290430bdc55a481f85f22bd240ec2e12451204e3578c688e5b089c6374701852e204a362cce7161507ce37f87010d8a1cb40f9401f85e6007a40cc49b1031206e34685e510331a2c30184b08ed31da412d412b8e7e23b2074c0e902551b7e1538290825701cc0954147853a004a053c059014e1bcc3d780f705ce11dc8b181471a46038401686de90270ba4407c227100f31bc19b47ff8bce1a949a7441d8d5e11fc2a185c3083a146c20f44cf88ee1bc43d684cf19891fe61bc87db802e10423b2cc8319011c161598e9a866f1bfc3de8c73250a17e40828794866b1abc97840f781ee1d943ed40f7866a246c07b83370e0a31fc34a88ad121208442d6885e8feb1bc43bc87ad13b2415425247058e0a1f6a3f0c3170c3e1b4a07bc33701ed1cd630f8794889713cc25840f781ee057a19bc3350fb61cd43b243358fb61d943ed847108961bec67387f5066a0c2418187e10e0a21dc44881210c261e5219ac7db066e0cd492d84850fa51fd645687db066e0cd492d873f10151b262d081528a7f14fc2e1444b8fb611c419b83350cba121422545638cbe365c61c82f10bce113c2b785630d92114c15e85d30b2a0e6a3f7c60f0c0a087a3edc0f712051f662058d928da7126c36947d38f7a1a0a3e6c49907c6055a3e4c7ff263d1dbe2a1865509ca42a23b2c43d121d1cd621a891b00aa23f2382c43511f90fbe30f83ef08611b4e345859b0d791a2624d808681ef03dc0ae88ac8ce704c46f345938262458a07bc0f70d12232207bc43f01ed161e928859286630bec2c340f7921e03dc3fb833081ef03dc33943319236056c07b867306621f82339c47911c50cc61988673091e12ac35189148ce703dc3448673066220cc493843711ad0cc62468477066119ce462843711d10f4e1dd84790aea) (ReplayFast.packedGroup 6 0x1c542368487094a1de481388831202233c236886d0c3e1d2c1b48905029a10b2436c46d090e12943bc9027124a359443692848e2b1c544804883920206b40648929125a248c4978055110524be49481590f75248e494846d090a12943bd87af02b225e43dd877d124620444b4492d819206b4480892908da24b402a87cf02b226e2496c0c9035a2404494892b82b21c8a494c46d090e12943bc877b0f721ebc38a892900aa1abc85485572476331458449298e2a24a42cd8924925311b497e48cf890e10f4467471588da121c2528779204e0c1438a89278c02053a480c90110d5248e0ac882b12ad242e14e883092130c2c14d92f1056a3a6a480c0c9112e015423687cf10ad2326243843b119123ee4eb898b25ee2742478c5731aa9238617582a32309220e0ac897a8fa3275c3fd89d08ddf147c6dc452f8ab215744b241ad81920bb40d688830d52238429783f925e24ba438c87d10d520bb42f38c391f1631a414e82bd0ddd1f463e880fd1da206a40d881af1d923bf417a8dea8a5f11b429781ad10ae1f3c43548e1835a225a441c1ad0a5e11b49aa8857110621ae21d8acc896b0fe41fe843d17990b761c4856b03d607a40e382c302fe087a0d6c8e110f60b7406488e10d4a0da42978413096a154c07e81ad11e20ff443584850d061ef437982cb165123c677d80d9026a389a0d6cc0907fa0dec80180d701b239dc71383b5012206b40378fb091c314bc47082dd0946211c402c8050e452386297846d05ba1f944238723110f49443bc486b860e0c244ba47bb887a25da3d1cb0312f6294c24387648a5f032402a88970192022634981430f761b2405c80bf0d26015491c83110f4602240a1845505da132406c80d70546197c483816f0a5e090c82c47a38d2645bc15184c885bb0564064412b887a2b9c545820b18090326250815f0256032416e87a311f508ce00682328f4f13ec3d3445988e21162424c32d0bb904ae1e2812a907344ec478481b91c21c620a9c69d02a51ffe16f88868fe71a3441c47c7853a1ffa3c9c49b10351e2e35691a88c8f138432346a186161fca33ac2f31091158e34685628cb318ec3c5457b99361962202c31308090b062a887c6834f0b040d343c185e615dc33d42dd85ba04ac1a8c43d08762ee2064c0c902560b745da83ff17b50b761e092088257032433a812b12120b741a883f91346210c5e243518b36215a16ec2dd02561e4c06486751212166c42c846d07f21a844808926825719d43c980c905ba242c2cd886b02560bf41fc846d06a2248c522857b15a1248e1048a7086a30d44493412b87f22f540618c4f02562d52435c59b08da0fe4350886b1202248c17e8927901a2c72491c3f915a6082453c490b8cea0324484c3fd07f22f0233ac79301920b74484840d10b2242c43d8919090e1e3c33a8c0e923325bc486c20d129d21ee1b48543075a21ec1ae84f90d42170a485c85907fa154c05289b3090e054438187c10d063022484c7a31212182c06182ae9213030c2a9c5530a360aba46dc2f905f625da42cc2f905fa0bec4bd47938942057c1e0889685ef0bdc3c943c186d2125406183f720760f041f18081075e011406e412b8f3e04aa2b7c68f0b1e15ba33ac46d05b6116493c456f85e222241c7844f0cea15bc1cd877f1b25210e3cf92ba85bb0b74421843b16f9210e06482dd07f22dfa16ec4a105ba057a206c49506d24c7430587fd0b320abc206806d0b42216443d80b900410b762b480c90f460b744218c7e8f470da42a18f830f460eb446d84f90b8523f607a917a91db0c1c184896a91130bc41c78676896b30e440a84b5221121b608280a507dd0b765c3849907f20ff45c280c306d2154c1fb851b05b9210e06189048e574c0c855471d8ab24c7a281cccb14d90fbe1b4871d07dd11be07080f6849b0bbc15288308193032490441ed8d0a45bc3bf40c98e56030c62780c910da22240f6824d156623b43a18763094a1214575424da0e62c220f6c0c3189e166c57481ed049a0bdc55883d1148509361268a47042e2b62126c3d10eaa29320f6c0c315d2166c18e8c4f121621741268c7f03da0bdc55941ed849a222456a875503d9093612682f7087a2aea126c43d15fe210c56d40c98e560324126850308de41cc1048a8e8f032aa41e88bee8a07140c126c0c901861cac43682d90b361e041268c7f042210ec4828a7507a22eda126c43d12321cfc3d7824d17591e0616c82f9087a166c061878118fe0c8439f86f3087624145dd8ccb14ed1e061048aa6849b17dc69188fc81931cac43684a108e209343c090731212215c06488949213030c62786b70e3221ba3c0c4711212121425287810da22432484c2111811210e2ac8cfa8a0721b4395847120e6303a1abc43d186d0d468b0859706a212cc421841f0a7a0d5c06485c2849b21b4238872b0186313c18e890b10ba242421e892318fe084417c81ed8b4e16842cd880d16ba2ca48b088f302f6093467d84b10c96155c0f685029247166c488c211180924262cd8211180d240e21e8c0a8e571cac56148b794da0f445c6486f9d6607dc7d8472b90de21b4395890885574584155884290df15a40618c7f0b362414976486d924621bc48888b710da030c6278abf15be31dc481886b14a521b6242847110d9249621e8b06924721bc48888b70186))) (q (q (ReplayFast.packedGroup 6 0x25c23efc655051e0a3429c8db886a31bcc3cf83508fa71de43bd86f319ce332c3e98ba114ce2c4c14c890e8fa71abc415890912b91f4604484448eef42ac81387808bcf308c1e88a9687f310f461040c98de621045cf8c1f052e243a044c0c90eee0fe42f380890fa61f443ef85ad042e2a0a3efc5ad17d91f4e3dd83f987f202245c347bb85b209c23bbc3f924111c56352881487f30564044871507f202244d580c901121c5406287bb0eee1f4c1ff910d020a042c9398b4c8fa711c497e4777a5e6184c92887ad08760abc5ef90510eee29ba3ddc5e701122f6a38ac08911a10c0e37992ba844715745d74089811216b40644089811203240608c4f0bce088c3e8830307fa0bdc63b8a888607032404482230fa2030462787bb08da41ca119d1b10232047c1c48c4f027208ca111c5e7011203240ac80c1189e1f4438a83fd16962ec45358303090a088c6654715819202242f387d102b211b43e98bb114da140c2ae876501261c5437b47d3819202243e8846d02b203046278485094a1dec379881114b91f4618c80c1189e46c408f81c3245908ce089823310b91eee547891b16c51df617e8c768a5f0c4c86f40898112482222cc2d908b249e21a8cce71996296a044c08900aa14bc06485e706a226e41a88357890a0c341ab86a525e631a43be8c8113651df6236877b0de6339c4c387bb12f90d5e4e7877d1902051c3bd87e713110d4602a8357090e0c3423687d10d4a4bcc63483508fa311b461a876519022aac3bd81470de6339c5a14357861a0d5c3528c6924a2121c23686f10ef2339c6408b2886af4944243846d0de21de46738ccb19022d040a38aa2811314bc06485e701120d5c21e85ad13a90d5e1ab843d08da27344ca87bb87fa20421abc48506ae10f44e6876512c51df64e7876512c90d5e3dd843d13a502262f3852f0efa02241ab843d0fa6332c3d14357890e0d5c91c843d15521d946194357890e10f455387651861022606487d106ae10f404444b59b9e45f42ab857d014235346b08389017a10a2044c46d0fa6339c3ef810b094e0ff425a808918651f7e5bd8b0f0d26050a3e9c4870de21bcc813877b215632045bb435786ae03223e8c3570f77031400843578b5a0d5a3bec887090e11b425287e50969186e00880d70ce914be2f3861b0192015433383d10efa1eec4b38961090a0ff429787f08f771df402a8667028e1eec24288fb00a6262a3ddc77d05ce48a44d9477d85ce0f4402a848724521df455292510f030b9c23687f48efb0b9c243922900aa4144604472b82160c0447e461b819216b42f380c9087a186c3c0848507a20b9c9148aa08c37199c44f808d10a615644e690511865183e14b80128bcf167c06444558abe30d20f6c4f10b85050e24b83110d16186c30a814308aa07b42b581c705a510c640a844d089e0a748b085e705da21d4634860f057a193c43f851708610d462438b630e562cba0a6c5e30965052646e92e88193052456a814d019205241a883f980aa2f821a8c14911a1053623880c902b205244d5814d02922f6c3ee87cf0f820ffc3818895176905362cd814917c20d440a6814908762f7c43d8bb486a303240a481590fca0d420a6c0c902922344357866702b2053421d89a110da200a0a6d2bb0de61ebc21d86af029a458414e81ad90ee12ca0a6ccc50596155c8548b1a82931f440a483fd035a03240a683f916021df40ac87ad12ea494442143f9835a1f440a6814907fa03243dd83f9186a015446443f982b20ff41fc877d0f5a409c467805517a222544e847bb8fa605363e881cf02920fe40d680c9100a05342cd8ad3124a1abc401414d900a03243e881cf02920fe40d68159029a1abc4018ad122e61f7a0a6c159039e1eec95d87af087a0532402c0c90fa2073c0a483f9035a20142cd88830d5e200c1e88bd491070f444414895890e0c144938150900b03243e881cf02920fe40d6830702b2201435787df1006269c61592ba90070da42a190a90e1a200a402c159060e20143efc4850efa483c3d647d182920ff43ef87d115c9210e5818055087a2bfa3e8c7df02920fe406487d10b36294c56989250d5e22523e8c0c90fbe05241fc81ad02b2210c35789050fa2294444a8ad0920b255c44a896c8fa30c243e8484382b21eec421843d16091f7e0a483fd07f206b406487df120a01544918bd1186a05642a989d1014a121c18281510f3e1bfa491c7df0fa705241fe81ad0fa6301a482c7df0292233e1fe843d1809232621e8c308fbf05241fc81ad01921f7c02a86af02b2233c4648bd5112a2aaa464c055151e1abc02a83f9105622544d4879f0dfe2322467c0c9035a05241fc87df02b2233c54686af105622545a989a71203042c88648cf860e1f4624287d1029121b6357889513451f7e1fc87df10da220e2cd835690db0564402c7e5087a2f4a3f2c48510091f7e3e9859b108d1f4e18384850fa31e7c3e947a3887a2a2a38ac76107a90536582877d149d05260a68149019205644b7414d8192053402a8149110606b40ac846d0fca1de43bd87b90f5e1f743e8414d829224ac0644149829a1c542368487094a1dec3d78779204e220c0d6814921562ae43fd8abc8293032402a8149035a0c2c14d87a30fbe052443647a38616052415a82eb1d361e8a436c2271d362c2441887a2829b) (ReplayFast.packedGroup 6 0x1f9c0c585a30fe60b540e1815f01820c64102818d22ee0aa216ad2e51005062e0de87e703861fcc15087f525ca1aec401815f01820c640c5820516762cfc11987671661062e11282d51af6062a401cb0d06b22d5a3fac5ad0fcd1fce0de88c700211fc607a82df25fe05140b886f1253e079a3f3cb91164e2f6423a880d05f22b8a3f2c09f187904b675b815e81ef20ec21c8bfe802b1a3c07b82f1025a165400a47df892a1f66434809c837b06f42cf8a871446081c57147d3946e28ec3b38a2c8fa3084c10489ec8dc3030c37047cf93ee08944ff4777892a1dda2fdc297044e36ac2a3916b0a2a12ba08ac309022a43d2210c319018204e424e8c5f077610842fd4793956e2abc1438af88eff1a940054779887220ea3bbc3bb08d2102c26d47698186127441c85f081970304627849d18be047408b85f1013a3e040659081069e086a30ec17312a1135e1dd84d6884311a421085f08bf7127409c83bb01861b842348833218915be24692e289af21a424a85f110720dd42144433892e11f432f83bb07d221a405f809d18a6135a1f4c49708fa197c1dd85f110d216841ba809d07d2314c258877f081632ec2fd4429813a47721e3c9730a5e26121cdc2c5045610a2096c5950add03de2c7868f086604b430e839a81c302fc010409185b20bf432e880b0e7e0f1c24682d908ea0bf440590410f361c8439e809101c2409c07b81508b471a342d14765862e423c37790d08b470c6c41b844d0d16168c3f944d983860c6c179801101ae02f436d8891105e1362396c17d0ed2477a224c449029d135e2d084d709621dfc3ec471d843208444f64167838a48920b2c16502ce1cc237ec2e710a115ce29e85730b851b1623a8f0c8d03091c946462985e615f4278867a8c2f3f9c1cc8e208bbf070c18988448b9f13d4130459391320b1446944df8f6e1b4431244c98d2e492a253c6fd0ff5005661d80150c5111b6188823c88671a3c2c7859511110e6e30b84650736241a1fec0f516410f760e4802086a30a643964053886a02240298bd6808301048df41cd915e1bbc21940158b1e167461d831d027219842e385cf17920b440e68d4900290c7e175918483db043c086898c8257163c49c8577179204b40f6846480a70f7418f805306a20224095868d0b5a38ac21a882118ee2a12095c31f06a2022421a846d0b36129c66580930dee1d8460c83fd02561d9218fc05306a202241ee8435063e12842648793063a057a264c5ad0992084421e8af089930c7c5fa84a10b1e1a3c5e484c90bca177c2ca821e89931a3c5e485770b1e0bcc0af85931876232c2e381ed043d0f7602983510112166c1ee8435183616b41088af287bb10d4044835100a6166c2d68ae108da0f7439f87af0e3a2fd21eec2f910490d5e17c925e802b00541ee40c99e820cb4791405380a60d4404480c9086a11b45338357199503260ac8435019108f634c8c68819303240298351047a1a4c044859b0fa20a745fa83fd1fa108f61a880890b3608f424d92d9107e1f4c2438765094f10f454943d5a6a6301a064c05306a202240648159086a11b426f8a6706af1bdc37980930ec21dec2cd8b9d07fa3204095c55d07a90326250815f00a60d44044859b086a126c2d6812b25b22fd41ab848712ba082c4b840538192014c25384c88b271a3c5e4858f1876146c1c744a7886a05641a88311011212842cd823d0d2631a441d423d894e26ba029c0c906a20224029843508da2c4c5a384df047a1bc437d90270f6e15844cd831d0f26166c3ef8ba086af11b41ab87790ef6409c37986c521561a02029c0c901120d4421a805309420c443c9883a80a7166c2538159137a260c0298776894f121c25340c9819213260448d8a819310d42c9829706a202243c084c902b203243e78487107d0326044877b087a03222c9c3510112164c21a849f08da056458984df0df61edc11e90b723ca2e8434a87dfa5ee2e722c9c4350b261f3c240848713364b6441f47cf99021f3c3c0859b17391e0617587808f9f166c60c459388da1dec37984df05d6164c3c0c69925e1164e21e884089bf339c589435186a202242f3433985de070c19c84de87f30b1415b825c86af32045fa43518f760d4404483570b2602240ac84352562270c60e8c810ef21dec81387af21561fec5b68c2325e60fe21abc351011212841ab815f086a12142368b9d07fa32043e787650ef62b1453387af01821fec5d0801110222d1a1abc43502b21214236843d17ea0ff464087cf0ef61ebc57087fb25fa0d5a253c46d0fbe042c85584a7204e0ff43c08c1a86af0d5c4df47df96d6239c5b347d398360f4454847778ff62702340cce71305107605f807f01b90d462cf843501121f441a88159171d0d461a8841d0bcf10d45fd4593886a2e8a20ec435083a26bc4808b58883b12840af82ed06690d469588351083a10d49588b6d18461ddc4e1441d886a2e8c41585e686a310d41a8841d13362e845a3914d0f011076236843b0b26129420e89c1132225c43c082ff241d107695d86f30f3e10746658a94883b11b4379879f19ce2cd45e5829d0839164e3bd86f319ce332c340877b0de61de481390ab250a164c5b5468192ba0bac4e0890b13050d4623684a10fa612940af830b0d5e0cd414d882b18d20ad41a887bd0fbe17e46398681060e)) (q (ReplayFast.packedGroup 6 0x1f043818151014a08cc3d28bc485530aa40de923b181d0aa691d8846810f0224182848700aa021c44b87a5014a054481384cf0f46027c43986151095021e0448495010e0154481428b838207cc00a828b05521abc044829d0ede09da154c055011206f44db829d137226cc3ee87bd0f5e17dc174883112b50a2e00a8722850f0f4453242778876268a138d1610d2a182c2ca858f11e6087c29e864c848f156c1728850847302e41fb4233892a197c23e83e909ad08be24a924083f70d4419b41f59d6e014a0f9caad002a24540e0846d12de014c0de8ae915d60a741748901101e2aca0f1c07901b9040e08188e48383005490441bd88fa1c520abc4c11c9e354200ac01502ad062e2f484b0825704ac369415782b2050e6c58053018605643d292ec826f0c3c4094015802a2ab409b80150b360844594413780a604dc00a87bb086a2cda09bc499002a030c2f887a50412295c04f80190ed2440c09b83e68033027c2bc8e0d003100560298015028610d45704143802a030c3d2886a802b10f400a412b893e0c7406185f10dc21e9469040158256014c0a18157002a062c1088c18833f10d45fb418b8866050a0abc2f10d1a08e402940158ac600520a1c0530286166c4888157042208344d24157a2c2027c18e80c310ba12c42bf83531d85050e2cd81431516085c602414380a6050c21a8bf50293085c542414385f2050c18e80c30dc21e9408c811f013a0374041803f03820f9a0a1c2f9063a1b8408f8119013a030c2d385a111e61e94355873718fe037434387a104be192c0a184a30291050e16c83210e861d8c23884a526aa0ffc5e24121863a313c30f8121098d04ae029812b013e0bbc061849d0be21474445809f0af20f9c4788137885e0372095c20905b209c4547411388fa205207dc10b03e6052c0fb81f5245503b604f8579045e0062063c0c7110a185a063c391073a0e7c70b40bb9c420e2c70d40b592be18744c24079810201fc01040438fd63f7a008c1bd0fca06f4179865f0086004409c80790386030418c871f1ac21ca41028dcf01360e2428f80730ad6031c340844d22c901e6008815900f206f40218f8b025501e60de801100860bcc32f80fb22de04ac2bb8bc91532091c227844d029a02ec909813701ee044c15f81eb012e0f8c0768389016a036c2e180790a26152a089c1390226050c0e283e2828703b405a8156826f095c85781e703d20afc0a140bb829a34a40e281370175053604d8d448177071418a844d089e139c45c80bb02ad04de18a825703d2026c273818a81f7010c09580fb0bc617ac25940fb837a0044021812b0d1e2b8c0a682a50aee0bcc5c0817b01f6097415e82c5045207ac05a80970f9a2e4410687d281f7010c0de812b15c605341528577170205ec5ad82f301de03ec8578017033e078c15f81eb008606f42bb8b810f560f04235868f01b604da0f1c043037a15dc5c087ab078211ac226868f0022055c06c8137826e2e24504818f10c64af41e48f98829b004409c8043037a0bcc32f8227062a34a471a81c5029a0e3c0f1817b0c7a139c86885230515078e0218011062a06f409c82f3044e38d40a6838f0cbe34a40e2857703d2026c273818b0a3e2f8c02185eb0bc6004418a81bd02720bcc14a827722b9062e113825301f643440c5828a829b197c1798d29038a0c5411385770782113c226814d02f6139c0ab80bb1172093c081828a829b07a45c5809b215e050e06b81568023010c0de82f30cbe057c00881c300260c3425a4011837a057c0088043050e050c7c5879d0f8e10c414e87ab03c604a46cf8f1f1c7e245c1194143808600440af8287028606f48b781fb029a2f220a1c1bd028603da143c15f00221aa434981fb85520a1c0fd42a9956e2dbc10789fe850f2404601423f8a36087a008c01102bd07ee4e28973041e2542008c043037a247c00886a903f508ce5f38ad7041e28720fdca2315c6083c5fe418b802e2332008c65f00221be405e82ba825704ac38e8af7041a28d209bc721180504ae5638ba5041e2822021c04302b22c9c0de8043031604ac18681fb047e08944d88137012907ee60185ad0255062e021812b061a06f40e181f105e6197c00884d9017a0aec2ef882f05ba06740c583c721de2cfa095c1bd008604ac35285e50d3e1dfa095c043025607ec59381bd11c2056460182a9231606f4601865d127211ac2bb82f316b608943f841fb8256010c11981fb161a2cfc0ac8901130907ee095804303f60564154828716e224044e342a98f2625ca143c23f236a0a1c378934d135908fe5ab823f132507ee095823300862bf45f58b75231611d40ac822505be272c673810b0de2409c22481fa8467282c021412b837a010c179830b025615dc3548bc911960cbc2e1912309e217cc2e382a915f208cc3bc42a9964e1aa40de8bc90aee0bcc465830b065e170c27885f30b8e448c49c846b02b208cc3bc89c718e2304a119c1bd1272113c831412b80860564095818b16762cfc4c293111662443491d81050f821c0c6b280a507de10fc58f418b97b226c423a818b0606339a0c5cc03025706f402186930256002a021c7e700862c540de81c30fe62d242d68bab02be4b3c0608319173608cc1024043837a1f9c0c5815f0cea0b8c021861b038604e4060831911d61c7a0c5cb27037a) (q (ReplayFast.packedGroup 6 0x14a0a1c0b3025a303c029847d0cbe02cc1dd822f092a08cc43480b9013a0084840834f10ad04b605985e68257014c250812c8167166c2d680b303e604ac0438015028608444c3414388b204ae05983bd010e2c42059c12b00a602cc34a815307c502ce2d6814308e2203417c8ae505961bec3db80b3198a050c238880d05f21bcc3bd84350b6e1294240819f00a6030c2f88ae106d221aa0cfc14308e2203417c845912dd02ce2d6814308e2203417c82cb0de61cfc4148459086a014c09580b3064e2af41af8af282870ef40a182cb0df61edc0cf8cc50aae1bc4813843500a60ef45c98999171e17dc2b08a65168a4bb4761834d1159067e029812b077a02cc5cb412b8256067c02984a1018610d41f4883a833f10f4238819f0b5a236c406419f877a15a2095c053077a1284095819f256612841de8053086a2fe4095c3e3063a04aa1f7c6bd0e950f8e90483bd8b5a0ef21eec3110b52070c175905b057222321dec3bd0d12014a1dec087077a0f7402a843516490f7621e8b2a877b05641de80550d320b2c3789027086a38ac4d7856116b10ef61ee815905961bc481392b3094203dc48a83bd13690f7621a82cb0de2409c481869900aa056471589c10ac22daa1dec487060a05440a78601112d0e6e23e865f25b60eec11787de871f032c0af436f856a4b420b5cf0503623c3a0a9c15302d50d4604f858105e64122193c9790422273a187d0b3046103860b380e085cb0ba42fd42dd858a1a0216ac039250503de22280f6856f225c83e41cb85f6072a154c09b05b908be05f822e8517121c2b7426183e62aba043c235010d059e04b8166847b113442f423b9b7a0012114c5d70475088e2af822283f7156c5f841e3a04e31043d241cb86120c1456441bd9e7e105c800419d8e0a0d420c0c8f71505046e2818b8c8113198418d8dcf05de027c04482b90bfd022617781c3013e026416e81eb1122072c010401380a6128411a80870112046c0af82ef03860c34009809f0572207208dc05304c2060408d8235010e0cfc0de819d09a60a5c11382e9100e211a0cec1bd023608d4043833f088a06742ce830105a906f608d8235010e0cfc04487228303046c75b8235010e0cfc481411b80a60224250815f023608d404381e3030230240f181bd0236301c5448089136608a417481fa84532d742b09027099d046e11a808703c6046c0c0c30d0479046e08d8181086a2a120c0c11b0bce046c0c081bd0552356208dc18102362a3c11a808703c60a7417481bd0516089c11483371b1e1ebc2ea8471151a0b9c334428b9202297a08dc1e322c2060411a8087037a0a2c08d8c0f0bee1eb4813856116c5046e20286130452087c332811a851706f411a808705160aa60d685f6851710ec124c11f178908a617485e910f1060604482490112256c0f1828b011206f40c080ef0452458c4db42298df61edc2fb89b6830317a411a8087053a0ba404491df04be08a40c080d10f4a09da145c1e322c208d426d8086837b014c0f181bd04c302249044249886a26ba0f1c1e300a509060d884b883c7078c22241f9800a06d471341e3846a021c08f88968133072405b83bd0132022a0e5c0bd073506ce06d8d50833b10f45af411b844e0c3417484af0f2a06740cd811b039604e604e8008823f03143d24119864e322a089c2270a5e000412d40898112014a074cf41082e400a044c235010e167c11a80870b5a08d40438319011203a406082270532441c3558c5f093a17c408b923d013a07e40f140e986de0224130830f046a021c0d980c10516044c18c8119023e317c93180e908ce42bc44d411f863204e41208249192a13d46b49179023d0466060811884c30c3c11a808701120dbc0d9828b0c9a0aa40fa8f8918be498c11582b704c10aa632680c1053a0c648d8838f248a0b1415b83c705520b9208fc58507cd046618c91b1023e04641c79245013a0b1415b80dd078f00f42e543c191ae38a21c7c0c1063246c408f81190f9a02740fc436f81120a2c329830f846a021c04485e90bc2136a178cdab1b1d0b96976935504324ba2145c235010e16b411a808702b2128414586b884c3119c857818704c10aa618c91b1023e046421282a9069e0eca158c03d1d2d0aa61ee922c8113022420984448517197c14540e9858a03a2044c159046a021c2cf82a901120ac20d9c0c1063204e40e182ef013e3584394408989421af411a808701820c6424c80892362313c08f8119013a07e43e682a50be2453c44b88bf06de0d3c03c81b3240a0f9a171d11903310b760e182ef24fd0aa6029865f046a021c145c47d0197032c21041f9839207e20fac4bf097618b2043c435010d0706330849b2379021e00a81c1010e0a2c4d781f505d2166c158829d0d5e31a415e8d5918de4aec5fd428b83e60704043828b05520ba416e82b1053a2fec3ee87bd1062356216ec46d05610aa63f28052851707cc0438a8504162fd20d6c7af2575054e29e85710b85021e14581c1010e07cc182815305aa0a748b086af0359054e04480550d3a054c2b8853f112d021e0f9830505d2021c15482d505ba215c95d910d08760d440858b4e85bb0c14044808705aa0a7424382e90f4a02940a886ff204e1c0c3e084cf0d0620c454742d58112121c42388970e661e92154c08701120c14243843b0552) (ReplayFast.packedGroup 6 0x86e177814d02f6032e2c981e4802b05642b880150183084410c8452802b19d423e85ad0cba005423b80c10672086c2ac89ef090d030623e865d0b5a19d423b870b0436128a00acc5f0632070c50080730b56059c24e80c1013e160c2e880150ad2155c06582fd08d61f2425146758cea054a23ec1590cee19d423e81c324c519de0ac9321127d19d610b81590ae119760ac801109a6086421d421b98be0c640e18a0100e6059c1548015043602342ff90408b07027c2f880dd1d860e9c329414f85ce160c0a7446584220242053d23b221a44fc05387bc829f123432e814e8747001491093271c0102ee05d839f073a0e1470e40bb81760e8c1c68ffa852b0c5c23282950dbd19c646f82928b07123433c437d9e7a3ce41be8f3087873ef47e583cb1cc1025e5fa84391809022e0e2809701160f0c2c145cb81de106a26cc0110b95133e1c488ba88df156c20d4455841e082c224442182b60564267821908410f760bd8898829f15640a7419d8532089c39e819d0e7d0b26353847b095509a627b825a84b310bc224855d0ab610c4388843a845311e48ff412f9e4e3b6c0978e0e83f737b409a8eb883030604114855d03f508a622a8bec82570b2400082588113004409583650aae11dc044814713c2147a044c1c305d6027c0f2817100220d94173812b0aae475426c8cc50f661c9c13486b301120f7428f82290a4509a60e182eb013e079415c812b00220c3419782690a3e0d9495984d882cb120c6a8842082a3230439f879f1fa1053e17387fb0836214c3d6802d204e05940a7846f02a1010e35e80428a5f0d9426b87fb0a5d19a61c7820f077919967a981af1bf1198e15a90f28ca7027c1f39195268d18f620584b088130e5420440138026369a30ec0130f9d186e00987d08023004c008461780261faa204c013081118560098b388c0f004c6cf400b8026002a301c01324f917fe00992e48bf7004c8c145f7802631e22f5c01316c9179e009883c8bcb004c52545df802625ca2ebc01315f5100e00984028b97004c61345a980262fa2203c013080d110600984408b4f004c5f945a380262ada2d0c013161916560098b708b1f004c5b9458580262dd22c0c01317b115fe00989b08aef004c5ad457180262e422b7c01315c515ae0098c008ad3004c6014563802626ea2b0c0131735152e0098c108a7f004c60a453b8026305a297c0131359148e00989928a3f004c4c245038026267226cc013138d135e00989c489a7004c5d444cf80262e0a263c013174d12e6009887c896b004c52c44a580262c8a251c013164d12860098b30893f004c58a449980262cf2243c013167d12160098a608903004c4af447d802629a2238c013102d119e0098a2c88b3004c4fb4453802627b2224c01313c511160098950887b004c4ff443b802628e221ac013147510ce0098a228863004c50e442f802628d2210c013142110160098a368803004c20043ff80262b5a1f4c01315d90f8e0098ac6877b004c57c439b80262ff21c7c01318490d9600989c886bf004c5d543518026272a1a4c01318510ce60098bea863b004c617431b80262bf2181c013153d0bb6246878e85970bf40ba42b783864c2482442778e0612348e0426789de40da124c47b0d4612aa0d0c6630cca087a087c5430a8214ec34b8383049206848c98819089e0c7418887fd056e09dc13382cb02522d140c78f150216043c4cd42cb84ce083413b42678a82150c34b9193089e0adc1c1853b049206844fe87fd0a82206418e81290ffa150440c82bd04cd09de2a085430d2e464c22782b710320c7415e824907061ff4094853b034209dc55942b78d2e206415e82d70c92174c25842778ffa099e2d085410a76087c22985d30bc203f413b8edf1d96099c75c4277826204d44138f291bda0ea43eb42498d2e180c124408788f6021a124c31b06c908ce27a854684430acc72941d7910207540eb8e4683e7004c4dd89cb213e25ca0f1c013177d067e04f8cb682a7004c54340438026163402140b5802602d20a1ca290bae27d2096c5bb1149047e30380d28167124423440878d4619c2029c55b0ab2298a00ac1c305de0ce436a81e48027004c08f80530166005421d8086823f10d459280b385961bcc21d812d00a600540a180b30e16047c95d8b7f02b209da059c053002a02cc08f885682870b2c21a80b30942179c3858303127e05644d7412d825a10ec029801504923562096c015025a0c34176805306a211f40a186a525e60cbc33b900d01fa19242ea82cb01ea1bd47648efd0e4e06dc3ff89fc8287014c00a84a1088a047c15b412d80a611f432f801509420e3a095c09f20b5021e08f8b1c802b021c0ac812b025a1214043801505be34b4561412d825a04ae0958307010e00541a482208257021c0ac80b3010e005416586f30e7e0d5c5cc4087825625bc0a1812b010e260416586f10f721f720a1c12b016626e2095c1430256054c0f94143825604b60598aea825704ac09692bb0de6458c098910c825b021c0298487060a02cc0968b2f0596215c0f186f08257050c0cf80870256054c596419f88e2021c21a819f25761bcc6738b2c833f014c23e865f08e2021c1dd819f257608bc24a82330de621a405c8ce7013a0084840843b069e2c720cfcb2502a70c0c1654143828602cc0968c0f0736))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc1b085e30ac9002600884910312002416784aa801306b415680e101ba0a141a4914500ce01ac004813108f90d2e513821917290d2615680e101060372198c3b7018e06b2180c4370359038606c80e1055a0ae4142801109220624179865f07ea0fc40e484691176144c207886485ab2e4c5fa8c090ece3012168c3cd18590b3e00886a3031218a47ac42ad8022062417982cf20ce1a8c3f682852416036c1568f5121260eda156c0110d4606240d682ad0c52031a167c0db05a20044351857d050a0b3c156c2ad03590b4636e8010859f00442be920b0d460b3686083b6855b3d6406342858fca0a142be835c850b0bcc00887e5239e1fb2141c00d001e1c6a13ec30511f909ce2d8800b062216c463485ad0cd109b648f800a84b706d42244247a566175a11bc0f514ad050e2c68a9b02863b72116c0fd0b1a185c0c28edc843b0a64166825e81770ed405d81ac8407056c00a859f0735078e1e18e5b079239720e4c3b1090606b60d68b7f02ba078a0d6c1ad043a080c21081c9046e08b442687b70da20844312896c845b08b410181c904222b2a11bc20303920844568422d845a0844101422d840610840e481e312da0cc4568421d8fc6078a101cbc10b3606b20e4c5ad035906fe379873f254506b65e3880103c6056c4d141a785b613520cdc44f08ad061e0ad801082ab0554008418581ea128a004c0091e7a3cbc1c08f3683071b8c00841578b72404a0a0c27d00e6469a081c2270616040a097c477048e029a095c6a70f19044e246879a81630b7c16c849e80bf0c0439881bf25a900261be8393070e3cb2000c15d0b3e017c0e1800905760bac0d3859300020c340628187040a0504142405f834e164c00085f901621124217843505ce11dc0ac855b0cd6017c22240b182b2044c0c1829b00020f840588fd7037606dc7088e4f1ecd02c6089800103060a6c1f081570512184c0d38593025e212406c80b1030a185405a82150b6e04ac181412f802248bc7ed8e4f033604ba0c1c1a7022600440c141a78002187c30680f6833709cc30141978c7e0b3a000c15d0002164a0c4c47b0021013e3ba81a9009d061e089829b0cce060e359800a8003199c000829b022603f42c6818302ba185c25180f51e05050e0a18a2683070cb4000412b835a3312000c0010226167c0954165909e08c4093412b82ba002a07cc481221a0c0a000c12b00120cac00040b388f20eec059400986264832000c15d002204ac0898001001e03e40048189030605940c3859f0c05061e7e981b703763d9401e8e0e82cb060c0c481650b7e077c7c786031eca3f640b9823708362a320c1c43b08920f44218412b83fa0692004c001001e027400480f902260c4c417812b04e60c4c102882f078a0574008811301ba00ec16a8081007e16f426182ad0306078c0c3852b0735061e3928fbb1cbe3b647b1823703a60d2a0c1c43b089211649a1842e82570004007809d01f205740088159022603641018291020a09cc09583e701fa0d3c1a990770f8a0fb42fa815704b2277409f412b8aae16f426190ff02ae01342e5843a81f30c4c0e182bb071220bc44884da8003044c000822d01f200840688099050604ac1c488a0825705740088183031204ac0c3815282570624097812b0b7e180a0c3c0db03ad059624c84b507a21292095c849025e10ec224855f086100060d3815d002205641898113051a0a3c10181fd020a43e4168882f0cc200040a0813f032e175410e812b01b6212407a838e827f147c886848682571754156813f151a3b1425a41138c1e0ba414b891f02ba004409580ef02ca12bc3ca81fd0226175412b81df071e212401d90ae82cb057448f860f02ca0a241a481528227066c113825b19fa044a0b2c12b02ba00440ac891f052e089c174860f06264544071851b0d0a072476391051946237c671825b00ea08142aa81870d6618fc1f2850102c9061e34286af0c4612fc0c341c98d0a0c4c8a88011044e184c30c84250d660fb42df826d01b200ec10281c910c109b61da81650a024b7a095c2e9123e089c0958641052e0574008826c82570ba414b8be3025612bc0cd88f903fa1a821c7c0cd087505961d98164869316a42cf834884db089c1364349852e089c3ca815d002205641748349088a135c2ad8193083603bc32091df08c21aca1a4c2270f2a0574174838f0d321904077870108de0d221c7c15d00221acc39a838f0a960854233438f88720e3c10a84048b5305742c9c0110ad5136607a8b2888fb11f477183971ddd11f61c5837f1dcd0d7e78381331be90c1e0ad801885f30bdc1f1830706bd0bde17e82f9063500660a68011002a030c0ac857105ee11f426c8499003212761ac85a88033167c00c85d704122a3223ec2f702b215c40a683ff8dca128a17bc1590ae2030c627801505ee166c2ff414d829a054600a839a829b166c00a80c302b215c462785ff093a059c0a8834909b20b2c1a1808d0aae08840a687cc82a3030c24e80190b3e313c0ac85710e3205448b0859702ce0bbc06184b3083e05f40f3814d057e1f320a8c0110d6e054423e82a51d45054600886b70b46175c1ff82a502a100663d28018893b127400a839b0b3e15ba24ec1590ae20834104844888fb1adc1528f9a86330c647dc839d1f750c661cb83911f91032e17780cb03d1) (ReplayFast.packedGroup 6 0x4861e182d103c5014e5cb805314d6156c1118bda823b04747f783491c31047615681ad1c4d044e08e8c0f05b2044a08ec46b09be3ed208bcc0d034e302a07bc3311ef60dea052c44d089e0292061d06305021d1a052d0eb084d004e0af80130406062a009c15f062a006400981670dc2030c08e811709ce0e2406e807911d20a641634013802603dc18e849905fa029424e40f7862a004c0b382030dc2030c17b811d022e139c1c482b10bda07a2052c0ed01490306177872c80270f5400940b192b24a8a009c593016203dc060801307fd030623b86670a06099c09040b1816207fc07b80c1093e4acc26340c1816207fc06092ad25661bcc1de873f06ad030607b84a281630e6c00a839b01ee02c433383ef0182140c009823c818311dc060812187c6127c6388560816302c400884d2816303dc058801306421cf4813801107de10341b240f782be073409080f6881b175c135853e87df00741f7428f865a0a3a203c015080e0ed2204c445041e177a203c10b0aed09c61b2810b0b1d09160088185073615ac2bb84a308ee106c11282710aae15642ad81710b024d1c0a941578b6e055a0dec5b70489050e07e814281a306f420c84151e6d020e068808301650bc62a186ad0f1619542b9870d047d08ae11585e105e1100e2df91f688033abc1b08ea687f739941b08e6e848f0ef4123826087e343941b343e587ca0e121c7c76b071d0fb60cd844687cb43341c643d58406057a1e3d0cd071d07d632781f51b1d0c4e11382ef0572070c1548f7706261e9c0f2433f992a1ba425b9068863f101421a89e5087906ae1e3825c826f04dc1da829d067e1abc63481ab0ace0af471785bb0443195c11f8654835705742c9831f10561abc8379213044242a42ed808d01b60f941ea8435035627621f2c43d07ab218c15692bc87a3458425943c781ce364a1dbc6af0f1642a42a8823f08fd0ed6165857f02ba0ed44cc42cb8afe0f444dc83b712b60b2c1ea43b78afe05744cc83c7076e26aa1eac15d13310f462bf859d12de05744868998878f0f1c3be89b8878f1674104896e876f15fc2cf896f076e08244ad43b381b24be2165c009136e0bf41d989b712421edc6628557059602347bb8918876f11e404f857923b90ed64d98219129d0ece372898087633ff416e8fe88743111491d8434873f082c2f38303014e12021cec53b06a209ac18d439989e63d6211fc5c7047d0e5e73684171c8108e62488238872b0bbc0f5437b91ba0b341568fa103523db203ec37b00f90e4e1bd852c87230dec298438f86f6100a1c6c37b080d0e2e1bd9180868b0dec1a2434786f60d1a1c3c37b08810d9e1bd8366870b0dec871438186f642ea1b1c37b06c50dfe1bd853486fb0dec20041ad873206b21b0c39703590d4e21f81ac86970e540d64349873e06b217fc38d03590bce1c581ac85bf0e140d642dd86fe06b216ac3a103590b361ce81ac84e30b7c90a4103852e040a133c01d0fc1065e3428196848b00ac20442338b76099a0e8c51904650646211841082ff06248b2414d979e004207dc2ff01f5028e46f90f880ab00740bf8b9c803b06444a981d107061a5c0a684970c1603f416e84ab085611e4889840d0b3609c48e781ad243e007426c805501b608849268a8904760f541c88ee880ab0b3416a401d83220b7424b8697095611e42cd8271243e182c215838312a60914092801d081a06b488991cf029a03f40e882bf0566132402a80a303d60bcc06d83fd06620fec3248fd085e707ac06d87410661028e2c480a3249a0bcc108831984162992179ca49042e08ec1fd8ac085bb1f8c0c842d59dca0e646f442cd873e0e446f342ad872206b2138c19107061a5c0a680550c160a7c328423d8a3e1b941b24191832201540af41fb81b2112a0c8c01510e20e6a0c5c61b0bca0834224414d831601540a6815e8317182c34b818b12a60e0c24b823d0955062e305869704e2074415e82b322c2062c08785130a9217a42e7418b831619320bfc5ad15ca08345124151834a064414682b51149031e3518010814b056c0a84083881e136a00bcdb50009003e0078017010501360fd81310266379200fc01f026204d46f8401f9d7604cc6f440098022002404d920b055a18bc0bf81e90afa007c01d8049018d007e00882f30012026c905815d055a18bc0bf81e5057e007c0f4815b09220624026803f01ba029416682a7095619bc1678ebf1dba18cc16a81b51bc90b56515916d129d0b3e26c891304322a6a166c0090136004490582ad0c5e05fc0f482f303ca12440c482cd1139013600882f30012026c905815d055a18bc0bf81e90cc612440c4804d01020b3c15383c7059b19bc255417f807a05fc02580c7859a031a156c0090022056c248815d24160ab40bd803d0096092416a80c7835a153406342d59e9e2cac5ca89b50b222fda156c2f300121f94008809b02b6057490581e5057e007c14282ac859f06b42a68318855b30146068b9517ba11944da428591860042070c3fb03590026008849102ba482c0c482f3050a0ab400484ab0fc6092416780e10cf60b7416a834b0022482c3f2815d055a056c3f1849104920624255828500120bcc16780e10cf60b7416a843917f62e3c5eb8465135d0b761b49116859f12ec1b590c10759038615c82f30cbe19bc0f4822105ba)) (q (ReplayFast.packedGroup 6 0x48e07a804f05d6048c07d807b01460e6c17a8151058a0afc63486990c8a056412e80ef080e1bb20a8c04f01ea036400d82eb01b607ac0a8832f062223520a8c0f5009e036c17581eb01b2006c07d813f8d322352091c0fb009e036c07a801505d64bc4185829b0c7e069484782f503c903ee07a804f01b622ec09140f581460e6c219821502a503ce14d829d048902d6097843a811f3d1c3258f26809f0054051839b00260044027808f0002101c07980b5063a007434c81291e3a37cc0d7843a816b013c05a808f0002028c1cd840701e603d400985ad0b0a05cc19686450656017c24381470606156c20d80ef07f2097402688c50409017e173865b044a017c95640f58c5e028c1cd801306a21a64139844481e7028c0098011221a03cc24082eb0036022406b82b681e7004c008836501460e6c2ad83d910a5023e02780f302da0a6c07d863f0522041409b808f095e04fc05a80f50836155c0a88f8e827f004c09f41378026004409b836481f7028c13640f3809e02d4009801101e6007434c86070252342c6348f1d1be606bc22c8453088a10f407d843a81e7013c05a80a30736004c0ac8173065a03cc1cf815e811f023c09740f382b2028c1cd840701e606140b8808f05c103ce0ac8013121e1bfc07985df250a0c6a079c0a302b203cc097418588ee028c1cd8013080e061c886858518aa121a097c0a30736004c2228471025e114a0b9c0a318d2002a05ac2bd05660c8c188830b064a02d40ac415f8bbe0c6c2d185e5213a4182097c12f08690566009801106ca09c409bd10d063902d605188e30026002c63787bd0741013e05a804f025b028c008843b080a4acc22c82e90246095427884ef24f609642e541238146430205ac04f01464264047404f865a02d402780a321310456009837b014603ce107839a816b0cb405180b5218213bc27a80a910a638b47c8808d1176096a076c32d0146002a05ac011087502a6008843b01460e6c2ac855b08624d1c22440a3802a166c0ac859f002603b405185930c0e02a414e80b506ae17ec09181150ac6128407985ea822b004c24481150a4623f42d04115831e0452091c01306a2121c14588fc822b09bc63540b58026111421e84350c3a045423340a982b203b405186af015204dc1748c69057a02d429e822b096502d60ac818503e902a60ac86af0b3e028c909859305c202a4175832f057e04b41e385c2815302a4051c15901da1abc2cf8013061620ac14d891f0246252c08288df01460c6405a859f00222a341c485e5096a0a2c13e40b5802600440af80f51d7e02d417b817306120a2c8bd843a82bf167c1d8826082470c2c19a829b02461844357891f210a4d1414480ff0099048e15a836f0dde0a32076c59f02b203b418583350536184c15a836f051a048c84240ed82b21abc19b85bb02be1394076829d030a193a0afc3370aa20564357801102be04dc14e8c690b160fac27d88f482bf057c05443c789824b2c6a8415f82b20cdc27185bb0d5e19342c982e708ee0cdc2ab815e866f056435785c30a7a14e419b80a905d6229416282bf0aaa118c19787ef043e19242e9433782b21abc2e1853d07a103b607680a98b26167c17080a907120c0c24280f3096902a6054820704c102a6009820702e602a42ef42e18026111421e843505c2116217cc01307690616411815882bf175433687ad0f6a409c36792ad0026121c2d090610a3d05662cd856900260ed40ac815f120216520afc9e50aed0566008856b002a033414b82e9044e004c6378159066e0ed20acc59b0ad10336008861700220614066856a80330b6c17e83211a5a1cfc2218dd0802b057c009c159002a15a400982f90aee31ac00c85a685f3164c173801504060be43e186d1064215c200ac0150b360e6a18cd1e72582170a0e6c3c7070902862b8815b076a02841f781cd173102862b8815b076a02845c783191732161c5cb83e307bd0c662b8815b039902862b8815b0142073618c8cc0814315c423c91dd0aae02840ad83b517320c242c382ed172e0f4c003800917260734532820b15850fbe2b88587172e197c1dd8479092244340868b8f045e1f621f1c3b5061215c435191b717290f7e660857087b3023453e43d58f5607a427c903686330f542d68319158615c43488b97092619841da809f11fe067c62982b907b2263c37f826b0c7a2e3a18cc5ad158615c434d831917250f56254857087870d2416f82ad1c250ef61de8db1239a315a1dec349059a316a0a7c309029d0b86246872a84431c3411040fb85c203ea02fc05f0de103ee11280fa8763081c22c438982b212021bdc5a3077a0c6c4f285de86af114c2d182610636056407985de81530c6c05485a2830f148c62a851e802705640c38667002615c20c3c1870ad50c5618085a682d70cec0b542ff879a2f6a17bc303086a05cc24342d185a205a406d81e905ee0ab47348f6f03a6277c0d48fa31f7a1b5c0a08ee902623cca17bc1e9047600141f3800f06a6044453d89df15163bd40d482371f56048414c81b885a30ec415682df1fc90b1e65081b10a6d0ac61ef87d880fb00a40da807c84b7074c12d42679f7206b4705423d847a385417f8fe0847b06b416e8e1a8447266c0858b4683ff49445fd405180a201f20f1cff7079a3fba0e6cc530eed062e4f5820913bd) (q (ReplayFast.packedGroup 6 0x8a4095865902da166c07c80b50116175408e812b01120b2c2cf810502d2036c2dd81e902262814561820714c908a609586450451038626c80e107f908ae060822981da045e1a9808901160b2c08b8b94844b03640cd4221878608f20fac8a724ed07ce0fa82cd03e507d60fa82df055a3f8a0fac1f51fcd07e67dc83611f9107d616e8ffa83e70bcc1b08fe083d713dc11041e784ce0ab41a48e0683cb01243cc409f83ca0b7c04f41e59f720b747e241e1879e2f6a005c2c900150776114800a83a30bc400541b387da002a0d2c33f0015068e1db800a8107020c005419f8472002a0cdc4030015065e39c800a831f1ba40054187a3ee002a0c2c283001505ce0cd800a825704ac005416fa1b2002a0b6c42b001502ce059800a82cf23fc005415f833e002a087c10f00150576124800a810f021c005415b8f16002a0acc82d0015055e4c7800a82a71fdc0054151a072002a0a5c5fd0015051e46c800a827f172400541378706002a097c7e3001504b6268800a8247312c00541199982002a08accb70015040e648800a81ff1cec00540fba1ee002a07cc48f001503d6248800a81db1a6c00540e38926002a066c69100150306356800a817b1ac400540b78d2e002a05ac4ab0015029e254800a814711e4005409f855a3eda04cc1570c42402a04ac00b0922136c3d8830e811f036c198408b82ba002a044c15b001501ce1b483ac80bf265c2ac899e809f013c8a58df2809f04d40998ebc80873b9c0988f30803713bc3df4017806e3c2a00ad05d0715004e8c9800a8023420c005c01b002a005c07a80a30026004400583650a3e022494d852e8017005400d8001061a002c00b80f50022010c24c831d0b1e43bc112818d0129010e00a801b00020c34005801701ea4144243805f0b09006e2b7859305f2002c00b80f5039e028c1cd801b00164ab437887b9247615a200dc4b9014e121a005c0430036007407a800b0f02005c009801106ca2e5c24c85910a7d010e17c80430036007402785910b4d013e07a800b00361e0400e893e8087006c00e80f500161e0400b849f123a128200dc0170199002e00b80a30022002c00d82a10085006e00b800b002208b400b80ec8017002c051839b002600743038129002a1a6404c4017802a013c00b800b00360a5c18590d111ca436c64280ba803701cc0ac808b0036028c1cd801300221bfc38187af0f821fec297923b0671022e039801702b2028c1cd8407025e022c942820f0635013e039801701ea002c0828137025e027c48787bd0dfe02d402792310366023a027c01b009e03d417780a30022089c43080c10bb20f7205ac01303e64a141ce408f81ea023c0bd80a3020a005c09b812f0016004c09492311aa203642a98292813f01cc00b8105026e04bc14e82970229022e051839b00261022039c073020a004c051839b01ea15fc00d8017001600440459231013e0cb434280b51aa2114c21d8431060a243c2ac86ff10a6250c0a540b581b2004c8898293055e04a204fc01300e6022c094849722260c4400d80f50016028c008868b084a02ec06d91430526038c1d686c90a02032a045c017123e0a5c0454073862201cc48f82970d0a4342039c0a30736101c06485b900e502667a185b90191023e00d80f505de028c00881e90cc609a444c401b802a005c008808f08da02d417c801700360c14184831a8037023c14e83bb01ea002c04c8653062a12548b0856d06e60fdc0f7801a8133023c17c829d01ea027c00b841d013202dc0ac8137020a040a05bc28b002e03d448787bd0dfe311c29d8cef07d1026600583b30f49023e0518099011e005c1cd801302b20dec107812e8133023c00b921301ea027c15c82ef0016126c1888433013213046a8817d01b212c42c181dd1ac1026604780f5093610cc18880172426027c15c800b065a0f0408c80d902de07742c1408f802e028c008891f052e1acc045c6850ec901ce0058f43065a3c92027c16701e9006e06c8d50802f03d417780a30022005c04c80b70115005e07a85ad0146004400a81470d660e6c0008407061a070c0058013002e02f48bf92451be63d0c0dd831f0889005e07a85ad0146004400a81470d660c3400082a903860bbc15d8533245a0b4c0f085ee8017006c28c80a3002a005c0278001034636e403980ff001614646dc934501e501ce48f863f0f29013e00b80150036146400981b92022453c3a8830d001a01cc0278f5f024603ec14e8c690c7e1a64216860706be023c0ea80f88247028c008854e81f7006c28c875100e606e400b8015014603fc00580f38c960132027c01b0a321d440069011002e005400882eb028e2284962809f0465005e00d851901e606e400a80a3009e48140e8839b065a04b485f85b7002d03ce0518011002a0e6c00082e5048e115400d8519002a00046dc80a30022013c3598311240a074417581e7058a065c147404f80361464051920503a2005402782eb03ce070c80882e5001502a61c7874c809f006c28c801501460744902804f0402151c279839b0022115407982e5037202a430184071e8d02a6009801107ce0234054885304e23d1a054c0a3073602a42db81f881e700441518001048d013e051839b1fba16dc7e8401b802a03ec05180f301ea013c06c801b05d603ec06d812303d2079415f813f065d) (ReplayFast.packedGroup 6 0x39426d41098a26021c119800b0a86043c04080db0a2607a408582f5021216ba05fc0bf02dd045606e81e9072a0fd474383ae819f0ebc433809b07a9030e76a8ed71db217dc74140c19c0e04d476940198b36006406090a90a8607ac0ad4019818204540b980c3022e175408a8299018242a42ab811d02aa00640678b9716320b9c4f840cf8032045c06090a90baa045414c855701120b6408f898b166e04849548477019d047e16c80c12152155c0448155023e27c44eb82fb0249047e4f88c228033030485481170baa045414c8557011204740aa811f003204fc40089c0827f04540448299018242a408b8155023a155c2ea811f0032048417e812512aa167c1068978824b4ca4235814682430554596411f972e11dc173866d0f5a1ed481386cf255a2c4c33e897e822f045414c80c12152022408e817302aa04fc08f85f90c26184420f859f002611ac4778117104e051437887b902422e8c54b820915e9048633f881f11d9045e1da810d0916072c08b8c0f11fa2cba08ec0c1053642a40ad84f70345045e18482770cf9045606081150a8642a408b84f900e5045e06090a9032e0554090862a822b03d4044814b022a055408b8121023a303c1da912d17f104760608121022e42a42ab808b023a00641da912d171d0476045811d173104860e880c10a861c34854808b02e6138c09f8e4b0a3a23cc14f411d945608342cf8aea822f03048548557011605545b08b6300322d1208ac155018242a41f584cd0c5618b427b813e82270e1c3b6838a8223090c07e401589da00540bc410b83d23ddc9604109838e0e52083c177210e0e4207fc1dd02ce130a07bc0ff22ce060a076c3bf043d039694481aa81c303e405a409f824229ea03ec9e7041a084c52840699cee21bc6214029800a00a43c8870900f9019e48984d9042e08da021c5b9235500fe288806307c900f608a80b3008a0d6c25f84bb0ff100e628b81190776192c42d9197031d008e8a99006801700e4005803f0046036c0ac403b945e2e741068aee8073002c01c80dd000e01148e9835b214e054425f83bd01661b341ed80f506ea0ac201cc3f501ae002c05d84f306aa002c05d84f3022a04641cc85bb0a261544007821f01c602dc09781231fe9003e53e88d48017002c01e80430a2e00ec01c80d9001e01a47504043807600e411080d91d5a0b74753403b80720ab41a4803b04420fd46f0403b85be0ab401e803901b23a9428b803b00d23a7a01ec039066200f415682cd01b23aa201ec3310072036420040398072002e00583310a9a079c325811c8073010c00780ed013e019c16e8039007a0012033c00b1dca04c47dc8f2f0112019c2a6409f8086003c076851702d2001401c80e0807b00f40b4829301233bb40988f368073010c00780ed007207dc07b82dd00b606a406d80910a0a145c0ca80e51cd902460058043001e03b408380db011204c42a68091013e3cdc033c64b00ce19c2048c03900d23f3c0488e5c820f00e477c850f14e6036c71c40f7801614542a6863f0c76426c321825f1df60c040988827013e109479140ed801e010c0f9810b00d604c47bd800501ee0d840768d211e7903de01c8fe71942036c389810107f503b602181f300d63dec0028039031a03dc0fb805b06c2402428780db032a0fec072c7130e1e3df2021c043001f003c088403b80764472021c2cd055a00e40c680e503e6010c0358d211fe2036c07b850f14e6399a072c5130016426c2a682df055a0c0401c80e11ed2027c0d486430c9628840b98e4a81c3002c84d80391dfe01a47698f5d026206a478f80db084a396c7e080918a1e29ca034c00b0a9a3bfc00e8285011601ac84d86430c961524919800f02320c1c0b684bd099e440c09282d1076a0874029818111de135201cc00b007201a407082ad059a0b7c7d08f9d00d6153404587e91d9a04c47c980911e2d038600580691f3e0d8416e8fa91f4e01ac2a6808b01c21fa476740e182623e5478c80918112003c07282ce80d301a47cf81ad1c0101a615683491bfd00e600580ed020e0b34156800b00d2116c36b81090a3215340dc90710a9248cc0078835000204dc01c84bd099e0f9c0f88203043a03841da8ec11c6e074c048410983e6010c29282011f75041e083810902261b5c085411383e604c40fc8b171e5e0d8479e410b9dca0d84779409194ca2a3c0488a7a8213116c034800b0a3206e483885492466003c41a80010072133c11d8a6513be08645444107801603b619882210a9a32240f38d1f0c86192c0b640ab8156041c08482e28157058c36386c30e2e1b9c0cc810b015501c68b491e90d7d002e005807101b603b4089400b80160894110406781f2088400781730366109c03381250502027a076c349055a036c11080ed00ea45143398dee81db002c28b80ed06f1044e00582210a2e03b46fb9271228a007a038c00b00e203740768efe80e3002c06c822101da01c2005c0f5001608ac0f9833100d6044c07a800b0112022c05a859b0b86165c23585571f02167c08b83b5040e072c0c58801181d062e23582db0f9221445758b2f041a0aac0c5420781162e5c37e8b9882270cc406d801081db044c06080ed040d044e0898089045214f4116864302da01d4259823111560492116c53d0ca2181425942298b36081e09581168227)))) (q (q (ReplayFast.packedGroup 6 0x166c1da910d17320b646d6807317f5013e2dc84d907e6046405a804f0312162481b84fb0195010e02185f7074e3bc201fc0d900ca00fc75a4065801601461d48050807f036475980db0016149c01f83a7030d013e2e1809917b6013c1e580691fe5013e73583c91cf9010e7758efd008638ea01fceb51c66010c7554013802600fa014c09b0096002c64a87d510cd004e05d809b09e6002c09981350056004c7e88efb2006013c68f908d00ae223c0144013826600ac04d8065026600ac09a80bb013613cc0058d1f00d63bc476880570a22004c2db83e480d7470c04d401380263c02027c013201d00fe05d809b09e6389c70f804f007e002c0158061082e0e348668362807f002c05d809b09e6013c01f8e051a3e01968e188a2807f387c01f8e26802716ec009404f9c4e16c42db8e2d0027004c0c480a3206d01060c3803d801600ac1d483a701b60364020803d1cee39ac73c8e330b7233b472c913d190a166473f859f08322fd201ec00b07520e9c06d802b00820364096804f1b96402c7f98eb5007a00c41e5808500ca44a47d9406580b2058c0fb80ab095a0d1c0388748809f002c1d483a701b600ac020813101b204b4045804f00c901a61f38bdb03c646ac1e7900e80cb0ea408c8065006201a477d806b201e02640f0406b8026062407e8589046a093c0e78015000901a61e580a916a1019628e83a71fde36647558eeb0b72019431782c71f4a43547b5827903fa0442032cd9900ca0a9a027c5b100320a9c02791ab1b323aac7758065a346092c7fc91a50c6e0b1c7d2404f9b823bec127824b000a469403440419fae398c7e880431f8500f60988efc80573d040158f350232010401e80bb1e763d0c06c85f71d1500f6032802b1e6a0e9c7a1804f00ca00ac79a806b00260e9c08c803d03ca390c7a385b305fd01ae032802b1e6a0e9c6f981190b62013c0248545007a06ec7a48e430c6e0dfc3c3876b01ea0df405a83cd0f323d1a032c065023200ac0208f3480cb0b347a1402b8056002c06d8e4300ca0ea40218f4280cb00ac028c0d9030d00ae6f9802b06960d04198804f10aa42347898d7f09da06d472180d71d164634028404181ea02d464684f301f60124027403d8a4e0cc46f98f41037600f478e81190a1637cc16a80d70a8a3a2c7a4863709ba433c3c1874519a500f66848d0d01ea01dc2928123008239ec07e403b81f2048a01cc551010d004671284151c3500360f68222800f00e4032803b001a0db41ad803900ca00ec03580f5012a00341b68083011e0ddc00383750022140436c803c811f13e43044083897e0d6a01dc0bf00ca046401c80f5012a023c1b58007069a0da403580110776006c6a880b3065a0274075840f0112136c05c81a50a52020c01d810d02d502e62b6815e813b027407a806500720254047834f004201ac05c80dc817f04642de80f50072019404a808f0776028c00d836b069a12cc8598007016617341188428812b465c0a58caa811f004401c806500d60cec0478095069246546fc40959f5206bc449408f859a06ec449406b80d64252032c0a32102036c19881dd0072046407a85170b8248140ae80fe8073028c0a8806503ba420401c863101aa0eba041c3a3067616e4332406582a20364051806502a2046405d85bf09e6144c86085490342054c1a7808311aa4b82032c13b027a064c2ab81dd014647740228021077602fa01cc1510146420406a81c88023030403b8011003704ec09c40118182004403b9095190a0eec0518a7d013a002c2d2834d0129001e0d0834d000d004606080a3002200e403240118182028c008801b1956051c8cb401b802203040ee801b129a02cc0ee84ef014642040608c850a4a01dc2cf809d0a92103c16040118022177405180c100ee4254032c08f210100460608065002103060f78150813f0bec176800a81370ebc110408789ee08fa008c1dd096e004203ec4bf2501019e0c4804d0b7e004a026c04d00a600248b385130206424c0bf82a6809b00240268f7500f90136029804d116a1532026c51300a600248b3804d212605fa026c0091f1e00248b380530a9a01f4044810301fa4d4402688df00ce219c76b8de5074a06f4060407d80a6153400491670756036c0eb809e80a7014c005808b0a86031c0a680f701fa19241678ee080a7014c02f407581ce392a02fc0890769014e02f800b0116150c087805307c201d40b9805f0016150c08782fb05b236b4190873d0e7e1ee43d7923b0302418c2398c2280eb002c087854300be18fc0458075018a0abc02982d909aa36b460e8219146501d60e5805305b213540c0834300f9014e0298b9705ce11dc66288510f6a1b3c08d405f8016022c2a1810f0a26021c1198109019e01d42d7808906d2071c08a808d01362e5c02f81cb01a61bc44ec40d3a04e1ee4623923b1745017e5cb805f10a5026e42c809b064e0b646d6845f17c9026e42c817480eb002c045854100ea192c324864302e6026c14f80d309b5026e03a864b02e6190c324800b0a82364c26d405f80be2e5a03ac513010e0424119807501ca026c45190af10a903960e18115001501d60e18513010e002c2a18109019e08cc08a86450c7e080c005854101ca03f496280f3056a01d40b284da81cb035c04d86450c7e070c005854105de2e042bd8205057a) (ReplayFast.packedGroup 6 0x9a001c001002e008c0458089004a002c01e807f01020eac06c8003099620d400281f103be00a401780151fd63ac4276805d010a02bc3739065071500560178161001600b475381d3002a08d4750864b054d00b6005805d010a02bc373911520ca1b0c3ac806501be0d8c2098417024e3cba014c023001600f406c800303be020400b802500fe132c00280db075600047328e31006e017473980650e9242e41c283630a1a0e5c74a8e748007036c06c800b00460eac00080291cca38c472b805d0a2207dc1c287570eb21d7c832911523c602bc6698003035201940288e5c805303640058023075600f400080291d4e3a74018851100c60e143ab906500ca077c758402980160174014838506c60104209863f0b7e01f48ae4029810a1d5c3ac9065222a02bc0ef81f700163e7c7d6803100c9008e00580bb01b603641d6808b0002008c0148fc9000200b4045800b075a02ec06c80db004600a403f850900163a8402e8085070a1d643af911523c602bc65081f1210a3e52016c0010116002c1d680bb01b2036c0118e5d0053002c0148e6f1c8238c4284814100ba0e1472b875f0362478c6694029801600a479e8eaf028201740428fa90a22010a014c509006a06dc0168005008e00a201ac00b00fe00e485080050dd6138401a402d805a142400581b10096017404283850eae1d6488a80ad015e03c4107820d0d864434459859b1179012e74481411d3900e6284800b00723a2475881410f523a743c1806321f900e6284800b00ba021453983850eb21d7488a8789015e1ea40f890851f5900a675d8e85028202141208ece804702ec06d80d900160eb4045800100c2105c09883630eb21d7488a87890046001401490a1008e3bdc7798e851c721ea431b84dd0a1202141c9820f015d00a6000808b0176036406d8023000a002c030841706c61d743c48759222a04c40618fc91d42397412b8509010a43ec7e680af0f52137410783928047002c030841706c61d5c38780231f921bac72e40238262002c030841706c61d5c3878029007a47e401140299de61bac71c402382e2002c030841706c6008c46e913d005200e40db8e6e8073002c030841706c61d6c3b88759222a012c7579009010a143401c404b8016018420b836302021d5a01ccf570f95008e3ae87890eae1c3c01c86eb004500e673787a91ce500d628487070e1e42e43c283810872433a019cdad1509004600080170282380403185110136002c1328281009600441f84029836e401a013c03d1c4d0096005813d027601e462b4017805200d4099807b000202ec325801700ae03241524017805200d403d80bb0c96026c0008017028201ec132827b0502012c0199305004a009c846933919b600e4743404b828213cc19e804b000e0d72014c035026601ec00080bb013605cc2798089009e099402b814104f60a0413a8e4b11be03ec05a8029260a0cf4019402988ba1e9c0144033806633dc7d7405784ca01ec00f908d000a4c140da8cf700663cfc13f8f18809f01ec05d809b09e600d40998001007606cc00f908d0092001498280fb036a33dc05a8f3f01c6190c313403b8112002c09491130076219a019c0570066002a01cc1db1ad100d603d809b02663c8c8e181351dad00ce80a8f72802f022c15240018002386c04d8133026a013a000cfc500023fec00583ad002e06c40db8034802f00047fd80331ffe137400b90010c6a141c00583ad219e1e143c1870f0e8a036406d8ead1cda328422880359f4e00140a08047012100ce0008ffb002e400431a850700160eb40198e87000a06dc27090cf0f0a1c3c375807080673f1411a80011ff6005c80086350a0e002c8508253000a3bb40db84e10066433c8438646802f00047fd800b075a01fc00b8fff006a08d47e29189232242840ec88dd1dda001401980590b6a00e47fe404f9e6e470c7764035802e3ffc2e3800b00020eb427e803d0c7217ca00bcfc500023fec31b84dd001601fc8c48fa703b206c486787830e8a328406c8eac8003002c01e83ab1fc23f1432580771dda00047d3801700d601a4002874f09ea0bd41288797046a3ffc0988f37006a400416b8281017a0a9201ac5c50c6646ea000c00b07563f8403b8eed006a3f14040807f007a366c89e88350372146426582010002216c00280d11ffa07540274077807a3f143258d9d1b360ca48468005234a01ae7e2800b07563e9c0d4801780d600140058fe1002e074c038c0db1cd901ae00583ad007a192c17a908d04a23bb47ff8a27026218cc79b900101164682034c00b035200147e282f5211a09447768fff006a0196274838a80b7006c059405989c2041a028c005214239ca027c4ed002a044c11a862f054d0106288850d1f5d00fe0b9808b01c202947258643054900f60058051007e036c0058041201639dc027802b007a3f4402c83ad200603a428483670eae1c3c3758005008e04c477d404f8082402c01f800b010242bc77d804f1fa20e9c58b8fef1f621dcc8238ca0809f010480590030a12036c73b803f1fa205047d881b114e5010606c8041030d010e1c281f723650106005808101b2010485780431dfa036c73c802d007e02141d38ff307963f5c1a28b170ea63ecc0b1805b01e21b2a021c00b0102022406c8041215e041401f80db0116010c0c383a7009e)) (q (ReplayFast.packedGroup 5 0x5602f82fb000a1d5450d4011802a003c02f82d91b5a0044004801b08ca005a00dc00517ad005e10b8a96802b003c097801180be001c02f82fb05b200146d6875517ad003e007805f0116005439e90272552004400b80551839005e00e8c088023001402f82fb17b60d6459480111996005439f8a890012022c00b824d180d005e007800500be0bec5ed8359165200446658a890d8a023413180ef0012032c0be82b904360c4c04b8c09044e0bbc045861f062e1cbc3b28e35038a206c4308294802b4a8c02f4011837e017a007c00b001e017c17d82ec801f025c007809f00bd003e02f82d91b5a00145ed805f05f60b641ac902916522d9c0a68c1b033a0c82002c011002a0a140028015025e003c2ba8089076a002c04b82fb05da3022003c4c517f1001600382d901120012003c007002b005400b4007803e017c00d80cd05f6002c17680071455006e00a80a301c2006c00fc0090291006e05180e117f1005e0038a28802b02241da82fb0bda003e007801181160282007c2d9001607741a780a30112003c00a866101c604bc1da9279002e0eec1b488690021005e39f815717f1005604483b5002a0bec05184431a2e410200ac00b0112003c00a82d90f361804058401585b202243ed8321135e07fc39e400f85b200166d683b48007000c002806d02a100160018151000a022409380eb0006006c05d80a301ae070400791dc800b026c0058003069e001472591ad01d60046117819f0041000e04d800b00220224005801f000a02ec72581730006192c2df802280070014725809b0f56102c00b8003004a02ec00a809a804b06d409a8ebe802b1eac0338053128a097c0a14005800a029c0094005800a009400a842301f201b405d809b09e6002c29081a101121b6c2348867222618640764015802a002a012c0050016026c008c0dd008a219a002c1510176026c279800b0a4206840c8806d00b5000e04480030176002c00885bf000900460018011004722c4005401f91be219a008c0bb0016192c002c03f11be046443340038176000c002801f0116004407a85ad0be2061c02680530d69007e05d80030a3236e2002c0bb000a000a00bc04900ea0cca00ac18510cd001628c8004802314640cd8005818a36e2001ce091bfa0004005851100c60f940e685b1078a02ec005805311610006001809b002e00046ef802301ae13cc07a85f10336014c86040018006008c00b8e0b000200148468011003d000600b8003011a037470580151c460004011800b02e213ac0088df100c2105c1b187570e1e114419e8a7d00dd004600180230116004401d864b0549005600b802303be) (q (ReplayFast.packedGroup 4 0x155c0bd837105860e52006c0030b36022c006800f003e022c02f800f262200345c7400f801a002c00180190b36017c0458bb3173e0434886400d8116000c2cd80171731000e007808b1726003c00180110116022400e8137016e0034094802a8023003c04580f5000605745cb805f000a022c0084003801e017c002808b002a00245cb80030023006c5cc4003800a003c045801500122e5c02f85ad00062e3c5618b87094e09aa001c00b06d2004400988a901b2000c0fa4013807a004a00ac015025e003c0458b97050e00140458b86802b003c02f8005011600545cb88b70037053c5c34015802a003c02f808b003600849888a67042a281a010c00f0116007e21c8ba280370014045801714da046c37b8761171a002c1b480f5000a022c23a855d0416024c56480c507ee019c1dc83d700e5005e02f880900150056045800f1729004600585ad06d21d2c45688a9097e07ea007c01500160044007805f05f600140458017042e1b943aa862514f61cfc6e98b21034e09340be88ad17c1005e00b800f025e16b41088ae8802f0044007805f003e005c00d401f80be004417d800b001e007c176800517c1007e004805f08ca085c54740158022003c142801d0432005200dc05f000a027c5f8401788ca303a00ac05f000a00545208465143d) (ReplayFast.packedGroup 2 0xd05b2017c17d8003000a36b40008009025600cc63b8bd68003017c0068001034e005c003400180be003400292a30e7e1ebc37982d91b5a0bec00580030032166c0458bfb17c204ac63b845f06b2098c6078a8f011a415459780ef068609346e980010d82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33391 : (runProg 6 (evenMask 217) (s33391,get4 s33391 0) p33391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h42 h44 h64 h72 h76 h80 h84 h88 h103 h104 h106 h119
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4258 u84 84),(R Z7774 u104 104),(R u1 Z3 1)⟩,⟨(R u119 Z1192 119),(R Z5360 u84 84),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z2051 u39 39),(R (R Z5845 u42 42) u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z3023,(R Z6810 u104 104),Z3023,Z3023⟩⟩,⟨⟨(R u72 Z180 72),Z4454,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1396,Z5478,Z1396,Z1396⟩,⟨Z2382,(R Z6058 u28 28),Z2382,Z2382⟩,⟨(R Z3234 u64 64),Z7039,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4654 u42 42) u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1565 29),Z5582,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2558 113),Z6270,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3463,(R Z7286 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z929,(R (R Z5240 u42 42) u106 106),Z929,Z929⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,⟨Z2780,Z6536,Z2780,Z2780⟩,⟨Z3764,(R Z7541 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4306 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R (R (R Z5397 u42 42) u84 84) u106 106),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2230,Z5861,Z2230,Z2230⟩,⟨Z3045,(R Z6857 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z292,Z4502,Z292,Z292⟩,⟨(R Z1462 u76 76),Z5503,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2435,Z6106,Z2435,Z2435⟩,⟨Z3301,(R (R Z7120 u28 28) u104 104),Z3301,Z3301⟩⟩,⟨⟨Z557,Z4678,Z557,Z557⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5618 u42 42) u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2615 113),(R Z6372 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3547,(R Z7344 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z984 u84 84),Z5268,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1837,Z5741,Z1837,Z1837⟩,⟨(R u119 (R u103 Z2827 103) 119),Z6580,(R u119 (R u103 Z2827 103) 119),(R u119 (R u103 Z2827 103) 119)⟩,⟨Z3855,Z7591,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4354,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1335,(R Z5417 u84 84),Z1335,Z1335⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5962,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3085,(R Z6924 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u72 Z334 72),Z4552,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1491 93),Z5533,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),Z6162,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,Z7205,Z3319,Z3319⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4730,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1712,Z5648,Z1712,Z1712⟩,⟨Z2668,Z6414,Z2668,Z2668⟩,⟨Z3616,(R (R Z7376 u64 64) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u29 Z1044 29),Z5301,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5770 u42 42) u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2877,(R (R Z6628 u64 64) u104 104),Z2877,Z2877⟩,⟨Z3885,(R Z7695 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4402,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1358,Z5449,Z1358,Z1358⟩,⟨(R u109 Z2323 109),Z6012,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6987 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4594 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1507 29),(R (R Z5566 u42 42) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2526 49),Z6212,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3373,(R (R Z7247 u28 28) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5218,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1786 u39 39),(R (R Z5691 u42 42) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2757,(R Z6498 u28 28),Z2757,Z2757⟩,⟨Z3675,(R (R Z7514 u28 28) u104 104),Z3675,Z3675⟩⟩,⟨⟨Z1139,(R Z5321 u84 84),Z1139,Z1139⟩,⟨Z1969,(R (R Z5801 u42 42) u106 106),Z1969,Z1969⟩,⟨Z2976,Z6738,Z2976,Z2976⟩,⟨(R (R Z4227 u42 42) u106 106),(R Z7733 u104 104),(R (R Z4227 u42 42) u106 106),(R (R Z4227 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4270 u84 84),(R Z7806 u104 104),(R u1 Z8 1)⟩,⟨(R u24 Z1203 24),(R Z5368 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2056 u8 8),(R (R Z5849 u42 42) u106 106),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z3030,(R Z6830 u28 28),Z3030,Z3030⟩⟩,⟨⟨(R u65 Z232 65),Z4467,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1406,(R (R Z5490 u42 42) u106 106),Z1406,Z1406⟩,⟨(R u45 Z2394 45),Z6066,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u119 Z3255 119),(R Z7060 u104 104),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4659 u42 42) u106 106),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1569 29),Z5586,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2578 49),(R Z6290 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3489,Z7310,Z3489,Z3489⟩⟩,⟨⟨(R Z933 u84 84),Z5245,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1825,Z5720,Z1825,Z1825⟩,⟨Z2784,Z6548,Z2784,Z2784⟩,⟨Z3799,Z7552,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4316,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z5401 u42 42) u84 84) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2237 u108 108),Z5865,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3049,(R Z6873 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z317,Z4518,Z317,Z317⟩,⟨(R u29 Z1468 29),Z5507,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2477 80),(R Z6126 u28 28),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3305,Z7131,Z3305,Z3305⟩⟩,⟨⟨(R Z561 u76 76),Z4690,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1645,(R (R Z5634 u42 42) u106 106),Z1645,Z1645⟩,⟨Z2646,Z6382,Z2646,Z2646⟩,⟨Z3572,(R Z7351 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u24 Z990 24),Z5276,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1854,Z5745,Z1854,Z1854⟩,⟨(R u119 Z2831 119),Z6592,(R u119 Z2831 119),(R u119 Z2831 119)⟩,⟨Z3866,(R Z7606 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4370,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1344,(R (R Z5424 u42 42) u106 106),Z1344,Z1344⟩,⟨(R u45 Z2304 45),Z5980,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3093,Z6949,Z3093,Z3093⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4563 u42 42) u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1495 93),Z5541,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),Z6180,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3326,(R Z7214 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z724,(R Z5197 u84 84),Z724,Z724⟩,⟨(R Z1736 u42 42),Z5658,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2677 u84 84),Z6426,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3632,(R Z7396 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u93 Z1082 93),Z5305,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,Z5775,Z1936,Z1936⟩,⟨(R u113 Z2927 113),Z6668,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4195,(R (R Z7706 u28 28) u104 104),Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4415,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1381 u28 28),Z5459,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2328 109),Z6024,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3181 u64 64),Z6996,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4599,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1527 93),(R (R Z5570 u42 42) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),(R Z6232 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3385,Z7252,Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5223,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1796 103),Z5695,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2768,(R Z6510 u28 28),Z2768,Z2768⟩,⟨Z3690,Z7522,Z3690,Z3690⟩⟩,⟨⟨(R Z1144 u88 88),(R Z5330 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1974 u104 104),Z5809,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2987,(R Z6756 u104 104),Z2987,Z2987⟩,⟨Z4234,(R Z7743 u104 104),Z4234,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4280 u84 84),Z7835,(R u65 Z22 65)⟩,⟨(R u24 Z1210 24),(R Z5377 u84 84),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2133 u106 106),Z5853,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3034,(R (R Z6838 u28 28) u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4487 u42 42) u106 106),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1410,Z5495,Z1410,Z1410⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6078,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3293,Z7085,Z3293,Z3293⟩⟩,⟨⟨Z524,(R (R Z4664 u42 42) u106 106),Z524,Z524⟩,⟨(R u93 Z1583 93),(R (R Z5601 u42 42) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2591 49),Z6352,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3498,Z7318,Z3498,Z3498⟩⟩,⟨⟨Z944,Z5252,Z944,Z944⟩,⟨(R u44 Z1829 44),(R (R Z5733 u42 42) u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u119 (R u103 Z2816 103) 119),Z6560,(R u119 (R u103 Z2816 103) 119),(R u119 (R u103 Z2816 103) 119)⟩,⟨Z3823,(R Z7560 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4326,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1299 93),(R Z5405 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,Z5869,Z2241,Z2241⟩,⟨Z3054,(R Z6893 u104 104),Z3054,Z3054⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4531,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5523,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2493 49),Z6136,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3310,(R Z7149 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4710,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5638,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2651,Z6394,Z2651,Z2651⟩,⟨Z3589,Z7356,Z3589,Z3589⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z5293 u42 42) u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1867 u104 104),Z5749,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2840,(R Z6606 u104 104),Z2840,Z2840⟩,⟨Z3875,(R (R Z7611 u64 64) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4380,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1348,Z5429,Z1348,Z1348⟩,⟨(R u109 Z2315 109),Z5992,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3101 u108 108),Z6956,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u103 Z345 103),Z4578,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1499 93),Z5549,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),(R Z6192 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,(R Z7226 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5203 u84 84),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1754,Z5666,Z1754,Z1754⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6438,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3639,(R Z7493 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u24 Z1096 24),Z5309,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1945,Z5785,Z1945,Z1945⟩,⟨(R u113 Z2939 113),Z6684,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z4202,(R (R (R Z7711 u28 28) u64 64) u104 104),Z4202,Z4202⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4426,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1385 u28 28),(R (R Z5466 u42 42) u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6032,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3199,(R Z7011 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4612,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1533 93),Z5574,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2550 113),Z6244,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,(R Z7264 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z883,Z5229,Z883,Z883⟩,⟨Z1800,Z5699,Z1800,Z1800⟩,⟨Z2772,(R Z6522 u28 28),Z2772,Z2772⟩,⟨Z3735,Z7529,Z3735,Z3735⟩⟩,⟨⟨Z1148,(R Z5342 u84 84),Z1148,Z1148⟩,⟨(R u119 (R u103 Z2019 103) 119),Z5816,(R u119 (R u103 Z2019 103) 119),(R u119 (R u103 Z2019 103) 119)⟩,⟨(R Z2995 u106 106),(R Z6771 u104 104),(R Z2995 u106 106),(R Z2995 u106 106)⟩,⟨Z4244,Z7757,Z4244,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4294 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1219 24),(R Z5381 u84 84),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u44 Z2199 44),Z5857,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3041,(R Z6847 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u72 Z277 72),Z4494,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1443,Z5499,Z1443,Z1443⟩,⟨(R u109 Z2421 109),Z6090,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3297,Z7090,Z3297,Z3297⟩⟩,⟨⟨Z551,(R (R Z4670 u42 42) u106 106),Z551,Z551⟩,⟨(R u93 Z1593 93),Z5607,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2605 113),Z6364,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3506,(R Z7324 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z962,(R (R Z5261 u42 42) u106 106),Z962,Z962⟩,⟨(R u44 Z1833 44),(R (R Z5737 u42 42) u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u119 Z2820 119),(R Z6568 u64 64),(R u119 Z2820 119),(R u119 Z2820 119)⟩,⟨Z3848,(R Z7583 u28 28),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4346,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1328 u28 28),(R Z5410 u84 84),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5935,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3079,(R Z6909 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4543,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1487 93),Z5528,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2498 49),Z6148,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3314,(R Z7177 u28 28),Z3314,Z3314⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4720,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5643,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2659,(R Z6406 u28 28),Z2659,Z2659⟩,⟨Z3596,Z7364,Z3596,Z3596⟩⟩,⟨⟨Z1005,(R (R Z5297 u42 42) u106 106),Z1005,Z1005⟩,⟨Z1871,Z5758,Z1871,Z1871⟩,⟨(R u24 Z2859 24),(R Z6618 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩,⟨Z3880,(R (R Z7689 u28 28) u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4387,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1354,Z5438,Z1354,Z1354⟩,⟨(R u109 Z2319 109),(R Z6000 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,(R Z6970 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4584,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5555,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2522,Z6200,Z2522,Z2522⟩,⟨Z3353,(R Z7242 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5211,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1761,(R (R Z5687 u42 42) u106 106),Z1761,Z1761⟩,⟨Z2748,(R Z6446 u64 64),Z2748,Z2748⟩,⟨Z3645,Z7499,Z3645,Z3645⟩⟩,⟨⟨Z1114,(R Z5313 u84 84),Z1114,Z1114⟩,⟨Z1956,(R (R Z5797 u42 42) u106 106),Z1956,Z1956⟩,⟨(R Z2969 u42 42),(R Z6708 u64 64),(R Z2969 u42 42),(R Z2969 u42 42)⟩,⟨Z4215,(R Z7724 u28 28),Z4215,Z4215⟩⟩⟩,⟨⟨⟨Z139,Z4446,Z139,Z139⟩,⟨Z1391,Z5472,Z1391,Z1391⟩,⟨(R u109 Z2357 109),Z6046,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3208,(R Z7026 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4620,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1555 29),Z5578,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2554 113),Z6256,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3456,(R Z7270 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z908,Z5233,Z908,Z908⟩,⟨Z1815,Z5704,Z1815,Z1815⟩,⟨Z2776,(R (R Z6530 u28 28) u64 64),Z2776,Z2776⟩,⟨Z3758,Z7536,Z3758,Z3758⟩⟩,⟨⟨(R u24 Z1156 24),(R Z5350 u84 84),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2041,(R (R Z5841 u42 42) u106 106),Z2041,Z2041⟩,⟨Z2999,Z6800,Z2999,Z2999⟩,⟨Z4251,(R Z7767 u64 64),Z4251,Z4251⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4260 u84 84),(R (R Z7775 u64 64) u104 104),(R u1 Z4 1)⟩,⟨(R u119 Z1193 119),(R Z5363 u84 84),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5846 u42 42) u106 106),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3026,Z6812,Z3026,Z3026⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4458,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1400,Z5480,Z1400,Z1400⟩,⟨(R u45 Z2383 45),(R Z6060 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3235 u55 55) u64 64),(R Z7042 u28 28),(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z4655 u42 42) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1566 29),Z5583,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2574,Z6272,Z2574,Z2574⟩,⟨Z3465,(R Z7291 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R Z930 u84 84),Z5241,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨Z2781,(R Z6538 u104 104),Z2781,Z2781⟩,⟨Z3793,(R Z7543 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z35,(R Z4310 u84 84),Z35,Z35⟩,⟨Z1254,(R (R (R Z5398 u42 42) u84 84) u106 106),Z1254,Z1254⟩,⟨Z2231,Z5862,Z2231,Z2231⟩,⟨Z3046,(R Z6860 u104 104),Z3046,Z3046⟩⟩,⟨⟨(R Z298 u78 78),Z4506,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5504,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u44 Z2440 44),Z6114,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3302,(R (R Z7127 u28 28) u64 64),Z3302,Z3302⟩⟩,⟨⟨Z558,Z4682,Z558,Z558⟩,⟨(R u80 Z1638 80),Z5620,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2616 113),Z6378,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3563,(R (R Z7345 u28 28) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5270 u42 42) u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z1838 44),Z5742,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u119 Z2828 119),Z6582,(R u119 Z2828 119),(R u119 Z2828 119)⟩,⟨Z3856,Z7592,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4358,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1336,Z5419,Z1336,Z1336⟩,⟨(R u45 Z2297 45),Z5974,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3087,(R Z6931 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4554,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1492 93),(R (R Z5535 u42 42) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),(R Z6168 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,Z7206,Z3320,Z3320⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4732,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R Z1733 u42 42),Z5652,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2671,Z6416,Z2671,Z2671⟩,⟨Z3618,(R Z7387 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R u93 Z1070 93),Z5302,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),(R (R Z5771 u42 42) u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6654,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,⟨Z3886,(R (R Z7696 u28 28) u64 64),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4406,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1359,Z5455,Z1359,Z1359⟩,⟨(R u109 Z2324 109),Z6018,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6991 u28 28) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4595 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5567 u42 42) u106 106),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2527 49),Z6214,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3375,Z7248,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5219,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1787 u39 39),(R (R Z5692 u42 42) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2762,(R Z6500 u28 28),Z2762,Z2762⟩,⟨Z3677,(R Z7516 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z1140,(R Z5322 u84 84),Z1140,Z1140⟩,⟨(R Z1971 u104 104),Z5803,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2979,Z6751,Z2979,Z2979⟩,⟨(R (R Z4228 u42 42) u106 106),Z7735,(R (R Z4228 u42 42) u106 106),(R (R Z4228 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4273 u84 84),(R (R Z7807 u64 64) u104 104),(R u1 Z18 1)⟩,⟨(R u24 Z1205 24),(R Z5373 u84 84),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2121 109),(R (R Z5850 u42 42) u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3031,(R (R Z6831 u28 28) u104 104),Z3031,Z3031⟩⟩,⟨⟨Z244,Z4470,Z244,Z244⟩,⟨Z1407,(R (R Z5491 u42 42) u106 106),Z1407,Z1407⟩,⟨(R u45 Z2395 45),Z6068,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3260,(R Z7067 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4660 u42 42) u106 106),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1580 93),Z5592,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),(R Z6291 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3491,Z7311,Z3491,Z3491⟩⟩,⟨⟨Z934,Z5246,Z934,Z934⟩,⟨(R u44 Z1826 44),Z5723,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2785,Z6550,Z2785,Z2785⟩,⟨Z3800,Z7555,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z5402 u42 42) u84 84) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2238 u108 108),Z5866,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3050,Z6876,Z3050,Z3050⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4526 u42 42) u106 106),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1469 29),Z5508,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6130,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3306,(R Z7136 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R Z562 u76 76),Z4692,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u80 Z1648 80),(R (R Z5635 u42 42) u106 106),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2647,Z6384,Z2647,Z2647⟩,⟨Z3574,(R (R Z7352 u28 28) u64 64),Z3574,Z3574⟩⟩,⟨⟨Z992,(R (R Z5278 u42 42) u106 106),Z992,Z992⟩,⟨Z1860,Z5746,Z1860,Z1860⟩,⟨(R u119 (R u103 Z2832 103) 119),Z6594,(R u119 (R u103 Z2832 103) 119),(R u119 (R u103 Z2832 103) 119)⟩,⟨Z3868,(R Z7607 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4374,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1345,Z5426,Z1345,Z1345⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5986 u28 28),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3096,Z6950,Z3096,Z3096⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4564 u42 42) u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1496 93),Z5542,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),Z6182,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3327,(R Z7216 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5198 u84 84),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1737 u42 42),Z5659,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2678 u84 84),Z6428,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3633,(R Z7490 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u93 Z1083 93),Z5306,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,Z5777,Z1937,Z1937⟩,⟨(R u113 Z2928 113),(R Z6672 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z4198,(R (R Z7707 u28 28) u104 104),Z4198,Z4198⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4418,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1382 u28 28),Z5460,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2329,(R Z6026 u64 64),Z2329,Z2329⟩,⟨(R Z3182 u64 64),(R Z7000 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4606,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1528 93),(R (R Z5571 u42 42) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),Z6238,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3386,(R Z7256 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5224,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1797 103),Z5696,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2769,(R Z6512 u28 28),Z2769,Z2769⟩,⟨Z3691,(R Z7523 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z5333 u42 42) u84 84) u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,Z5810,Z1975,Z1975⟩,⟨Z2990,(R Z6763 u64 64),Z2990,Z2990⟩,⟨Z4238,(R Z7745 u104 104),Z4238,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4286 u42 42) u84 84) u106 106),(R Z7836 u64 64),(R u65 Z23 65)⟩,⟨(R u24 Z1212 24),(R Z5378 u84 84),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2189,Z5854,Z2189,Z2189⟩,⟨Z3035,Z6839,Z3035,Z3035⟩⟩,⟨⟨(R u14 Z267 14),Z4490,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1411,Z5496,Z1411,Z1411⟩,⟨(R u109 Z2411 109),Z6080,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3294,Z7086,Z3294,Z3294⟩⟩,⟨⟨Z528,(R (R Z4666 u42 42) u106 106),Z528,Z528⟩,⟨(R u93 Z1590 93),Z5602,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6358 u28 28),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3500,(R Z7319 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z957,Z5253,Z957,Z957⟩,⟨Z1830,(R (R Z5734 u42 42) u106 106),Z1830,Z1830⟩,⟨(R u119 Z2817 119),Z6562,(R u119 Z2817 119),(R u119 Z2817 119)⟩,⟨Z3830,(R Z7578 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4334,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1304,(R Z5407 u84 84),Z1304,Z1304⟩,⟨(R u44 Z2248 44),Z5870,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3055 44),(R Z6900 u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4537,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1484 93),(R (R Z5525 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2495 49),(R Z6138 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3311,(R (R Z7151 u64 64) u104 104),Z3311,Z3311⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4712,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5640,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,Z6396,Z2652,Z2652⟩,⟨Z3591,Z7357,Z3591,Z3591⟩⟩,⟨⟨Z999,(R (R Z5294 u42 42) u106 106),Z999,Z999⟩,⟨(R Z1868 u108 108),Z5751,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2852,(R Z6608 u104 104),Z2852,Z2852⟩,⟨Z3876,(R Z7622 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4382,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1349,Z5430,Z1349,Z1349⟩,⟨(R u109 Z2316 109),Z5994,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3102 u108 108),Z6957,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u103 Z346 103),Z4580,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1500,Z5550,Z1500,Z1500⟩,⟨(R u113 Z2518 113),Z6194,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3341,(R Z7238 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z750 u13 13),(R Z5205 u84 84),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1757,Z5670,Z1757,Z1757⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6440,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3641,Z7495,Z3641,Z3641⟩⟩,⟨⟨(R u24 Z1107 24),Z5310,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1946,Z5786,Z1946,Z1946⟩,⟨Z2942,(R Z6686 u64 64),Z2942,Z2942⟩,⟨Z4203,(R Z7718 u28 28),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4434,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1388,Z5467,Z1388,Z1388⟩,⟨(R u45 Z2337 45),Z6034,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3205,(R Z7013 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u14 Z465 14),Z4614,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1535 93),Z5575,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2551 113),(R Z6250 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3452,(R Z7266 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z894,Z5230,Z894,Z894⟩,⟨(R u103 Z1808 103),Z5700,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2773,(R Z6524 u28 28),Z2773,Z2773⟩,⟨Z3739,(R Z7531 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u24 Z1149 24),(R Z5343 u84 84),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u119 (R u103 Z2020 103) 119),(R (R Z5838 u42 42) u106 106),(R u119 (R u103 Z2020 103) 119),(R u119 (R u103 Z2020 103) 119)⟩,⟨(R Z2996 u106 106),(R Z6778 u64 64),(R Z2996 u106 106),(R Z2996 u106 106)⟩,⟨Z4246,(R Z7758 u64 64),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4295 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R (R Z5383 u42 42) u84 84) u106 106),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2203,Z5858,Z2203,Z2203⟩,⟨Z3042,(R Z6848 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u72 Z285 72),Z4495,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1446,Z5500,Z1446,Z1446⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6094,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3298,(R Z7094 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z554,(R (R Z4671 u42 42) u106 106),Z554,Z554⟩,⟨(R u93 Z1594 93),Z5608,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6366,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3508,Z7330,Z3508,Z3508⟩⟩,⟨⟨Z979,Z5262,Z979,Z979⟩,⟨Z1834,Z5738,Z1834,Z1834⟩,⟨(R u119 (R u103 Z2821 103) 119),(R Z6570 u104 104),(R u119 (R u103 Z2821 103) 119),(R u119 (R u103 Z2821 103) 119)⟩,⟨Z3849,(R (R Z7587 u28 28) u64 64),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4348,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1329 u28 28),(R Z5411 u84 84),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5954,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3080,(R Z6916 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u72 Z331 72),Z4546,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1488 93),Z5529,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),Z6150,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3315,(R Z7180 u104 104),Z3315,Z3315⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4722,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5644,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2662,(R Z6408 u28 28),Z2662,Z2662⟩,⟨Z3613,(R Z7369 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u24 Z1008 24),Z5298,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5759,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u119 Z2867 119),(R Z6620 u104 104),(R u119 Z2867 119),(R u119 Z2867 119)⟩,⟨Z3881,(R Z7691 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4388,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R u109 Z2320 109),Z6006,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6982 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4586,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1504 29),Z5556,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2523 49),(R Z6202 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,(R Z7243 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5215 u42 42) u106 106),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1762 u106 106),(R (R Z5688 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2749,(R Z6448 u64 64),Z2749,Z2749⟩,⟨Z3647,(R Z7500 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z1127,(R Z5317 u84 84),Z1127,Z1127⟩,⟨Z1957,(R (R Z5798 u42 42) u106 106),Z1957,Z1957⟩,⟨(R Z2970 u42 42),(R Z6710 u64 64),(R Z2970 u42 42),(R Z2970 u42 42)⟩,⟨Z4219,(R Z7725 u28 28),Z4219,Z4219⟩⟩⟩,⟨⟨⟨Z141,Z4448,Z141,Z141⟩,⟨Z1392,(R (R Z5474 u42 42) u106 106),Z1392,Z1392⟩,⟨(R u109 Z2358 109),Z6048,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,Z7029,Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z4650 u42 42) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1556 29),Z5579,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2555 113),Z6258,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3458,(R (R Z7271 u64 64) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z926,Z5234,Z926,Z926⟩,⟨Z1818,Z5706,Z1818,Z1818⟩,⟨Z2777,(R (R Z6531 u28 28) u64 64),Z2777,Z2777⟩,⟨Z3759,Z7537,Z3759,Z3759⟩⟩,⟨⟨Z1160,(R Z5353 u84 84),Z1160,Z1160⟩,⟨Z2042,(R (R Z5842 u42 42) u106 106),Z2042,Z2042⟩,⟨Z3005,(R Z6805 u64 64),Z3005,Z3005⟩,⟨Z4252,(R Z7770 u104 104),Z4252,Z4252⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4262 u84 84),Z7789,(R u1 Z6 1)⟩,⟨(R Z1195 u88 88),(R (R (R Z5366 u42 42) u84 84) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5847 u42 42) u106 106),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z3028,(R Z6817 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u1 Z195 1),Z4462,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1401,(R (R Z5488 u42 42) u106 106),Z1401,Z1401⟩,⟨(R u45 Z2385 45),Z6062,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u119 Z3242 119),(R Z7045 u104 104),(R u119 Z3242 119),(R u119 Z3242 119)⟩⟩,⟨⟨Z512,(R (R Z4656 u42 42) u106 106),Z512,Z512⟩,⟨(R u29 Z1567 29),Z5584,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2575,Z6274,Z2575,Z2575⟩,⟨Z3467,Z7307,Z3467,Z3467⟩⟩,⟨⟨(R Z931 u84 84),Z5242,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u44 Z1823 44),Z5713,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2782,(R Z6540 u104 104),Z2782,Z2782⟩,⟨Z3794,(R Z7544 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4312 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z5399 u42 42) u84 84) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,Z5863,Z2235,Z2235⟩,⟨Z3047,(R Z6861 u104 104),Z3047,Z3047⟩⟩,⟨⟨Z300,Z4510,Z300,Z300⟩,⟨(R (R Z1464 u76 76) u84 84),Z5505,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6116,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3303,Z7128,Z3303,Z3303⟩⟩,⟨⟨(R Z559 u76 76),Z4686,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u80 Z1642 80),(R (R Z5632 u42 42) u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2617 113),Z6379,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3564,(R Z7347 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z986 u84 84),Z5271,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1847,Z5743,Z1847,Z1847⟩,⟨(R u119 (R u103 Z2829 103) 119),Z6584,(R u119 (R u103 Z2829 103) 119),(R u119 (R u103 Z2829 103) 119)⟩,⟨Z3857,(R Z7596 u64 64),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4362,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,Z5421,Z1341,Z1341⟩,⟨(R u45 Z2300 45),Z5976,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3089,Z6946,Z3089,Z3089⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4555,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1493 93),Z5536,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),Z6170,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,(R Z7207 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5193 u84 84),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R Z1734 u42 42),(R (R Z5656 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2675,(R Z6418 u104 104),Z2675,Z2675⟩,⟨Z3619,Z7390,Z3619,Z3619⟩⟩,⟨⟨(R u93 Z1076 93),Z5303,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,(R (R Z5772 u42 42) u106 106),Z1924,Z1924⟩,⟨(R u49 Z2895 49),Z6656,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z4190 u84 84),(R (R Z7697 u28 28) u104 104),(R Z4190 u84 84),(R Z4190 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4410,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1360,(R (R Z5457 u42 42) u106 106),Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z6020,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6993 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4596 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1509 29),(R (R Z5568 u42 42) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2528 49),Z6216,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3382,(R Z7249 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5220,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1788 u39 39),Z5693,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2763,(R (R Z6502 u28 28) u104 104),Z2763,Z2763⟩,⟨Z3679,(R Z7517 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R Z1142 u88 88),(R Z5323 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1972 u104 104),Z5805,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2983,(R Z6753 u28 28),Z2983,Z2983⟩,⟨Z4230,Z7736,Z4230,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4274 u84 84),(R Z7810 u104 104),(R u65 Z19 65)⟩,⟨(R u24 Z1206 24),(R (R (R Z5375 u42 42) u84 84) u106 106),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2122 109),(R (R Z5851 u42 42) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3032,(R Z6833 u28 28),Z3032,Z3032⟩⟩,⟨⟨Z247,Z4478,Z247,Z247⟩,⟨Z1408,(R (R Z5492 u42 42) u106 106),Z1408,Z1408⟩,⟨(R u45 Z2398 45),(R Z6070 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3291,Z7082,Z3291,Z3291⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4662 u42 42) u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1581 93),Z5593,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),(R Z6292 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3495,(R Z7312 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z936,Z5247,Z936,Z936⟩,⟨(R u44 Z1827 44),Z5724,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2786,Z6552,Z2786,Z2786⟩,⟨Z3811,(R Z7556 u64 64),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4322,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1292 93),(R Z5403 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2239 u108 108),Z5867,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3051,(R Z6877 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4527 u42 42) u106 106),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1473 29),(R (R Z5514 u42 42) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),Z6132,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3307,(R Z7137 u104 104),Z3307,Z3307⟩⟩,⟨⟨(R Z563 u76 76),Z4702,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u80 Z1651 80),(R (R Z5636 u42 42) u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2649,Z6390,Z2649,Z2649⟩,⟨Z3575,Z7353,Z3575,Z3575⟩⟩,⟨⟨Z993,Z5280,Z993,Z993⟩,⟨(R (R Z1865 u104 104) u108 108),Z5747,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u119 (R u103 Z2833 103) 119),(R Z6598 u64 64),(R u119 (R u103 Z2833 103) 119),(R u119 (R u103 Z2833 103) 119)⟩,⟨Z3873,(R Z7609 u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z87,Z4376,Z87,Z87⟩,⟨Z1346,Z5427,Z1346,Z1346⟩,⟨(R u109 Z2313 109),(R Z5988 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3099 u108 108),(R Z6951 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z343,Z4565,Z343,Z343⟩,⟨(R u93 Z1497 93),(R (R Z5544 u42 42) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),Z6184,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,Z7217,Z3328,Z3328⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5199 u84 84),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1750,Z5663,Z1750,Z1750⟩,⟨(R Z2679 u84 84),Z6430,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3635,Z7491,Z3635,Z3635⟩⟩,⟨⟨Z1091,Z5307,Z1091,Z1091⟩,⟨Z1940,Z5783,Z1940,Z1940⟩,⟨(R u113 Z2933 113),Z6680,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4199,(R (R Z7709 u28 28) u104 104),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4420,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1383 u28 28),Z5463,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2331 45),(R Z6028 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,(R Z7001 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z455,Z4608,Z455,Z455⟩,⟨(R u93 Z1530 93),Z5572,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2532 49),Z6240,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3433,(R Z7257 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5225,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1798 103),Z5697,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2770,(R Z6514 u28 28),Z2770,Z2770⟩,⟨Z3726,Z7525,Z3726,Z3726⟩⟩,⟨⟨Z1146,(R Z5335 u84 84),Z1146,Z1146⟩,⟨(R Z1976 u104 104),Z5813,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2993 u106 106),(R Z6768 u28 28),(R Z2993 u106 106),(R Z2993 u106 106)⟩,⟨Z4242,(R Z7746 u104 104),Z4242,Z4242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4288 u42 42) u84 84) u106 106),Z7846,(R u65 Z24 65)⟩,⟨(R u24 Z1214 24),(R Z5379 u84 84),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u44 Z2197 44),Z5855,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3037,(R Z6840 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R Z270 u8 8),Z4492,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1412,Z5497,Z1412,Z1412⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6082,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3295,(R Z7087 u104 104),Z3295,Z3295⟩⟩,⟨⟨Z531,(R (R Z4667 u42 42) u106 106),Z531,Z531⟩,⟨(R u93 Z1591 93),Z5603,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2603 113),(R Z6360 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3501,(R Z7321 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z959,Z5255,Z959,Z959⟩,⟨Z1831,(R (R Z5735 u42 42) u106 106),Z1831,Z1831⟩,⟨(R u119 Z2818 119),Z6564,(R u119 Z2818 119),(R u119 Z2818 119)⟩,⟨Z3843,(R (R Z7580 u28 28) u104 104),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4336,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1307,(R Z5408 u84 84),Z1307,Z1307⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5871,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u44 Z3060 44),Z6903,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u72 Z328 72),Z4538,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1485 93),Z5526,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2496 49),(R Z6140 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3312,(R Z7162 u64 64),Z3312,Z3312⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4714,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5641,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2653,(R Z6398 u64 64),Z2653,Z2653⟩,⟨Z3593,(R Z7361 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z5295 u42 42) u106 106),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5754 u42 42) u106 106),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u24 Z2853 24),(R Z6610 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩,⟨Z3878,Z7625,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4383,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1350,Z5432,Z1350,Z1350⟩,⟨(R u109 Z2317 109),Z5996,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3103 u108 108),(R Z6958 u64 64),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u72 Z380 72),Z4582,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1501 29),(R (R Z5552 u42 42) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),Z6196,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3351,(R Z7239 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z755 80),(R Z5206 u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1759 u106 106),Z5671,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6442,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3642,Z7496,Z3642,Z3642⟩⟩,⟨⟨(R u24 Z1108 24),Z5311,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1948,Z5788,Z1948,Z1948⟩,⟨Z2946,(R Z6688 u64 64),Z2946,Z2946⟩,⟨Z4206,(R Z7720 u28 28),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4442 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1389,Z5469,Z1389,Z1389⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6036,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3206,(R Z7014 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4618,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1553,Z5576,Z1553,Z1553⟩,⟨(R u113 Z2552 113),(R Z6252 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3454,(R Z7267 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z906,Z5231,Z906,Z906⟩,⟨(R u103 Z1809 103),Z5701,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2774,(R Z6526 u28 28),Z2774,Z2774⟩,⟨Z3741,Z7533,Z3741,Z3741⟩⟩,⟨⟨(R u24 Z1151 24),(R (R (R Z5345 u42 42) u84 84) u106 106),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u119 (R u103 Z2022 103) 119),(R (R Z5839 u42 42) u106 106),(R u119 (R u103 Z2022 103) 119),(R u119 (R u103 Z2022 103) 119)⟩,⟨(R Z2997 u106 106),(R Z6795 u28 28),(R Z2997 u106 106),(R Z2997 u106 106)⟩,⟨Z4247,Z7761,Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4298 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z5385 u84 84),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2206,Z5859,Z2206,Z2206⟩,⟨Z3043,Z6850,Z3043,Z3043⟩⟩,⟨⟨(R u72 Z286 72),Z4496,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1452,Z5501,Z1452,Z1452⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6098 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3299,(R Z7099 u104 104),Z3299,Z3299⟩⟩,⟨⟨Z555,(R (R Z4672 u42 42) u106 106),Z555,Z555⟩,⟨(R u93 Z1595 93),(R (R Z5610 u42 42) u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6368,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3545,(R Z7331 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z980,Z5263,Z980,Z980⟩,⟨(R u44 Z1835 44),Z5739,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u119 Z2822 119),(R Z6572 u104 104),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3850,Z7588,Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4349,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1330 u28 28),(R Z5412 u84 84),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5958,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3082,Z6918,Z3082,Z3082⟩⟩,⟨⟨(R u72 Z332 72),Z4549,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1489 93),Z5530,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),Z6152,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3316,(R Z7187 u64 64),Z3316,Z3316⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4726,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5645,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,Z6410,Z2665,Z2665⟩,⟨Z3614,(R Z7371 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R Z1013 u28 28),Z5299,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u109 Z1906 109),(R (R Z5768 u42 42) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u119 Z2868 119),(R Z6622 u104 104),(R u119 Z2868 119),(R u119 Z2868 119)⟩,⟨Z3882,(R Z7692 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4394 u42 42) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1356,Z5443,Z1356,Z1356⟩,⟨(R u109 Z2321 109),Z6008,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6984 u28 28) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4587,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1505 29),Z5557,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),(R Z6204 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z7245 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5216,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1763 u106 106),(R (R Z5689 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2750,(R Z6494 u28 28),Z2750,Z2750⟩,⟨Z3649,(R Z7512 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z1128,(R Z5318 u84 84),Z1128,Z1128⟩,⟨Z1967,(R (R Z5799 u42 42) u106 106),Z1967,Z1967⟩,⟨(R Z2972 u42 42),(R Z6712 u64 64),(R Z2972 u42 42),(R Z2972 u42 42)⟩,⟨Z4220,(R (R Z7726 u28 28) u64 64),Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4449,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1394,Z5475,Z1394,Z1394⟩,⟨(R u109 Z2363 109),Z6050,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,(R Z7030 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z4651 u42 42) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1557 29),Z5580,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2556 113),(R Z6262 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3460,(R Z7282 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z927,Z5235,Z927,Z927⟩,⟨Z1819,Z5708,Z1819,Z1819⟩,⟨Z2778,(R (R Z6532 u28 28) u64 64),Z2778,Z2778⟩,⟨Z3762,(R Z7538 u64 64),Z3762,Z3762⟩⟩,⟨⟨(R u119 Z1187 119),(R (R (R Z5356 u42 42) u84 84) u106 106),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2044,(R (R Z5843 u42 42) u106 106),Z2044,Z2044⟩,⟨Z3006,(R Z6807 u28 28),Z3006,Z3006⟩,⟨(R Z4254 u84 84),(R Z7771 u104 104),(R Z4254 u84 84),(R Z4254 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4266 u84 84),(R Z7805 u104 104),(R u1 Z7 1)⟩,⟨(R u24 Z1202 24),(R Z5367 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5848 u42 42) u106 106),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z3029,(R Z6829 u28 28),Z3029,Z3029⟩⟩,⟨⟨(R u65 Z221 65),Z4466,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1404,(R (R Z5489 u42 42) u106 106),Z1404,Z1404⟩,⟨(R u45 Z2386 45),Z6064,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u119 Z3245 119),Z7054,(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4658 u42 42) u106 106),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1568 29),Z5585,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),Z6282,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3488,(R Z7309 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z932 u84 84),Z5243,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1824,(R (R Z5718 u42 42) u106 106),Z1824,Z1824⟩,⟨Z2783,Z6546,Z2783,Z2783⟩,⟨Z3795,(R (R Z7545 u64 64) u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4314,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1281 93),(R (R (R Z5400 u42 42) u84 84) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2236 u108 108),Z5864,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3048,(R (R Z6862 u64 64) u104 104),Z3048,Z3048⟩⟩,⟨⟨Z314,Z4511,Z314,Z314⟩,⟨(R (R Z1465 u76 76) u84 84),Z5506,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u80 Z2471 80),Z6118,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3304,(R Z7129 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R Z560 u76 76),Z4687,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u80 Z1644 80),(R (R Z5633 u42 42) u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2628,Z6380,Z2628,Z2628⟩,⟨Z3566,(R Z7348 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z988,Z5275,Z988,Z988⟩,⟨Z1848,Z5744,Z1848,Z1848⟩,⟨(R u119 (R u103 Z2830 103) 119),Z6590,(R u119 (R u103 Z2830 103) 119),(R u119 (R u103 Z2830 103) 119)⟩,⟨Z3861,(R Z7597 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4366,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1342,Z5422,Z1342,Z1342⟩,⟨(R u45 Z2303 45),Z5978,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3091,(R Z6948 u28 28),Z3091,Z3091⟩⟩,⟨⟨Z340,Z4556,Z340,Z340⟩,⟨(R u93 Z1494 93),Z5537,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),Z6178,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,Z7209,Z3325,Z3325⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5194 u84 84),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1735,Z5657,Z1735,Z1735⟩,⟨(R Z2676 u84 84),(R Z6420 u104 104),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3620,(R Z7391 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u93 Z1077 93),Z5304,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1934,(R (R Z5773 u42 42) u106 106),Z1934,Z1934⟩,⟨(R u113 Z2921 113),Z6664,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4194,(R (R Z7704 u28 28) u64 64),Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4414,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1380,Z5458,Z1380,Z1380⟩,⟨(R u109 Z2326 109),Z6022,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,Z6995,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z441 65),Z4598,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5569 u42 42) u106 106),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2529 49),(R Z6230 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3384,Z7251,Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5221,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,Z5694,Z1789,Z1789⟩,⟨Z2764,(R (R Z6504 u28 28) u104 104),Z2764,Z2764⟩,⟨Z3689,(R (R Z7521 u28 28) u64 64),Z3689,Z3689⟩⟩,⟨⟨(R Z1143 u88 88),(R Z5325 u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1973 u104 104),Z5807,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2985,Z6754,Z2985,Z2985⟩,⟨Z4232,(R Z7742 u104 104),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4278 u84 84),(R (R Z7811 u64 64) u104 104),(R u65 Z21 65)⟩,⟨(R u24 Z1208 24),(R Z5376 u84 84),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 Z2128 109),(R (R Z5852 u42 42) u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3033,(R Z6834 u28 28),Z3033,Z3033⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4486 u42 42) u106 106),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1409,(R (R Z5493 u42 42) u106 106),Z1409,Z1409⟩,⟨(R u109 Z2409 109),(R Z6072 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3292,(R Z7084 u28 28),Z3292,Z3292⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4663 u42 42) u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1582 93),Z5595,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2590 49),Z6350,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3496,Z7314,Z3496,Z3496⟩⟩,⟨⟨Z941,Z5248,Z941,Z941⟩,⟨Z1828,(R (R Z5732 u42 42) u106 106),Z1828,Z1828⟩,⟨(R u119 Z2815 119),Z6558,(R u119 Z2815 119),(R u119 Z2815 119)⟩,⟨Z3813,Z7559,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4323,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1293 93),(R Z5404 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2240 u108 108),Z5868,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3052,Z6887,Z3052,Z3052⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4528 u42 42) u106 106),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1477 29),Z5516,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2492 49),Z6134,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3308,(R Z7146 u104 104),Z3308,Z3308⟩⟩,⟨⟨(R u12 Z567 12),Z4706,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1654 u88 88),(R (R Z5637 u42 42) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2650,Z6392,Z2650,Z2650⟩,⟨Z3578,(R Z7354 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z5292 u42 42) u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5748,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u119 Z2835 119),(R Z6600 u64 64),(R u119 Z2835 119),(R u119 Z2835 119)⟩,⟨Z3874,(R Z7610 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z88,Z4378,Z88,Z88⟩,⟨Z1347,Z5428,Z1347,Z1347⟩,⟨(R u109 Z2314 109),Z5990,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3100,Z6953,Z3100,Z3100⟩⟩,⟨⟨(R u103 Z344 103),Z4566,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1498 93),Z5547,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2516 113),(R Z6190 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3337,(R Z7219 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (R Z5201 u42 42) u84 84) u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1751,(R (R Z5665 u42 42) u106 106),Z1751,Z1751⟩,⟨(R Z2680 u84 84),Z6432,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3637,Z7492,Z3637,Z3637⟩⟩,⟨⟨Z1095,Z5308,Z1095,Z1095⟩,⟨Z1943,Z5784,Z1943,Z1943⟩,⟨(R u113 Z2934 113),Z6682,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4200,(R (R Z7710 u28 28) u104 104),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4422,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1384 u28 28),Z5464,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2332 45),Z6030,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3195,(R Z7010 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z459,Z4610,Z459,Z459⟩,⟨(R u93 Z1531 93),Z5573,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),Z6242,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3434,Z7259,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5228 u42 42) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1799,Z5698,Z1799,Z1799⟩,⟨Z2771,(R Z6516 u28 28),Z2771,Z2771⟩,⟨Z3733,Z7526,Z3733,Z3733⟩⟩,⟨⟨(R Z1147 u88 88),(R Z5338 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u119 (R u103 Z2015 103) 119),Z5815,(R u119 (R u103 Z2015 103) 119),(R u119 (R u103 Z2015 103) 119)⟩,⟨Z2994,Z6769,Z2994,Z2994⟩,⟨Z4243,(R (R Z7747 u64 64) u104 104),Z4243,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4293 u84 84),(R Z7848 u64 64),(R u65 Z25 65)⟩,⟨(R u24 Z1216 24),(R Z5380 u84 84),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u44 Z2198 44),Z5856,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3038,Z6842,Z3038,Z3038⟩⟩,⟨⟨(R u72 Z276 72),Z4493,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1440,Z5498,Z1440,Z1440⟩,⟨(R u109 Z2420 109),Z6084,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3296,Z7089,Z3296,Z3296⟩⟩,⟨⟨Z550,(R (R Z4668 u42 42) u106 106),Z550,Z550⟩,⟨(R u93 Z1592 93),Z5606,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2604 113),Z6362,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3505,Z7322,Z3505,Z3505⟩⟩,⟨⟨Z960,Z5259,Z960,Z960⟩,⟨(R u44 Z1832 44),(R (R Z5736 u42 42) u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u119 (R u103 Z2819 103) 119),(R Z6566 u64 64),(R u119 (R u103 Z2819 103) 119),(R u119 (R u103 Z2819 103) 119)⟩,⟨Z3847,(R Z7582 u28 28),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4342 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1327,(R Z5409 u84 84),Z1327,Z1327⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5872,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u44 Z3066 44),Z6907,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u72 Z329 72),Z4542,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1486 93),Z5527,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2497 49),Z6146,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3313,Z7165,Z3313,Z3313⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4718,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5642,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2654,(R Z6400 u64 64),Z2654,Z2654⟩,⟨Z3595,(R Z7362 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z5296 u42 42) u106 106),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5757,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u24 Z2856 24),(R Z6612 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩,⟨Z3879,(R Z7688 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4386,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1353,(R (R Z5436 u42 42) u106 106),Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R Z5998 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3104 u108 108),(R Z6963 u104 104),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4583,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1502 29),Z5554,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),Z6198,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,(R (R Z7240 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z776,Z5208,Z776,Z776⟩,⟨(R Z1760 u106 106),Z5675,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2734,Z6444,Z2734,Z2734⟩,⟨Z3644,Z7498,Z3644,Z3644⟩⟩,⟨⟨(R u24 Z1111 24),Z5312,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1949,(R (R Z5796 u42 42) u106 106),Z1949,Z1949⟩,⟨Z2959,Z6704,Z2959,Z2959⟩,⟨Z4210,(R (R Z7722 u28 28) u64 64),Z4210,Z4210⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4443 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,Z5471,Z1390,Z1390⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6038,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3207,(R (R Z7015 u64 64) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u14 Z476 14),Z4619,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1554 29),Z5577,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2553 113),Z6254,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3455,(R Z7269 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z907,Z5232,Z907,Z907⟩,⟨(R u103 Z1810 103),Z5702,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2775,(R Z6528 u28 28),Z2775,Z2775⟩,⟨Z3756,Z7534,Z3756,Z3756⟩⟩,⟨⟨(R u24 Z1154 24),(R Z5347 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5840 u42 42) u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2998 u106 106),(R Z6798 u104 104),(R Z2998 u106 106),(R Z2998 u106 106)⟩,⟨Z4250,(R Z7762 u64 64),Z4250,Z4250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4302 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z5388 u84 84),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2209,Z5860,Z2209,Z2209⟩,⟨Z3044,(R Z6855 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u72 Z289 72),Z4498,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5502,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2424 109),(R Z6100 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3300,(R Z7118 u28 28),Z3300,Z3300⟩⟩,⟨⟨Z556,Z4676,Z556,Z556⟩,⟨Z1606,Z5612,Z1606,Z1606⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6370 u104 104),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3546,(R Z7343 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z983 u84 84),Z5264,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u44 Z1836 44),Z5740,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u119 (R u103 Z2823 103) 119),Z6578,(R u119 (R u103 Z2823 103) 119),(R u119 (R u103 Z2823 103) 119)⟩,⟨Z3854,(R Z7589 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4350,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1333 u28 28),(R Z5416 u84 84),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5960,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3083,(R Z6921 u28 28),Z3083,Z3083⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4550,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1490 93),Z5531,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z6158,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,(R Z7204 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z688 14),Z4728,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5646,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2666,Z6412,Z2666,Z2666⟩,⟨Z3615,(R Z7375 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z1042,Z5300,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5769 u42 42) u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u119 Z2871 119),(R Z6624 u104 104),(R u119 Z2871 119),(R u119 Z2871 119)⟩,⟨Z3883,(R Z7694 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4395 u42 42) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1357,(R (R Z5447 u42 42) u106 106),Z1357,Z1357⟩,⟨(R u109 Z2322 109),Z6010,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6986 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z406,Z4588,Z406,Z406⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5558,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2525 49),Z6210,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3372,(R Z7246 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5217,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1765,(R (R Z5690 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2754,(R Z6496 u28 28),Z2754,Z2754⟩,⟨Z3651,(R Z7513 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z1138,(R (R (R Z5320 u42 42) u84 84) u106 106),Z1138,Z1138⟩,⟨Z1968,(R (R Z5800 u42 42) u106 106),Z1968,Z1968⟩,⟨Z2973,(R Z6723 u104 104),Z2973,Z2973⟩,⟨(R (R Z4226 u42 42) u106 106),(R (R Z7731 u28 28) u64 64),(R (R Z4226 u42 42) u106 106),(R (R Z4226 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4450,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1395,Z5476,Z1395,Z1395⟩,⟨(R (R Z2381 u78 78) u106 106),Z6052,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R (R Z3233 u55 55) u64 64),(R Z7036 u64 64),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4652 u42 42) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1564 29),Z5581,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),(R Z6264 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,Z7285,Z3462,Z3462⟩⟩,⟨⟨Z928,Z5236,Z928,Z928⟩,⟨(R u44 Z1820 44),(R (R Z5710 u42 42) u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2779,Z6534,Z2779,Z2779⟩,⟨Z3763,(R Z7540 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u119 Z1190 119),(R Z5358 u84 84),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2047,(R (R Z5844 u42 42) u106 106),Z2047,Z2047⟩,⟨Z3018,Z6808,Z3018,Z3018⟩,⟨(R Z4256 u84 84),(R Z7773 u104 104),(R Z4256 u84 84),(R Z4256 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33391 ok33391)
