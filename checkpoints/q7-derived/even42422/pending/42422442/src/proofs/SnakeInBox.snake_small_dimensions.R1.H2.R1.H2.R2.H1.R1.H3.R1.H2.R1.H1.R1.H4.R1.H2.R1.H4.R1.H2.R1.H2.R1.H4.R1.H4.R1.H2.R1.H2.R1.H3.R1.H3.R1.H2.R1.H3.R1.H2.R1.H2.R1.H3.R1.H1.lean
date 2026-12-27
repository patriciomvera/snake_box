import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s37502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 5460866824533992112136) (lf 57349)) (node (lf 127555698213000) (lf 954868685058244672) (lf 738672805482364950) (lf 127555698213000)) (node (lf 57729259987013) (lf 9298275992726942973982) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 136347495546956) (lf 16577781959) (lf 16577781959))) (node (node (lf 598025) (lf 3424599) (lf 8781541966586139164680) (lf 598025)) (node (lf 11216124835161333678124) (lf 1080980466318344259) (lf 882806686598234160) (lf 11216124835161333678124)) (node (lf 44535523156041) (lf 810743595539005486) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449960527) (lf 936833943771676680) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161191059) (lf 107215269134364) (lf 891789696731316236) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 954862082686615580) (lf 9076843033735778336848) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 900818886621462580) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028021) (lf 1130538755930636302) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10551960965571011592206) (lf 1008900880973791267) (lf 936826793187737614) (lf 10551960965571011592206)) (node (lf 1135012671898681516) (lf 7895981169550786134046) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 14967038111) (lf 9298122883533751631926) (lf 14967038111) (lf 14967038111)) (node (lf 2072827) (lf 108862053597232) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335443) (lf 3506479) (lf 7231763262812585050120) (lf 1335443)) (node (lf 59926672416781) (lf 109962102161480) (lf 7305793441184017317910) (lf 59926672416781)) (node (lf 57729796874249) (lf 9150395803058917769260) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 963886874261880910) (lf 15638257865) (lf 15638257865))) (node (node (lf 24740957888523) (lf 3260777) (lf 6789041407241773760524) (lf 24740957888523)) (node (lf 64324987412517) (lf 1135030264486920288) (lf 1044949469739221040) (lf 64324987412517)) (node (lf 16107962577) (lf 7822284274044454305838) (lf 16107962577) (lf 16107962577)) (node (lf 7584211049) (lf 738675560435449868) (lf 7584211049) (lf 7584211049))) (node (node (lf 116560313360516) (lf 131948912074780) (lf 8560172032700990390284) (lf 116560313360516)) (node (lf 136901614297269) (lf 105558217064476) (lf 136901614297269) (lf 136901614297269)) (node (lf 12691900407449786155080) (lf 1116991671688085556) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 66528440148023) (lf 1062934734143586324) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1351843) (lf 107214061289518) (lf 9076734911060837531662) (lf 1351843)) (node (lf 12819226783) (lf 7896017198347805163550) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 954868679756578880) (lf 1990887) (lf 1990887)) (node (lf 1024113) (lf 1130512370469748792) (lf 1024113) (lf 1024113)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 7231799291609604079624) (lf 13221568645)) (node (lf 1062944631225090188) (lf 1135017070347386952) (lf 7674593222366639472676) (lf 1062944631225090188)) (node (lf 1044949476249747592) (lf 900814488574951468) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15772246187) (lf 9150593983432754987092) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723143) (lf 3277175) (lf 8559955859918876213260) (lf 5301723143)) (node (lf 101716973625493) (lf 1080950779503951900) (lf 8560181064089500958776) (lf 101716973625493)) (node (lf 5704818709) (lf 1135002771931103278) (lf 5704818709) (lf 5704818709)) (node (lf 132507192107217) (lf 1044920335097200652) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 819742003734659206) (lf 864777994370547742) (lf 9003074034455920082956) (lf 819742003734659206)) (node (lf 1564861) (lf 116553870311452) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 7379562420672666271798) (lf 1728715) (lf 1728715)) (node (lf 1112522164304265398) (lf 1130537656955863062) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125906229502117) (lf 954862082686738484) (lf 9002758786880050085908) (lf 125906229502117)) (node (lf 1728707) (lf 8855301933377975222302) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 8855401031261475225664) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 1130534361507938372) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 1071931485487235080) (lf 2617434119)) (node (lf 131403384938639) (lf 138546787221571) (lf 8707755005684329529380) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 1116987273641574444) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 1130481580922486792) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3288457225) (lf 3539327) (lf 738667307924226060) (lf 3288457225)) (node (lf 93694038668630720082395158) (lf 810743593928343580) (lf 8560226106682844512324) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 9150666020136072118318) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 1130494775464869902) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261038683465875464) (lf 1135014319085289502) (lf 8781325797102559870990) (lf 1261038683465875464)) (node (lf 1548349) (lf 1135023662652096540) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 954863182198439990) (lf 8389369885) (lf 8389369885)) (node (lf 66528306077753) (lf 1130511269750145062) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005875364007) (lf 954863182198366262) (lf 9076680871163843870740) (lf 127005875364007)) (node (lf 1630279) (lf 1134993975838081054) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1117002666804363336) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 1130537660848177232) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 6789032397843495747592) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 963875879145463872) (lf 8560027923010472411158) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 7822203208151649861676) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1080980466318344268) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3391835) (lf 8707800026287440527368) (lf 1138699)) (node (lf 3691405331) (lf 1117009268907638868) (lf 1062950674377408560) (lf 3691405331)) (node (lf 5436465225) (lf 9297969756748374245422) (lf 5436465225) (lf 5436465225)) (node (lf 132507192090799) (lf 1130533257969762312) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 5100822556) (lf 1071933684510490636) (lf 1220629)) (node (lf 1515577) (lf 1116991671687872540) (lf 8781713156148537688168) (lf 1515577)) (node (lf 6510272597) (lf 9150485879449511854132) (lf 6510272597) (lf 6510272597)) (node (lf 139104664461525) (lf 1130494775867523092) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12819095703) (lf 1080971124496269356) (lf 1107963581577953294) (lf 12819095703)) (node (lf 532543) (lf 7379481342685233922078) (lf 532543) (lf 532543)) (node (lf 15101321425) (lf 9150666024534118629430) (lf 15101321425) (lf 15101321425)) (node (lf 8389566573) (lf 127553751547952) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 872488965) (lf 3244337) (lf 8781289765007005958152) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 954873077803057219) (lf 7674737329858134196246) (lf 90673421238059478307651596)) (node (lf 110514274869385) (lf 7896026213243641315372) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016101) (lf 1080981565829988430) (lf 16712016101) (lf 16712016101))) (node (node (lf 5167620109) (lf 3244397) (lf 8559928838321111941132) (lf 5167620109)) (node (lf 64325255864341) (lf 1135039060579942512) (lf 1062977062656868400) (lf 64325255864341)) (node (lf 5839167571) (lf 900815588086579246) (lf 5839167571) (lf 5839167571)) (node (lf 7584210993) (lf 76969035390988) (lf 7584210993) (lf 7584210993))) (node (node (lf 5838659603) (lf 136352529055772) (lf 8560181039900245147660) (lf 5838659603)) (node (lf 12953526453) (lf 1080969471201902620) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 8855392017465150701620) (lf 778315) (lf 778315)) (node (lf 136905775538391) (lf 1130494776001740822) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1351717) (lf 1080971124630487086) (lf 6124994653782087483412) (lf 1351717)) (node (lf 4362543153) (lf 7379517371482252951582) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 1135012667535753280) (lf 1925315) (lf 1925315)) (node (lf 991329) (lf 1130533261190987832) (lf 991329) (lf 991329)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 9076473698983914684424) (lf 11074183301)) (node (lf 1433647) (lf 116553870311491) (lf 936838887815643172) (lf 1433647)) (node (lf 7181295691) (lf 9150485875051465343020) (lf 7181295691) (lf 7181295691)) (node (lf 59930564993069) (lf 9298276022413756923988) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 43433863667727) (lf 3219847) (lf 9076464693983683182604) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 810742494416699420) (lf 8707800052675719594040) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 1080959575597367342) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507124990160) (lf 1130533258238197772) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 963870386419851398) (lf 89620801486878) (lf 666610813397794830) (lf 963870386419851398)) (node (lf 2056381) (lf 136347495530524) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 8855301946572114755638) (lf 1663131) (lf 1663131)) (node (lf 8121147509) (lf 90170355744804) (lf 8121147509) (lf 8121147509))) (node (node (lf 10846928735012479320070) (lf 1008905283517022260) (lf 936830091722620948) (lf 10846928735012479320070)) (node (lf 46734412128261) (lf 900806792127774750) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 9298167925027583557696) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 1044943975603830854) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 7674674271766769500168) (lf 10134560903)) (node (lf 1071952929991475342) (lf 117653516173379) (lf 9002947946860493013028) (lf 1071952929991475342)) (node (lf 61028197556295) (lf 9298113870836938735660) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091565) (lf 738675560167014408) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5435924489) (lf 86865915133980) (lf 7674584201973245181964) (lf 5435924489)) (node (lf 93696104730989123407757334) (lf 95662612267036) (lf 9076734940747651481668) (lf 93696104730989123407757334)) (node (lf 7986667543) (lf 7379517383576880857140) (lf 7986667543) (lf 7986667543)) (node (lf 68727597867061) (lf 1130504671069667342) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 221203) (lf 819749701120606252) (lf 6789140487533087719438) (lf 221203)) (node (lf 4094074925) (lf 1080987063388209180) (lf 4094074925) (lf 4094074925)) (node (lf 138553499295956) (lf 1116992771199696950) (lf 138553499295956) (lf 138553499295956)) (node (lf 991289) (lf 1130531060959739942) (lf 991289) (lf 991289))) (node (node (lf 15637733541) (lf 1080971125167358006) (lf 9076689878363098628116) (lf 15637733541)) (node (lf 98531217821732469624815622) (lf 1116979577060179998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 9298113886230101524552) (lf 7449927751) (lf 7449927751)) (node (lf 3473693) (lf 1130534363923857512) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 8559919828922833928200) (lf 1597573)) (node (lf 11745452171) (lf 1080969471201927232) (lf 828744798566744086) (lf 11745452171)) (node (lf 5436416069) (lf 9150368781461153497132) (lf 5436416069) (lf 5436416069)) (node (lf 13282196222757368004680) (lf 1117010363385823308) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11476770955) (lf 3514795) (lf 8781695088973470040072) (lf 11476770955)) (node (lf 16308936883) (lf 1117010363385823299) (lf 936856480001851440) (lf 16308936883)) (node (lf 6510223437) (lf 819750794927980590) (lf 6510223437) (lf 6510223437)) (node (lf 1080995317913796782) (lf 1130537656016338952) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5704687637) (lf 116553870237724) (lf 7305739392490930634764) (lf 5704687637)) (node (lf 4362543159) (lf 100060658843676) (lf 9076897092324469669996) (lf 4362543159)) (node (lf 991319) (lf 963869282075770932) (lf 991319) (lf 991319)) (node (lf 9298276040563618513076) (lf 828747553519894548) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15101075615) (lf 1135014320024813612) (lf 7674728318260832927758) (lf 15101075615)) (node (lf 4228243487) (lf 7895990176750040891422) (lf 4228243487) (lf 4228243487)) (node (lf 942181) (lf 900825483825446976) (lf 942181) (lf 942181)) (node (lf 1139548161054703836) (lf 130852286480432) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483134469) (lf 3473717) (lf 7231790284410349322248) (lf 2483134469)) (node (lf 130303739125925) (lf 1080973872671359048) (lf 8781587010278994346006) (lf 130303739125925)) (node (lf 128107132035269) (lf 7379562415175108132908) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 1117015860944044110) (lf 16175145161) (lf 16175145161))) (node (node (lf 9463480452) (lf 3482023) (lf 5534689831825006821388) (lf 9463480452)) (node (lf 93091568025198314593337380) (lf 783713199668314140) (lf 1099008059235991600) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 8855337970971087274030) (lf 14295916691) (lf 14295916691)) (node (lf 7584194641) (lf 1130504670935449612) (lf 7584194641) (lf 7584194641))) (node (node (lf 47832446984211) (lf 774708756708950046) (lf 8560226075896518934540) (lf 47832446984211)) (node (lf 1116998273120780468) (lf 109956397858844) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810643) (lf 9150548929844295155764) (lf 1810643) (lf 1810643)) (node (lf 136905775308983) (lf 1130504671606538262) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88255274414894044026257412) (lf 819754099167117364) (lf 8559964871516177481748) (lf 88255274414894044026257412)) (node (lf 106115624304824) (lf 7896026205547059920926) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 1116998268757852224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 794689) (lf 891820488761327684) (lf 794689) (lf 794689)))) (node (node (node (lf 1105927) (lf 3408193) (lf 7674593206973476683784) (lf 1105927)) (node (lf 61026184060967) (lf 123158389325900) (lf 1107975676205858852) (lf 61026184060967)) (node (lf 59928820162629) (lf 963864884029259820) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429645) (lf 9298276023513268551766) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 86871016292486) (lf 3473789) (lf 6789077436038792790028) (lf 86871016292486)) (node (lf 9002857884217955877012) (lf 94563100622876) (lf 9076843020541638803512) (lf 9002857884217955877012)) (node (lf 134705007206549) (lf 9150539919346505515054) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986913395) (lf 1130537656284774412) (lf 7986913395) (lf 7986913395))) (node (node (lf 188437) (lf 954849988058832926) (lf 8781316789903305113614) (lf 188437)) (node (lf 2056383) (lf 123151745400860) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 900819986267308086) (lf 6510321741) (lf 6510321741)) (node (lf 8121147449) (lf 936838892849070116) (lf 8121147449) (lf 8121147449))) (node (node (lf 88859811120685952352403462) (lf 1135006073083625524) (lf 7674674278363839266836) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 8855337962174994251806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 109956397891656) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 1071965573368102982) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 8560172030501967134728) (lf 11208351879)) (node (lf 35737416622125) (lf 136347495546947) (lf 828753594659766310) (lf 35737416622125)) (node (lf 61028197523471) (lf 9298122878036193493036) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080994218402152620) (lf 85221278351368) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1225023080049508360) (lf 95668450738204) (lf 9076536751577721241612) (lf 1225023080049508360)) (node (lf 101717107859607) (lf 1008901980485435420) (lf 8707800060372300988486) (lf 101717107859607)) (node (lf 118211661586583) (lf 7379562419573154644020) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434528969722038816768052) (lf 1130512367651176462) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269899) (lf 900827139401121836) (lf 8560027918612425900046) (lf 1269899)) (node (lf 8389107757) (lf 1135039055815114780) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 1080963973643878454) (lf 6376054863) (lf 6376054863)) (node (lf 136905775456441) (lf 1130534359494672422) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416491657) (lf 1135014320695902262) (lf 9076734914359372414996) (lf 12416491657)) (node (lf 1035945575462789314) (lf 8855392005370522796062) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 9150593976835685220424) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 1130534364192292972) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3506477) (lf 5460875831733246869512) (lf 1597575)) (node (lf 26941055131685) (lf 1135012667535679552) (lf 1107967979624464406) (lf 26941055131685)) (node (lf 4899512329) (lf 810742496027377708) (lf 4899512329) (lf 4899512329)) (node (lf 132506789404873) (lf 1135030259721961548) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 5534662810227242549260) (lf 7453250302387237781643)) (node (lf 1482805) (lf 1080987068958376032) (lf 1062958370958917680) (lf 1482805)) (node (lf 7584096337) (lf 9150404811357684154414) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 666609712476880908) (lf 1974385) (lf 1974385))) (node (node (lf 116558232961156) (lf 123156241842204) (lf 9002839847275296391180) (lf 116558232961156)) (node (lf 8120705081) (lf 1080963973643681820) (lf 8120705081) (lf 8120705081)) (node (lf 991317) (lf 954862082686828596) (lf 991317) (lf 991317)) (node (lf 9298276040562678857908) (lf 1130512368053829652) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1835200) (lf 878307492130979886) (lf 9076689875064563744782) (lf 1835200)) (node (lf 12953575599) (lf 7379508364282998194206) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 8855337980866691924032) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 138005084799024) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 8781316786604770230280) (lf 4630814725)) (node (lf 130303739076749) (lf 1117002666804314179) (lf 9076897045045469675542) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 7896071249239915102252) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 1135043453861691470) (lf 16040960235) (lf 16040960235))) (node (node (lf 11543879812) (lf 3309941) (lf 6789068428839538032652) (lf 11543879812)) (node (lf 101716973740181) (lf 86866653331484) (lf 8560172056890246201400) (lf 101716973740181)) (node (lf 8929188018558074372242) (lf 963865983540887598) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129454063665) (lf 1130512367516958732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145171) (lf 810737553727979550) (lf 9076734909961325903884) (lf 118209782145171)) (node (lf 516147) (lf 1080973869248479260) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 9298167918430513791028) (lf 1827027) (lf 1827027)) (node (lf 1117028513516142774) (lf 1130531059885998102) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 12148056197) (lf 900827139937992756) (lf 7674584206371291693076) (lf 12148056197)) (node (lf 680003) (lf 7379562407478526738462) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 8855392024062220468288) (lf 7047258181) (lf 7047258181)) (node (lf 8389533761) (lf 1130531062973005892) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 891787497708060680) (lf 4764803079)) (node (lf 61026049777679) (lf 136350381572172) (lf 7674728330355460833316) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 1135001672419475500) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824881924623630630988) (lf 9298276037806919712880) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 783713206178758790) (lf 3383707) (lf 8707538819708075819020) (lf 783713206178758790)) (node (lf 65424767508519) (lf 1008900880973791260) (lf 8707755023276515573828) (lf 65424767508519)) (node (lf 1098999269653364884) (lf 9298122879135705120814) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662547) (lf 698140415144149006) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825377289) (lf 1116982328389730334) (lf 7231799294908138962958) (lf 3825377289)) (node (lf 1400987) (lf 963886874261880860) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 8855337975369133785142) (lf 8389369941) (lf 8389369941)) (node (lf 8121131113) (lf 1071946881670430756) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282290311) (lf 900819991971561526) (lf 7305793440084505690132) (lf 12282290311)) (node (lf 954873085387358340) (lf 954849988058906654) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547813) (lf 1117002666804346952) (lf 16443547813) (lf 16443547813)) (node (lf 3408145) (lf 1130531063778312272) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 9076680864566774104072) (lf 13356032135)) (node (lf 7583703087) (lf 138551552344142) (lf 7305793449980110340134) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 9150666019036560490540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 882790748243132424) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 100066497314844) (lf 8560036924712169029644) (lf 1204243)) (node (lf 135802505322647) (lf 864790088797028380) (lf 9076843028238220197958) (lf 135802505322647)) (node (lf 135804653068439) (lf 7896071253637961613364) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664576213) (lf 1062934733740933134) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998020038606860) (lf 107213927071788) (lf 747675606690611214) (lf 10478164998020038606860)) (node (lf 16980123837) (lf 7379472335485979164702) (lf 16980123837) (lf 16980123837)) (node (lf 6375989279) (lf 9150539923744552026166) (lf 6375989279) (lf 6375989279)) (node (lf 136905708437688) (lf 101165472088112) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 101166211170440) (lf 105564055633984) (lf 9003074038853966594068) (lf 101166211170440)) (node (lf 1035945575395639430) (lf 9150548917749667250206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 9298276015816687157320) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 1130537662861443182) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 5534653800828964536328) (lf 286725)) (node (lf 127555698196616) (lf 954868679756505152) (lf 6789140491931134230550) (lf 127555698196616)) (node (lf 40136939708425) (lf 7379481350381815316524) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 138546787237964) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490004103) (lf 3211609) (lf 9002902895471056437256) (lf 13490004103)) (node (lf 1466419) (lf 1080980471888609364) (lf 891813885987192880) (lf 1466419)) (node (lf 53331750412365) (lf 810743595673223214) (lf 53331750412365) (lf 53331750412365)) (node (lf 61030076637231) (lf 1044920334828765192) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12013723795) (lf 109962102112284) (lf 936825693676109836) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 963869282075574300) (lf 8781713142954398154832) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 7822320306140008218676) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641205973) (lf 698140415546802196) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960982613777399830) (lf 1008900885470511148) (lf 1044913185855242254) (lf 10551960982613777399830)) (node (lf 1564735) (lf 8855211861385427648542) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8855446061760190873654) (lf 1843297) (lf 1843297)) (node (lf 2056435) (lf 138001997414448) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597587) (lf 3522863) (lf 7305550239107557474312) (lf 1597587)) (node (lf 59926403915789) (lf 109956397858883) (lf 7674728322658879438870) (lf 59926403915789)) (node (lf 7047028745) (lf 9297969755648862617644) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803301) (lf 1080980466318344270) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1946263557) (lf 3309929) (lf 7231763265011608305676) (lf 1946263557)) (node (lf 64324987412501) (lf 1117024659922944112) (lf 1062963868517138480) (lf 64324987412501)) (node (lf 131956429430984) (lf 7896071250339426730030) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856913489) (lf 1130493675819008012) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 131954482479132) (lf 8707745985290935238668) (lf 1237015)) (node (lf 12953526455) (lf 105558351282204) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 1135006070466002996) (lf 778333) (lf 778333)) (node (lf 65428660084791) (lf 1071941933398343700) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1368227) (lf 954858789453594670) (lf 8781695092272004923406) (lf 1368227)) (node (lf 1581121) (lf 8855247890182446678046) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 963875879145537600) (lf 1892547) (lf 1892547)) (node (lf 1024097) (lf 1130517868027969592) (lf 1024097) (lf 1024097)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 7305586267904576503816) (lf 10000375941)) (node (lf 1062952877763674252) (lf 5235114051) (lf 828752495148138532) (lf 1062952877763674252)) (node (lf 1044949476249731208) (lf 900814488709169196) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 9298167936022699835476) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154370575) (lf 3342711) (lf 8707529812508821061644) (lf 3154370575)) (node (lf 134702591025317) (lf 1116979577059786780) (lf 8781541992974418231352) (lf 134702591025317)) (node (lf 64327135043605) (lf 954858784151945262) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 1130531059214909452) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963857191810515078) (lf 900809546275553310) (lf 9076861010750892507148) (lf 963857191810515078)) (node (lf 1548467) (lf 117653516156956) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 864791189114060854) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 1130538756467507222) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113556504708) (lf 963869287243235380) (lf 828743699055116308) (lf 8412526040113556504708)) (node (lf 1613893) (lf 9150449838557864919070) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 9150548936441364922432) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 1130537660042870852) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 1098953083654111240) (lf 4764917767)) (node (lf 131404458745999) (lf 138551552344140) (lf 8560226089090658467876) (lf 131404458745999)) (node (lf 61028331806795) (lf 1135001672419491884) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104127639725) (lf 698139315229851656) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435940873) (lf 3211649) (lf 6789140486433576091660) (lf 5435940873)) (node (lf 93696104730989123407855654) (lf 819750793317302300) (lf 8707800059272789360708) (lf 93696104730989123407855654)) (node (lf 6376054807) (lf 9298239972726016966702) (lf 6376054807) (lf 6376054807)) (node (lf 9224480056519836713138) (lf 85221681004558) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 783720904101576748) (lf 9076473702282449567758) (lf 1269787)) (node (lf 4362575925) (lf 1080981565829988380) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 963870381587398710) (lf 15101305045) (lf 15101305045)) (node (lf 8121131065) (lf 891803996086911014) (lf 8121131065) (lf 8121131065))) (node (node (lf 8486322024707295297670) (lf 963870381587324982) (lf 7674737328758622568468) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 954849988058923038) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 1135017065582280776) (lf 7986815079) (lf 7986815079)) (node (lf 3375389) (lf 1130538760359821392) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 7231754255613330292744) (lf 1138821)) (node (lf 11745468587) (lf 1008911880586788928) (lf 747680004737122326) (lf 11745468587)) (node (lf 7047028807) (lf 7895990184446622285868) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487820872) (lf 1117009263874179148) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1006739467) (lf 3473755) (lf 8781587002582412951560) (lf 1006739467)) (node (lf 7717969971) (lf 1135023665269669972) (lf 1098979471933243440) (lf 7717969971)) (node (lf 6510223439) (lf 7084369475098456277038) (lf 6510223439) (lf 6510223439)) (node (lf 132507192058031) (lf 1071941932593037320) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3557007381) (lf 13086851100) (lf 1098955282677366796) (lf 3557007381)) (node (lf 35737953558581) (lf 1135006070465789980) (lf 9076861061328427384936) (lf 35737953558581)) (node (lf 712789) (lf 9298059832039456702516) (lf 712789) (lf 712789)) (node (lf 139104664330421) (lf 85222083657748) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095695) (lf 1116987276527599660) (lf 7674674275065304383502) (lf 12819095695)) (node (lf 4228309039) (lf 783713201681711134) (lf 4228309039) (lf 4228309039)) (node (lf 15101305041) (lf 9298239977124063477814) (lf 15101305041) (lf 15101305041)) (node (lf 8389566525) (lf 138004279394352) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 5534689829625983565832) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 954873085252239432) (lf 8560181045397803286550) (lf 90673421238057828838834188)) (node (lf 128107132035271) (lf 8264961094718503436332) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 1117010363385823310) (lf 15638241481) (lf 15638241481))) (node (node (lf 5167751181) (lf 3309933) (lf 8707502790911056789516) (lf 5167751181)) (node (lf 33538661720085) (lf 1135043456478969976) (lf 1071984262045827120) (lf 33538661720085)) (node (lf 7718215763) (lf 900815588220796974) (lf 7718215763) (lf 7718215763)) (node (lf 62129856716849) (lf 85221546786828) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3691241495) (lf 138549404860444) (lf 8707754992490189996044) (lf 3691241495)) (node (lf 136902151184565) (lf 1116998268757737500) (lf 136902151184565) (lf 136902151184565)) (node (lf 680011) (lf 9150539922645040398388) (lf 680011) (lf 680011)) (node (lf 136905775538359) (lf 85222217875478) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10773348927599370608674) (lf 1116988376039227438) (lf 675621311187435540) (lf 10773348927599370608674)) (node (lf 11806208975238779568176) (lf 819741998700740638) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 954868679756595264) (lf 1925283) (lf 1925283)) (node (lf 991297) (lf 1130534360702631992) (lf 991297) (lf 991297)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 738665108900970504) (lf 13221666949)) (node (lf 26941189349415) (lf 117653516156995) (lf 1044925280483147812) (lf 26941189349415)) (node (lf 15772246155) (lf 9298059827641410191404) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 9298167937122211463254) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938911371) (lf 3391869) (lf 6051207673089068548108) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 819749693805658140) (lf 8781587028970692018232) (lf 9002857885867424759972)) (node (lf 134704470319253) (lf 1116988373153202222) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507124957392) (lf 1071941932861472780) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7896026205551422750854) (lf 86866519416862) (lf 6789068429939049660430) (lf 7896026205551422750854)) (node (lf 1564851) (lf 138546787221532) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 9150449851752004452406) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393785) (lf 137999715532836) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10847144912193109418018) (lf 1008905279020490804) (lf 1071938082557001748) (lf 10847144912193109418018)) (node (lf 97926681115943860034904130) (lf 7822320294045380313118) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443580645) (lf 9150666030031676768320) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 1130531063107223622) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 8781478916191355863048) (lf 11208302727)) (node (lf 1071961176664260750) (lf 123151745400899) (lf 9076734923155465437220) (lf 1071961176664260750)) (node (lf 43435743043599) (lf 8265105209906579554348) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127590573) (lf 747682759421771784) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5436219405) (lf 94568939094044) (lf 8560027917512914272268) (lf 5436219405)) (node (lf 101717107957927) (lf 95662746484764) (lf 9076843027138708570180) (lf 101717107957927)) (node (lf 65426780905495) (lf 7822239241346715402292) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528305913909) (lf 882790748645785614) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 221195) (lf 864785697394393132) (lf 7231862345302922264590) (lf 221195)) (node (lf 4094074909) (lf 1117015860944044060) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1135007169977614390) (lf 1826911) (lf 1826911)) (node (lf 8121032761) (lf 1062940781927301158) (lf 8121032761) (lf 8121032761))) (node (node (lf 12416508041) (lf 1116992774085738550) (lf 8560226080294565445652) (lf 12416508041)) (node (lf 98531217821735768159698950) (lf 1134993975838097438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 8855401035659521736776) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 1130537662458789992) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 8707493781512778776584) (lf 1138823)) (node (lf 15772016811) (lf 1116998271643877440) (lf 882787994900496406) (lf 15772016811)) (node (lf 57729796874309) (lf 9297942734051098345516) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044872) (lf 1135024762163740748) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13624254603) (lf 3162467) (lf 9076842994153359736840) (lf 13624254603)) (node (lf 12282388627) (lf 1135024764781297750) (lf 1044942872669356080) (lf 12282388627)) (node (lf 7583965261) (lf 7896026214343152943150) (lf 7583965261) (lf 7583965261)) (node (lf 131957436268718) (lf 1107970729612066824) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 46732801187861) (lf 117658683621404) (lf 7674674273965792755724) (lf 46732801187861)) (node (lf 8120639543) (lf 100060793061404) (lf 8120639543) (lf 8120639543)) (node (lf 6510256201) (lf 1008905279020564532) (lf 6510256201) (lf 6510256201)) (node (lf 9298276040563618382004) (lf 1130504671472320532) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1573022) (lf 810743601377476654) (lf 8560172033800502018062) (lf 1573022)) (node (lf 516143) (lf 8855220868584682405918) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 7822320312737077985344) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703804) (lf 138004682096688) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 7305577260705321746440) (lf 4630618117)) (node (lf 130303739125901) (lf 1080973869248479299) (lf 9076734915458884042774) (lf 130303739125901)) (node (lf 114912455598217) (lf 864785691555921964) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016073) (lf 1135030259721961550) (lf 16712016073) (lf 16712016073))) (node (node (lf 94567463469188) (lf 3473779) (lf 6051198665889813790732) (lf 94567463469188)) (node (lf 93091568025198314593337364) (lf 864777994168942620) (lf 1108015258624950320) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 9150485876150976970798) (lf 16309215443) (lf 16309215443)) (node (lf 7584194609) (lf 882790748511567884) (lf 7584194609) (lf 7584194609))) (node (node (lf 47832447049751) (lf 774706001822973982) (lf 8707800028486463782924) (lf 47832447049751)) (node (lf 516157) (lf 954873077803057180) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 9298122882434240004148) (lf 1810635) (lf 1810635)) (node (lf 135805995245751) (lf 1130511268676403222) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12148121765) (lf 864790095440904244) (lf 6125057704176870785044) (lf 12148121765)) (node (lf 565315) (lf 8855256897381701435422) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1135012667535769664) (lf 1876069) (lf 1876069)) (node (lf 8389599345) (lf 1130512371275055172) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 8560036922513145774088) (lf 1006706695)) (node (lf 61026184060943) (lf 131952334995532) (lf 7305739405685070168100) (lf 61026184060943)) (node (lf 44535388872717) (lf 1008900880974053420) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429613) (lf 9150666047623862812768) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95667109314694) (lf 3506557) (lf 7231799293808627335180) (lf 95667109314694)) (node (lf 9002857885867424645268) (lf 94563234840604) (lf 9076861034940148318264) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 9298113871936450363438) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679251) (lf 1107970729880502284) (lf 7852679251) (lf 7852679251))) (node (node (lf 3825393673) (lf 963857187447791646) (lf 6051207674188580175886) (lf 3825393673)) (node (lf 1466539) (lf 131948912164892) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 7822320307239519846454) (lf 8389402717) (lf 8389402717)) (node (lf 8121147497) (lf 1130517866685792292) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282355879) (lf 1135006070465912884) (lf 8707691946493453205524) (lf 12282355879)) (node (lf 117111478853765) (lf 9150485867354883948574) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 954873077803089992) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 1130534361642156102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 8707745983091911983112) (lf 13355835527)) (node (lf 3288719405) (lf 136352529055822) (lf 891803990382477350) (lf 3288719405)) (node (lf 100949364644900102929465414) (lf 8855446056262632734764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399415980) (lf 137997836484616) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1225023082331226124) (lf 107214061027356) (lf 747674507178983436) (lf 1225023082331226124)) (node (lf 135802102669479) (lf 1080959575597105180) (lf 8781587036667273412678) (lf 135802102669479)) (node (lf 135804116164759) (lf 864790089602433076) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028083) (lf 936833944174329870) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10478020865789331144716) (lf 94568939356204) (lf 8781388847497343172622) (lf 10478020865789331144716)) (node (lf 8389107741) (lf 1135043453861691420) (lf 8389107741) (lf 8389107741)) (node (lf 778327) (lf 1116992771199713334) (lf 778327) (lf 778327)) (node (lf 136905641238713) (lf 1130537658029604902) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15637880997) (lf 900825489529700416) (lf 8781695095570539806740) (lf 15637880997)) (node (lf 963880284776317062) (lf 9150539910550412492830) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 9298167929425630068808) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 1099008061853302892) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 5534662808028219293704) (lf 1204363)) (node (lf 24741897609229) (lf 1135014321366990912) (lf 7305739397988488773654) (lf 24741897609229)) (node (lf 57729259970569) (lf 7822230229749414133804) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 1117024657037197388) (lf 16175145191) (lf 16175145191))) (node (node (lf 1155085) (lf 3178857) (lf 6051171644292049518604) (lf 1155085)) (node (lf 31339638579237) (lf 1117015863829921888) (lf 1071965570347876400) (lf 31339638579237)) (node (lf 132506252353737) (lf 9297978763947629002798) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 698139315498287116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116560313360530) (lf 123151745310748) (lf 9076626823570268815372) (lf 116560313360530)) (node (lf 11511308769138242404404) (lf 1116992771199516700) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 794697) (lf 963869282075787316) (lf 794697) (lf 794697)) (node (lf 2023543) (lf 936833944576983060) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 900827139535339566) (lf 8560226076996030562318) (lf 303139)) (node (lf 12953575583) (lf 810734799445983262) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 9150485886046581620800) (lf 1876163) (lf 1876163)) (node (lf 974959) (lf 135250333057072) (lf 974959) (lf 974959)))) (node (node (node (lf 9463472261) (lf 3473719) (lf 9076464691784659927048) (lf 9463472261)) (node (lf 130304812884109) (lf 1117002671837872200) (lf 747687701318516772) (lf 130304812884109)) (node (lf 936859236700815496) (lf 8855301941074556616748) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 8855401042256591503444) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3162487) (lf 7231790286609372577804) (lf 1171471)) (node (lf 134702591025331) (lf 954849988058529820) (lf 8707746009480191049784) (lf 134702591025331)) (node (lf 1744981) (lf 1008901980485681198) (lf 1744981) (lf 1744981)) (node (lf 7583965233) (lf 936833944040112140) (lf 7583965233) (lf 7583965233))) (node (node (lf 100615985488007) (lf 810734798842003486) (lf 8707908114877520871436) (lf 100615985488007)) (node (lf 516139) (lf 1117002666804314140) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 9150666023434607001652) (lf 1827019) (lf 1827019)) (node (lf 1117028513516011702) (lf 1062934734277804054) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 15369412773) (lf 98966985867316) (lf 9002749779680795328532) (lf 15369412773)) (node (lf 1614019) (lf 864777994974527518) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 9150539929242110165056) (lf 7047258149) (lf 7047258149)) (node (lf 14167657960940944228416) (lf 1062957274601717828) (lf 14167657960940944228416) (lf 14167657960940944228416)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 936823494652854280) (lf 1543626759)) (node (lf 91276186993368266130636814) (lf 136347495530563) (lf 8560172045895129923620) (lf 91276186993368266130636814)) (node (lf 100344237589254090412032012) (lf 963864884029276204) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623630630956) (lf 698134917183275016) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1006739465) (lf 3408255) (lf 8781325796003048243212) (lf 1006739465)) (node (lf 65424767508503) (lf 1080958476085461020) (lf 8781541999571487998020) (lf 65424767508503)) (node (lf 1098995421161226388) (lf 8855446057362144362542) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662515) (lf 1130485979371716622) (lf 16443662515) (lf 16443662515))) (node (node (lf 172041) (lf 1116979577060089886) (lf 7305586271203111387150) (lf 172041)) (node (lf 2056363) (lf 1008922871206674460) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 9150485880549023481910) (lf 6241820701) (lf 6241820701)) (node (lf 991349) (lf 91269867372582) (lf 991349) (lf 991349))) (node (node (lf 15503646887) (lf 100066497495094) (lf 7674728321559367811092) (lf 15503646887)) (node (lf 1026930679425286276) (lf 963857187447865374) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 1135017065582264392) (lf 15369543845) (lf 15369543845)) (node (lf 3457297) (lf 1062963871671484496) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3457359) (lf 7674737322161552801800) (lf 1122313)) (node (lf 4362477613) (lf 963886874261880899) (lf 7674728331454972461094) (lf 4362477613)) (node (lf 100949364644900102929432590) (lf 9298239971626505338924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 1130511267736879112) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570207763) (lf 100060054863900) (lf 8707610877302113878028) (lf 5570207763)) (node (lf 135801968320663) (lf 900818886352863260) (lf 9076861042636729712710) (lf 135801968320663)) (node (lf 135804116066455) (lf 8855301945472603127860) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 1071941932995690510) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663780156267462668) (lf 954857689941966892) (lf 828740400520232974) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 774706002426953758) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 9298113876334496874550) (lf 778271) (lf 778271)) (node (lf 1121531563521933496) (lf 138001057775664) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 127555698213028) (lf 105558217089088) (lf 9076861015148939018260) (lf 127555698213028)) (node (lf 1646665) (lf 9298122870339612098590) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 116553870327884) (lf 16577847527) (lf 16577847527)) (node (lf 3178789) (lf 1130538762373087342) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548871) (lf 3326245) (lf 6124949611188743929864) (lf 548871)) (node (lf 1400875) (lf 954870336271843392) (lf 7305649325995941199894) (lf 1400875)) (node (lf 5436416071) (lf 783720898263105580) (lf 5436416071) (lf 5436416071)) (node (lf 15503777959) (lf 963886874261880908) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490004101) (lf 3277145) (lf 9076689871766028861448) (lf 13490004101)) (node (lf 3691421747) (lf 1117009266760155220) (lf 936849882931986480) (lf 3691421747)) (node (lf 62127843434573) (lf 8264952088618760306734) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 1130531058946473992) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161207443) (lf 109955995164700) (lf 1044912086343614476) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1008905279020367900) (lf 9076861048134287851600) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 7896107282434980642868) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641205941) (lf 1130485979774369812) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551960982613777399822) (lf 1008900880973979692) (lf 1062927584633159694) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 9150359766565317345310) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 9150593966940080570422) (lf 794719) (lf 794719)) (node (lf 2056427) (lf 114359611818032) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 7674485120582419595272) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 109964249645128) (lf 8560172038198548529174) (lf 90671650296583557193433100)) (node (lf 114912455614661) (lf 7379517379178834346028) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145189) (lf 1117009263874179150) (lf 16175145189) (lf 16175145189))) (node (node (lf 5167489029) (lf 3342697) (lf 7305550241306580729868) (lf 5167489029)) (node (lf 31339638464533) (lf 1117024662070427760) (lf 1071971067906097200) (lf 31339638464533)) (node (lf 131956429430984) (lf 8855301942174068244526) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856913457) (lf 747682759690207244) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080563219) (lf 136350381572124) (lf 9076680866765797359628) (lf 2080563219)) (node (lf 136902151184567) (lf 954868679756480540) (lf 136902151184567) (lf 136902151184567)) (node (lf 761931) (lf 7896161325630509187124) (lf 761931) (lf 761931)) (node (lf 7986667575) (lf 1130538756333289492) (lf 7986667575) (lf 7986667575))) (node (node (lf 1400995) (lf 963865983540813870) (lf 8781713106670514438158) (lf 1400995)) (node (lf 4362592305) (lf 9150395795362336374814) (lf 4362592305) (lf 4362592305)) (node (lf 1892515) (lf 1080969471202000960) (lf 1892515) (lf 1892515)) (node (lf 1024065) (lf 1130531062167699512) (lf 1024065) (lf 1024065)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 7674521149379438624776) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 13086867532) (lf 882795691481890852) (lf 8707709974640019669132)) (node (lf 1663051) (lf 7822320301741961707564) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 9150666041026793046100) (lf 1941613) (lf 1941613))) (node (node (lf 5301854223) (lf 3449251) (lf 8781316788803793485836) (lf 5301854223)) (node (lf 134702591025301) (lf 1134993975837704220) (lf 9076689898154307928120) (lf 134702591025301)) (node (lf 102762974726246480931749908) (lf 963865983540903982) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856721) (lf 1062926485121359884) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 963870386419851410) (lf 900806791725080606) (lf 5534689832924518449166) (lf 963870386419851410)) (node (lf 1548459) (lf 123151745384476) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 864791189248278582) (lf 1728667) (lf 1728667)) (node (lf 8121147509) (lf 747687708499165220) (lf 8121147509) (lf 8121147509))) (node (node (lf 1368103) (lf 963869282075697204) (lf 882786895388868628) (lf 1368103)) (node (lf 46734412161093) (lf 9298023791147809767454) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 9298122889031309770816) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 1130538759554515012) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 1107960283043069960) (lf 4765048839)) (node (lf 855780147877691534) (lf 116553870327875) (lf 8707800041680603316260) (lf 855780147877691534)) (node (lf 61028331806791) (lf 8855392013067104190508) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091621) (lf 698140414741495816) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5436219407) (lf 109962102112323) (lf 7231862344203410636812) (lf 5436219407)) (node (lf 93696104730989123407855638) (lf 864786790262095900) (lf 8781587035567761784900) (lf 93696104730989123407855638)) (node (lf 7986667591) (lf 9298276001523035996206) (lf 7986667591) (lf 7986667591)) (node (lf 2007157) (lf 137998239137806) (lf 2007157) (lf 2007157))) (node (node (lf 237595) (lf 878297596391964716) (lf 6125057700878335901710) (lf 237595)) (node (lf 4362575917) (lf 1117010363385823260) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 1008906378532192310) (lf 16980386013) (lf 16980386013)) (node (lf 991337) (lf 1130512369261789222) (lf 991337) (lf 991337))) (node (node (lf 12416508069) (lf 1008906383028650038) (lf 8560181044298291658772) (lf 12416508069)) (node (lf 98531217821735768226848834) (lf 963857187447881758) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 8855392028460266979400) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 1062977065811017832) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 7305541231908302716936) (lf 1204357)) (node (lf 11611234443) (lf 1080969471201902627) (lf 6789149499130388987926) (lf 11611234443)) (node (lf 4899528713) (lf 8264925065921484406828) (lf 4899528713) (lf 4899528713)) (node (lf 13282196226605860044900) (lf 1135023662652096588) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 80396297311661228071944203) (lf 3539291) (lf 9002947931467330224136) (lf 80396297311661228071944203)) (node (lf 12282405043) (lf 1135023662652096579) (lf 1107986671322202160) (lf 12282405043)) (node (lf 7583965263) (lf 7379517380278345973806) (lf 7583965263) (lf 7583965263)) (node (lf 131957436268774) (lf 1130534357481406472) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 5704491029) (lf 5235040284) (lf 1107962482066325516) (lf 5704491029)) (node (lf 3825655861) (lf 864791188308672540) (lf 9076897090125446414440) (lf 3825655861)) (node (lf 794711) (lf 98961281613876) (lf 794711) (lf 794711)) (node (lf 134705544077493) (lf 137998641790996) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14966579343) (lf 1116999921515298860) (lf 8781478919489890746382) (lf 14966579343)) (node (lf 4228309023) (lf 783713201815928862) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 9298276005921082507318) (lf 123709958095056) (lf 123709958095056)) (node (lf 14020088509751603462204) (lf 129752774836272) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 666607514862911496) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 963880277192015939) (lf 9076689879462610255894) (lf 90673421238059478307602444)) (node (lf 114912455614601) (lf 8855256905078282829868) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 1135024762163740750) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 42334217805837) (lf 3285391) (lf 8781289767206029213708) (lf 42334217805837)) (node (lf 64324987297813) (lf 1135043458626453624) (lf 1099005860212703280) (lf 64324987297813)) (node (lf 14430150867) (lf 7822320302841473335342) (lf 14430150867) (lf 14430150867)) (node (lf 7584194665) (lf 137998104920076) (lf 7584194665) (lf 7584194665))) (node (node (lf 5838725143) (lf 138546787147804) (lf 8781541968785162420236) (lf 5838725143)) (node (lf 16711622837) (lf 1135012667535654940) (lf 16711622837) (lf 16711622837)) (node (lf 12765570287955020955674) (lf 9298113875234985246772) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 136905775440087) (lf 137998776008726) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10773348923200854310916) (lf 1135002774548742190) (lf 6789077440436839301140) (lf 10773348923200854310916)) (node (lf 12953575609) (lf 819741998834958366) (lf 12953575609) (lf 12953575609)) (node (lf 1990851) (lf 963875879145553984) (lf 1990851) (lf 1990851)) (node (lf 925793) (lf 1130537659237564472) (lf 925793) (lf 925793)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 7674584199774221926408) (lf 13221798021)) (node (lf 26941189349391) (lf 123156241842252) (lf 1071946878650023972) (lf 26941189349391)) (node (lf 128656485138570) (lf 94563235102764) (lf 128656485138570) (lf 128656485138570)) (node (lf 68727060930605) (lf 9150666042126304673878) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911367) (lf 3416479) (lf 6124994649384040972300) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 864785690750451740) (lf 9002947957855609290808) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 1135002771931119662) (lf 134705007206597) (lf 134705007206597)) (node (lf 132506990739664) (lf 1130534357749841932) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1543675913) (lf 86866653634590) (lf 7674512145478718750734) (lf 1543675913)) (node (lf 1564843) (lf 116553870327836) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 9298023804341949300790) (lf 1810525) (lf 1810525)) (node (lf 8121147497) (lf 882795697320525860) (lf 8121147497) (lf 8121147497))) (node (node (lf 10847144907794593103878) (lf 1080962877555081268) (lf 7231952420594004721684) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 7896107270340352737310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 9298239982621621616704) (lf 15638241477) (lf 15638241477)) (node (lf 3449251) (lf 1062958374113345606) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 7305793433487435923464) (lf 13355786375)) (node (lf 1071961176664227982) (lf 131948912164931) (lf 8781695104366632828964) (lf 1071961176664227982)) (node (lf 61029271330887) (lf 8855401020266358947884) (lf 61029271330887) (lf 61029271330887)) (node (lf 1135039063399416036) (lf 1130494775062216712) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5436219401) (lf 94562496643100) (lf 8707601870102859120652) (lf 5436219401)) (node (lf 105015777091751) (lf 954858784151683100) (lf 9076861041537218084932) (lf 105015777091751)) (node (lf 103367511432038389123694614) (lf 8264961099116549947444) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329169461) (lf 1130511268139532302) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302683) (lf 864785690951942188) (lf 7305649321597894688782) (lf 1302683)) (node (lf 8389107765) (lf 1135030259721961500) (lf 8389107765) (lf 8389107765)) (node (lf 6510338127) (lf 963870381587415094) (lf 6510338127) (lf 6510338127)) (node (lf 136905775554793) (lf 1130533259983028262) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15637880999) (lf 1116999922186387510) (lf 8781587009179482718228) (lf 15637880999)) (node (lf 127008023060679) (lf 7896161313535881281566) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 9150548940839411433544) (lf 7986798663) (lf 7986798663)) (node (lf 3522845) (lf 1130538761970434152) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 8781280757807751200776) (lf 1204359)) (node (lf 8633859947400709554314) (lf 1116999922857476160) (lf 891795194289455126) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 7084360466799689891884) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860028488) (lf 1080987063388209228) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13624270987) (lf 3195235) (lf 9076861008551869251592) (lf 13624270987)) (node (lf 16308953267) (lf 1135024762163740739) (lf 936857579513495600) (lf 16308953267)) (node (lf 6510223433) (lf 8264961095818015064110) (lf 6510223433) (lf 6510223433)) (node (lf 131957436235950) (lf 1130538755527983112) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117110136283283) (lf 117653516083228) (lf 8560117989505461846028) (lf 117110136283283)) (node (lf 4362543157) (lf 963870381587218460) (lf 4362543157) (lf 4362543157)) (node (lf 794709) (lf 1080962874132234292) (lf 794709) (lf 794709)) (node (lf 9150688575524852891828) (lf 1130511268542185492) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1835166) (lf 819750800632234030) (lf 7674737325460087685134) (lf 1835166)) (node (lf 516127) (lf 9150368773764572102686) (lf 516127) (lf 516127)) (node (lf 1892581) (lf 7896107289032050409536) (lf 1892581) (lf 1892581)) (node (lf 1139548161054572732) (lf 134148203610139) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 7674512142180183867400) (lf 2483200005)) (node (lf 103915460010125) (lf 1080973874818842696) (lf 9076843001849941131286) (lf 103915460010125)) (node (lf 128106595131529) (lf 864785691690139692) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 1117024657037197390) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11543879818) (lf 3195253) (lf 6124985642184786214924) (lf 11543879818)) (node (lf 93091568025196665124454420) (lf 900806791724777500) (lf 7305793459875714990136) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 9298059828740921819182) (lf 14430134419) (lf 14430134419)) (node (lf 7584161873) (lf 1130511268005314572) (lf 7584161873) (lf 7584161873))) (node (node (lf 100615985488019) (lf 878296495940796446) (lf 8781587004781436207116) (lf 100615985488019)) (node (lf 499763) (lf 963880277192015900) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 8855446060660679245876) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 1130512368188047382) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11611185285) (lf 864790088998453300) (lf 738671705970737172) (lf 11611185285)) (node (lf 581699) (lf 9150404802561591132190) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 7896161332227578953792) (lf 7315726437) (lf 7315726437)) (node (lf 8389599297) (lf 936856485035114564) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 828737101985349640) (lf 1543577607)) (node (lf 25841409253391) (lf 131948912148547) (lf 7674674287159932289060) (lf 25841409253391)) (node (lf 59928820162573) (lf 1080958476085723180) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930162339885) (lf 9298240000213807661152) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 95668115988618) (lf 3539325) (lf 7674521151578461880332) (lf 95668115988618)) (node (lf 1499191) (lf 954857684640038940) (lf 7674737355146901635140) (lf 1499191)) (node (lf 1098999269653364932) (lf 8855401021365870575662) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13651122103080490516530) (lf 1130538755796418572) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 188425) (lf 1008895937332641822) (lf 675618012652552206) (lf 188425)) (node (lf 1466523) (lf 136347495546908) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 7896107283534492270646) (lf 6510321693) (lf 6510321693)) (node (lf 66528440295481) (lf 1062939682415673380) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11745419399) (lf 1135014320561684532) (lf 8781478922788425629716) (lf 11745419399)) (node (lf 125907571875973) (lf 9298059819944828796958) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 963880277192048712) (lf 15906676901) (lf 15906676901)) (node (lf 3358987) (lf 1130537660177088582) (lf 3358987) (lf 3358987)))) (node (node (node (lf 11208417415) (lf 3539277) (lf 8781532959386884407304) (lf 11208417415)) (node (lf 62125695688749) (lf 138549404860494) (lf 936839987327270950) (lf 62125695688749)) (node (lf 100948774286038799349235726) (lf 9150593961442522431532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930598572) (lf 828747552714588168) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1225023082331226120) (lf 98966985670684) (lf 7231871351402665394188) (lf 1225023082331226120)) (node (lf 135802102669463) (lf 1116988373152940060) (lf 9002947965552190685254) (lf 135802102669463)) (node (lf 135804653068487) (lf 864790089736650804) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320661) (lf 1044920335231418382) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478164980977407000588) (lf 107213927055404) (lf 9002749776382260445198) (lf 10478164980977407000588)) (node (lf 12953559221) (lf 6420241643651337650206) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 1135007169977630774) (lf 6376054815) (lf 6376054815)) (node (lf 136905708437736) (lf 1130538757541249062) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 15637717129) (lf 900825483422752832) (lf 9003056024455457079316) (lf 15637717129)) (node (lf 1035937878814244998) (lf 9298113863140357341214) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 9150666034429723279432) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 1130537662727225452) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335435) (lf 3408175) (lf 639585917098639368) (lf 1335435)) (node (lf 26941055082509) (lf 109956263641155) (lf 7674674279463350894614) (lf 26941055082509)) (node (lf 7047094345) (lf 7896017206044386557996) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 1135039055815114828) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3020005387) (lf 3211625) (lf 6124958620587021942796) (lf 3020005387)) (node (lf 64325255864371) (lf 1117015865977405536) (lf 1098987168514752560) (lf 64325255864371)) (node (lf 15034097864) (lf 7379562416274619760686) (lf 15034097864) (lf 15034097864)) (node (lf 7584211053) (lf 1130484879725854732) (lf 7584211053) (lf 7584211053))) (node (node (lf 954862087049461892) (lf 123158389325852) (lf 7305793435686459179020) (lf 954862087049461892)) (node (lf 106115288719541) (lf 1135007169977434140) (lf 106115288719541) (lf 106115288719541)) (node (lf 991329) (lf 1008905279020580916) (lf 991329) (lf 991329)) (node (lf 8121147479) (lf 1044920335634071572) (lf 8121147479) (lf 8121147479))) (node (node (lf 319523) (lf 95668450983982) (lf 8707800029585975410702) (lf 319523)) (node (lf 12819292335) (lf 810734799580200990) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 9298059838636526469184) (lf 1876131) (lf 1876131)) (node (lf 1720439936224313406) (lf 138005219033136) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 675614714117668872) (lf 10000343173)) (node (lf 846771849111306380) (lf 1135017068199903304) (lf 6789149506826970382372) (lf 846771849111306380)) (node (lf 8560226109437932765320) (lf 9150449846254446313516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 9150548947436481200212) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154239499) (lf 3211639) (lf 7305577262904345001996) (lf 3154239499)) (node (lf 103916265447573) (lf 963857187447488540) (lf 9076680890955053170744) (lf 103916265447573)) (node (lf 5704933445) (lf 1080959575597350958) (lf 5704933445) (lf 5704933445)) (node (lf 111225344864161882050265136) (lf 1130517865075179532) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 118208171532423) (lf 819744752982736926) (lf 9003056020057410568204) (lf 118208171532423)) (node (lf 417835) (lf 1135017065582231580) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 9298239976024551850036) (lf 2056415) (lf 2056415)) (node (lf 9150697582724241866934) (lf 1130533258909286422) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15369281669) (lf 98961281540148) (lf 6789149498030877360148) (lf 15369281669)) (node (lf 1630403) (lf 864777995108745246) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 9298113881832055013440) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 1130533261996294212) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 1044909887320358920) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 136352529055820) (lf 7674737337554715590692) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 1008900880974069804) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016382146554406048989228) (lf 1130480481410842632) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3288457229) (lf 3473791) (lf 9076473701182937939980) (lf 3288457229)) (node (lf 30239992635415) (lf 1116987273641295900) (lf 9002902928456405270596) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 9150593962542034059310) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 738675560569667598) (lf 16577880275) (lf 16577880275))) (node (node (lf 466965) (lf 1134996726899245086) (lf 7674521152677973508110) (lf 466965)) (node (lf 2056347) (lf 1080980466318344220) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 9298059833138968330294) (lf 8389369933) (lf 8389369933)) (node (lf 8121131065) (lf 137999849750566) (lf 8121131065) (lf 8121131065))) (node (node (lf 15503515783) (lf 100060658950198) (lf 8560172037099036901396) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 1080950779504328734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 954873077803106376) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490065) (lf 1130533262801600592) (lf 3490065) (lf 3490065)))) (node (node (node (lf 73735) (lf 3539279) (lf 8560181037701221892104) (lf 73735)) (node (lf 7583703085) (lf 1008922875703066708) (lf 7674737338654227218470) (lf 7583703085)) (node (lf 100949364644899552838074382) (lf 9298276000423524368428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210991) (lf 891797947497889800) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 105564055535644) (lf 828739301008605196) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 98961147199516) (lf 8707908152260916215888) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 9150449850652492824628) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028069) (lf 1130534357884059662) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1302559) (lf 954857684640227372) (lf 882783596853985294) (lf 1302559)) (node (lf 16980091061) (lf 774706002561171486) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 8855401025763917086774) (lf 15101321431) (lf 15101321431)) (node (lf 136905708339384) (lf 107762541953072) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 127554490237064) (lf 105564055650368) (lf 9076897043945958047764) (lf 127554490237064)) (node (lf 44535120453701) (lf 9150666011339979096094) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 117653516173388) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 1130538762775740532) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 630578717843881992) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 963875884313002048) (lf 7674584207470803320854) (lf 3154485291)) (node (lf 57729796874311) (lf 783720898397323308) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1008922871206674508) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 109960357789828) (lf 3359067) (lf 8560226073697495678984) (lf 109960357789828)) (node (lf 3557187603) (lf 1117009263874179139) (lf 1044936275599491120) (lf 3557187603)) (node (lf 5436465229) (lf 9150395804158429397038) (lf 5436465229) (lf 5436465229)) (node (lf 7449731119) (lf 1062934733338279944) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 109964249595932) (lf 1062926485121531916) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1080962874132037660) (lf 9076870055333542608976) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 8265042163909842763828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641074869) (lf 747682760227078164) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671546511) (lf 1080958479508570156) (lf 1071934784022118414) (lf 10671546511)) (node (lf 4362592287) (lf 9297933719155262193694) (lf 4362592287) (lf 4362592287)) (node (lf 794705) (lf 9298167919530025418806) (lf 794705) (lf 794705)) (node (lf 2072701) (lf 138002668585008) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3211569) (lf 8559928836122088685576) (lf 1089541)) (node (lf 90673421184014633310388236) (lf 954873083104755784) (lf 9076680872263355498518) (lf 90673421184014633310388236)) (node (lf 128106595147973) (lf 819749695282135084) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 1135023662652096590) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3020136461) (lf 3195245) (lf 7674485122781442850828) (lf 3020136461)) (node (lf 64325255864357) (lf 1135039058432458864) (lf 1098992666072973360) (lf 64325255864357)) (node (lf 1728595) (lf 9298023799943902789678) (lf 1728595) (lf 1728595)) (node (lf 7584211025) (lf 1130494775330652172) (lf 7584211025) (lf 7584211025))) (node (node (lf 3691175955) (lf 136347495456796) (lf 7674737324360576057356) (lf 3691175955)) (node (lf 16711622839) (lf 963875879145439260) (lf 16711622839) (lf 16711622839)) (node (lf 761883) (lf 8265096207105371308084) (lf 761883) (lf 761883)) (node (lf 113038991888536552793096246) (lf 738675561106538518) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1466531) (lf 1008901984982138926) (lf 9076861011850404134926) (lf 1466531)) (node (lf 4362575921) (lf 9297969747952281223198) (lf 4362575921) (lf 4362575921)) (node (lf 1990891) (lf 1116998268757835840) (lf 1990891) (lf 1990891)) (node (lf 991345) (lf 1062950677531951160) (lf 991345) (lf 991345)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 8559964864919107715080) (lf 13221601413)) (node (lf 1062952877763625100) (lf 116559171977292) (lf 891802890870849572) (lf 1062952877763625100)) (node (lf 5302231115) (lf 8855337969871575646252) (lf 5302231115) (lf 5302231115)) (node (lf 68726792478797) (lf 9298239993616737894484) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5301985295) (lf 3187075) (lf 9002677717688710758412) (lf 5301985295)) (node (lf 134702322458773) (lf 783720896249823260) (lf 8560226100085774745656) (lf 134702322458773)) (node (lf 134704470319301) (lf 1008901980485697582) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507124990184) (lf 1062934733606715404) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963870385950048390) (lf 900827138461597726) (lf 6051198666989325418510) (lf 963870385950048390)) (node (lf 1548443) (lf 131948912148508) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 7896071254737473241142) (lf 2056395) (lf 2056395)) (node (lf 66528440393833) (lf 90163174998043) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 30239724199943) (lf 1008905279020367907) (lf 891794094777827348) (lf 30239724199943)) (node (lf 55531042086981) (lf 900806791993557022) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 9150593972437638709312) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 1130517868967493702) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 7305739390291907379208) (lf 9597689991)) (node (lf 1071961176664260774) (lf 117658683621454) (lf 8781587017975575740452) (lf 1071961176664260774)) (node (lf 44535523106831) (lf 9150539918246993887276) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823917) (lf 1130485978969063432) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288440841) (lf 89620801110044) (lf 7305649320498383061004) (lf 3288440841)) (node (lf 93696104703966975552176150) (lf 900815587817930780) (lf 9002947964452679057476) (lf 93696104703966975552176150)) (node (lf 5839052823) (lf 7084369478396991160372) (lf 5839052823) (lf 5839052823)) (node (lf 68727597867093) (lf 828747553117241358) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 253979) (lf 810742501865848876) (lf 738668407435853838) (lf 253979)) (node (lf 4362575901) (lf 1135024762163740700) (lf 4362575901) (lf 4362575901)) (node (lf 16980353237) (lf 1080963973643862070) (lf 16980353237) (lf 16980353237)) (node (lf 8121032761) (lf 1130517866820010022) (lf 8121032761) (lf 8121032761))) (node (node (lf 11208532105) (lf 1080963977066709046) (lf 9002902902068126203924) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 1080950779504345118) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 9150539933640156676168) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 1130533264412213352) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 7674476113383164837896) (lf 1335429)) (node (lf 15772000427) (lf 1080969474624847936) (lf 7674593214670058078230) (lf 15772000427)) (node (lf 57729259986953) (lf 8855220876281263800364) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 1080981565829988428) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9597722763) (lf 3318163) (lf 9076734907762302648328) (lf 9597722763)) (node (lf 12148170899) (lf 1117010366271782998) (lf 891820483057057840) (lf 12148170899)) (node (lf 5436448841) (lf 819750794793762862) (lf 5436448841) (lf 5436448841)) (node (lf 1080995317913796782) (lf 1098963530357309448) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3556941829) (lf 116559171977244) (lf 7231952416195958210572) (lf 3556941829)) (node (lf 66524279136309) (lf 900819985864507420) (lf 9076870070726705397868) (lf 66524279136309)) (node (lf 712777) (lf 954862082686812212) (lf 712777) (lf 712777)) (node (lf 9298276040563618513108) (lf 828743699054944276) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8191210140077751713934) (lf 1135001675037114412) (lf 7305793436785970806798) (lf 8191210140077751713934)) (node (lf 516151) (lf 7822203200455068467230) (lf 516151) (lf 516151)) (node (lf 843877) (lf 900825483691229248) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 138004547862576) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 6789068426640514777096) (lf 4630585349)) (node (lf 95119232770189) (lf 963880284506996808) (lf 8560226081394077073430) (lf 95119232770189)) (node (lf 128106595147913) (lf 9297978762848117375020) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712081641) (lf 1080987063388209230) (lf 16712081641) (lf 16712081641))) (node (node (lf 94567463469188) (lf 3457393) (lf 9002650696090946486284) (lf 94567463469188)) (node (lf 93089501971846011145191444) (lf 774706000279355420) (lf 1071986461069115440) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 7896107279136445759534) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695729) (lf 828747552983023628) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5838921751) (lf 138551552344092) (lf 9002902897670079692812) (lf 5838921751)) (node (lf 16711688377) (lf 109956263641116) (lf 16711688377) (lf 16711688377)) (node (lf 1827037) (lf 8855401024664405458996) (lf 1827037) (lf 1827037)) (node (lf 136905775440055) (lf 828747553654112278) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10773348927598900822020) (lf 1135014320159031342) (lf 7674521155976508391444) (lf 10773348927598900822020)) (node (lf 12953559225) (lf 7822239229252087496734) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 1080969471202017344) (lf 1990819) (lf 1990819)) (node (lf 925761) (lf 1130538758749208632) (lf 925761) (lf 925761)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 747672308155727880) (lf 7231862348606289805445)) (node (lf 26941189316623) (lf 123151745384515) (lf 1098968476816900132) (lf 26941189316623)) (node (lf 42336231399437) (lf 954857684640301100) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 9298239994716249522262) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206178758790) (lf 3441021) (lf 675616913140924428) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 900814488306286620) (lf 9076734934150581715000) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 8265096203806836424750) (lf 121510330671253) (lf 121510330671253)) (node (lf 1990771) (lf 1098963530625744908) (lf 1990771) (lf 1990771))) (node (node (lf 3825393685) (lf 954852741804097566) (lf 8559955861018387841038) (lf 3825393685)) (node (lf 1564827) (lf 117653516173340) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 900819986133090358) (lf 6510321749) (lf 6510321749)) (node (lf 991351) (lf 891802896575283236) (lf 991351) (lf 991351))) (node (node (lf 10847144912192639614982) (lf 1116991674574110772) (lf 7305739396888977145876) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 8265042151815214858270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 9298276011418640646208) (lf 15638241445) (lf 15638241445)) (node (lf 3482023) (lf 1130533262130511942) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3375437) (lf 7674728314962298044424) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 136350381572174) (lf 9076861023945032040484) (lf 8781505959233624260750)) (node (lf 52232104501263) (lf 9150548925446248644652) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298240007368016167084) (lf 74770012135432) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1225005487863463944) (lf 107213926793244) (lf 9002749775282748817420) (lf 1225005487863463944)) (node (lf 105015777091735) (lf 963865983540641820) (lf 8560226107782356140102) (lf 105015777091735)) (node (lf 135804116164807) (lf 9150404814656219037748) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582389332) (lf 891797947900542990) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1269907) (lf 900814494413422636) (lf 7674584203072756809742) (lf 1269907)) (node (lf 4094009373) (lf 1117024657037197340) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 1008906378532208694) (lf 794719) (lf 794719)) (node (lf 136905775554745) (lf 1071947981182058534) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15637733513) (lf 1135007172595253302) (lf 9002947938064399990804) (lf 15637733513)) (node (lf 127008023044231) (lf 8265096195010743402526) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 9298122893429356281928) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 1071986464089030764) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 9076428662987640897544) (lf 1335431)) (node (lf 1417261) (lf 1135012670153392192) (lf 1062931982679670806) (lf 1417261)) (node (lf 7047028805) (lf 7379508371979579588652) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803303) (lf 1117015860944044108) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624500363) (lf 3309923) (lf 5460875833932270125068) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 1080987066810892384) (lf 1044943972181000240) (lf 8929043885775664726162)) (node (lf 7583965257) (lf 8855256906177794457646) (lf 7583965257) (lf 7583965257)) (node (lf 131407344877742) (lf 698136016963354636) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 98966046916740) (lf 123151745048604) (lf 8707691942095406694412) (lf 98966046916740)) (node (lf 8120639541) (lf 1008906378532012060) (lf 8120639541) (lf 8120639541)) (node (lf 696393) (lf 1135006070465986612) (lf 696393) (lf 696393)) (node (lf 9298262528114529304756) (lf 891797948303196180) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15033958558) (lf 864786796906020910) (lf 8560181040999756775438) (lf 15033958558)) (node (lf 12953575607) (lf 9297942726354516951070) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 8265042170506912530496) (lf 1925349) (lf 1925349)) (node (lf 1139548160517701820) (lf 134150821412912) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 8559955857719852957704) (lf 4630683653)) (node (lf 130304812884133) (lf 1117002669690388552) (lf 9076861016248450646038) (lf 130304812884133)) (node (lf 128107132035209) (lf 7822284272944942678060) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1135039055815114830) (lf 7449976939) (lf 7449976939))) (node (node (lf 94567463469188) (lf 3277173) (lf 666609713886167052) (lf 94567463469188)) (node (lf 93091568025198314593222676) (lf 86866519113756) (lf 7674728341350577111096) (lf 93091568025198314593222676)) (node (lf 16309182611) (lf 95662746730542) (lf 16309182611) (lf 16309182611)) (node (lf 7584161841) (lf 891797947766325260) (lf 7584161841) (lf 7584161841))) (node (node (lf 118208171532435) (lf 783715955963707422) (lf 9002947933666353479692) (lf 118208171532435)) (node (lf 499755) (lf 1008916274136809500) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 9150593965840568942644) (lf 1810587) (lf 1810587)) (node (lf 1117028513516142806) (lf 1130517865746268182) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 15369347237) (lf 900818892459933748) (lf 6789140490831622602772) (lf 15369347237)) (node (lf 614467) (lf 9297978755151535980574) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 8265096213702441074752) (lf 7852597349) (lf 7852597349)) (node (lf 8389533793) (lf 1044942876092203076) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 882780298319101960) (lf 2617319431)) (node (lf 61026049810471) (lf 131954482479180) (lf 7305793448880598712356) (lf 61026049810471)) (node (lf 59928551661581) (lf 1116987273641558060) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 9298276029010826690656) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95668115988614) (lf 3359103) (lf 8559964867118130970636) (lf 95668115988614)) (node (lf 31339772698647) (lf 963864884028997660) (lf 8560181070686570725444) (lf 31339772698647)) (node (lf 990909030104334484) (lf 9150548926545760272430) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896691) (lf 698139315632504846) (lf 16577896691) (lf 16577896691))) (node (node (lf 466967) (lf 1080950779504255006) (lf 6789077437138304417806) (lf 466967)) (node (lf 2056371) (lf 138546787237916) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 8265042165009354391606) (lf 6241820749) (lf 6241820749)) (node (lf 8121147449) (lf 1130533259848810532) (lf 8121147449) (lf 8121147449))) (node (node (lf 15503581351) (lf 864791194952532022) (lf 9002839851673342902292) (lf 15503581351)) (node (lf 1026937276696404162) (lf 86866653708318) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 1080973869248512072) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 1130538759688732742) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 9002893888271801679880) (lf 13355901063)) (node (lf 4362477615) (lf 138546787237955) (lf 1107976775717486630) (lf 4362477615)) (node (lf 100949364581849158054887438) (lf 9298167914032467279916) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1135039063399366828) (lf 1130504670667014152) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1225023082331209736) (lf 98960543219740) (lf 7305658327697637818380) (lf 1225023082331209736)) (node (lf 135801968418967) (lf 1135002771930857500) (lf 9076734941847163109446) (lf 135801968418967)) (node (lf 122609976533143) (lf 7822284277342989189172) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641320629) (lf 1130531059349127182) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478164998020038606868) (lf 94568939372588) (lf 9076536752677232869390) (lf 10478164998020038606868)) (node (lf 12953559213) (lf 7084324430306089467934) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 8855392018564662329398) (lf 778319) (lf 778319)) (node (lf 1121531563521933496) (lf 101158828245019) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15637880969) (lf 900827140743299136) (lf 9076843000750429503508) (lf 15637880969)) (node (lf 8486466154191170060422) (lf 8855401012569777553438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 9298239987019668127816) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 1108015261108060268) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3457327) (lf 6789041405042750504968) (lf 1597579)) (node (lf 59926672416805) (lf 109964249628744) (lf 9076626829067826954262) (lf 59926672416805)) (node (lf 5436416009) (lf 8264952087519248678956) (lf 5436416009) (lf 5436416009)) (node (lf 16712016103) (lf 1135043453861691468) (lf 16712016103) (lf 16712016103))) (node (node (lf 5167489035) (lf 3228009) (lf 639588116121894924) (lf 5167489035)) (node (lf 29140480991253) (lf 1135030262339436640) (lf 1107994367903711280) (lf 29140480991253)) (node (lf 16107839688) (lf 864786791201767470) (lf 16107839688) (lf 16107839688)) (node (lf 62129856946225) (lf 698140415009931276) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087049461892) (lf 131952334995484) (lf 7674728317161321299980) (lf 954862087049461892)) (node (lf 12416639157) (lf 900825483422728220) (lf 12416639157) (lf 12416639157)) (node (lf 991305) (lf 1080962874132250676) (lf 991305) (lf 991305)) (node (lf 8121147447) (lf 1130531059751780372) (lf 8121147447) (lf 8121147447))) (node (node (lf 352291) (lf 107214061273134) (lf 8781587005880947834894) (lf 352291)) (node (lf 12819292319) (lf 7822230222052832739358) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 105558351380544) (lf 1925351) (lf 1925351)) (node (lf 1024121) (lf 1130511270958104632) (lf 1024121) (lf 1024121)))) (node (node (node (lf 11074084997) (lf 3178809) (lf 6789077433839769534472) (lf 11074084997)) (node (lf 1062952877763674276) (lf 1135017065582231619) (lf 7305658340891777351716) (lf 1062952877763674276)) (node (lf 1044945627757707400) (lf 9298023798844391161900) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 8855446078252865290324) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723147) (lf 3252619) (lf 7674512144379207122956) (lf 5301723147)) (node (lf 134702859493557) (lf 1008893184392282140) (lf 7674737348549831868472) (lf 134702859493557)) (node (lf 7852433477) (lf 1116988373153185838) (lf 7852433477) (lf 7852433477)) (node (lf 132507192107241) (lf 1044912086343442444) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782210711) (lf 864780749256523806) (lf 9076842996352382992396) (lf 118209782210711)) (node (lf 11584834534455200006170) (lf 5235114012) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826971) (lf 9298276004821570879540) (lf 1826971) (lf 1826971)) (node (lf 1117028512710705334) (lf 1130534358420930582) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 99517413499013) (lf 954862087988478004) (lf 7674593213570546450452) (lf 99517413499013)) (node (lf 1663171) (lf 7822284265248361283614) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 8265105220901695832128) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 1071964473856475204) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 1062924286098276360) (lf 4764852231)) (node (lf 131403384971407) (lf 138549404860492) (lf 8560181053094384680996) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 1080958476085739564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 698136016694919176) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5435940877) (lf 3506559) (lf 6125057699778824273932) (lf 5435940877)) (node (lf 65424633159703) (lf 1135001672419213340) (lf 9076689904751377694788) (lf 65424633159703)) (node (lf 1098999269653250196) (lf 9298167915131978907694) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880243) (lf 747682759824424974) (lf 16577880243) (lf 16577880243))) (node (node (lf 466953) (lf 1134993975838007326) (lf 8559964868217642598414) (lf 466953)) (node (lf 9224227824150015983770) (lf 1117009263874179100) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 100060793241654) (lf 6241755165) (lf 6241755165)) (node (lf 8121131113) (lf 1130504672680280102) (lf 8121131113) (lf 8121131113))) (node (node (lf 100617059360903) (lf 954863187500105782) (lf 9002893894868871446548) (lf 100617059360903)) (node (lf 1026937276495052932) (lf 1116979577060163614) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 1080973869248528456) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 1130534362313244752) (lf 3424537) (lf 3424537)))) (node (node (node (lf 73733) (lf 3375445) (lf 8707754990291166740488) (lf 73733)) (node (lf 7583834161) (lf 1008922877850550356) (lf 9076861025044543668262) (lf 7583834161)) (node (lf 1712209) (lf 7379508373079091216430) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 1130512367248523272) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013707411) (lf 105557613084700) (lf 882782497342357516) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 98961281417244) (lf 8781695128555888640080) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 9298023803242437673012) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028053) (lf 1130537656418992142) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10551816850382935736334) (lf 963864884029186092) (lf 891790796242944014) (lf 10551816850382935736334)) (node (lf 16980091053) (lf 7822194193255813709854) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 9150548930943806783542) (lf 15101321375) (lf 15101321375)) (node (lf 136905574121656) (lf 138001863180336) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1044936279761125512) (lf 105558351306816) (lf 6125057705276382412822) (lf 1044936279761125512)) (node (lf 4899528773) (lf 9298239963929923944478) (lf 4899528773) (lf 4899528773)) (node (lf 16040911015) (lf 123151745400908) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 5239505895649074839560) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p37502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152aa53c24901a5529602180b0a947063406854a180b217b2a4fc6db06bd225635f943290c3232444a85928f8f1f1c430549d89a60b1438a54038bde500aa4dc6390ce152661d9802f079d525e35f85f30d215256270949385aa051aa48c6d70e71523ea2f866ca91b1f743f8548b84260d7aa44c02f28b9521e0ce85f1039d52160c3916ea907093c0e6548184920362a3fc86b28da0732a3ec155240d51ee02193d48bdb0ed42f684e507d151e63b28610a8ef21ac44788a30eca182aa28d451101d51d60ad91b8a8e704bc1f454719102219aa37c2c5023951b6447880ca8cb21aca32860aa8d716d430854698bf61d04a33c5a70d2d519644788a2a8c74f9444d546184a20732a2fc5a70e1d51761d985c3097e0f3aa2dd16f0a0b061c0a245038a0614e4282538180f24e02a2cc4ad0a01515e36b85d70b61515626083ce90af0eec42b54538086503aa25c2df2895514642688a50c1913ae2f684eb07d10c16300806d07ed0c0e181834b0609513e01d941ea7b7066c9ed544d8e1e0a4433b544b833a510aa24c19d05b2073c9f98612a88f00340048140a88b00240a154438bce01840e754418dae1dbc39e43f1877a0fc2169c07307e90b3e1698343059d50fe1ce8135004a08440658264829310c42e68634828b052400a81448e3303f408b47138dda1ba45af46778e32166438946738cee165c33948d191a2205e4588816a87b1ba43758dbca877179430854398bb6070aa1bc2fb05ea07eaa1ac4c90a9550ce31c868ea8631b5c38841e3873e0e840f1542f873a0bf2a16c0fd028550ae2ca85970d1d50a643888cd10f137fe2468499092637faa13c0ab168906b60cd8031044606b2a12c0fd0239508e36694218c7219d2a0fc08f01651cfe07e808f00491cee39d85a10e7d507695192a50d364a82a0dc1a32833180c0f1541787324ddaa0ac3bb0ac60f7aa09c8e110970cfc42c884a9073231441c5411847e091c10680b0a81f023c058540d82e202c2a05c4af0dc5502646488b4a80f023c0685405834a0834012540385b2073aa00c5f107cf0ed41f353ff876a01941f453fd900222de45688b6a7f70a341af53f98096046245fc1a30bfe16c2414c8bf10514fde30793f5839a4fce349889a904b231c4125397802a4e5a9f8c20b04c94fbe2d8878327db1b742a553eb86260c646a053e987660f329f3c031007242ea1f2c3b507c94f964638864a7c7066c0d653e180d2021a9eec78327b94f7e1d985b908260f329eec6d90a954f6e15285bb006a06ba9ecc5b9082e18429ebc70b0f294f5607e81188173111c2a8845a816b02d400580b8a7a7124407953d182ce0e340958182a79f059c1c880c90309118638486f90b61117622e852508c11e5e3d0879f1ca504863c087950f2e1b5c2e885b08237046c00681208f87012c1ec47c1800e1f0c3e053cd8c7e11329e5c07727951f7e46287dea7970ef427d860107f14f262e683d6a78f1a942f08612899b16ec0d644c7898e13342a553c58c061df29e1c5e10d42184a9e0c7270b2218429dfc187277b050c9cbc01b01a100160028001272d4eee14a835ea7730ef421585f707ed4ede14682fea76b061c9da80cea58f012c08e47578eae4b1c3a992ce8eaf1dac3ab9300a76b006c0a153b3918e226a9d8d313169202ac56e53af81fa051a420c8ad10814eb61dd81a1009a00929d5c4ad0a9522e62e983de8f8f1f1c45c53a99dfa3bec2a553a78ffa22729d2c5db009a0f6a9d1c88f10c14e860c381410036033a441c8830ffb23243fe539f830e03529cec42b273717dc9ca539981fa4c9602482c7023920160c393248f971f2c402409982e202629cbc5b90c224d641e74885915a22121f9c3bd07e54e561de83f4a72717f49c8c60504cd4e061de9380a71f1eb43d18c7aa71b06d4012538b8036052a9c4c39907614e1e23a93858f9e1fd2992c0d10036050243dd32510f54e0e31c868ca70318141fa537f8346078a9bec37507614dee0818140a6f303f40a05377841609aa9bac60126e70ef41fc5371877a18141fc536f834618140f1487791b221da454c8bf11514db60c88bdca6d71b5c38753698aca4d9e1be93658f021e5a440c8c910b91f3e3e7887a902b233440a47cd8f9a22029b1c861111e200a9b0c37726794d7e42e88c911054d7641788c50fcd4d6e19786330ef94d6642e88c911394d5e0b6817101a14d5631c866e919f20bc46288cea6a7082c13353518bea18d29a7c5950e714d362d085a70d194d2e2ca85970d194d2698d88d2a68f17ec39c5345872a2ea2457c7cf115d4d0e19a82e4a6830c1c1a9826ea67f06940d3835ea67b082c121533b84fe09ec6235339868a099a99bc06f01a1224e1c28892a66b1f3c3ed80f28fcb21443eec8cd0fc91f463e887dca66706cc1bd823c905b23344165331877e0f042a5532f80ee0fd2996c64d04514cae146932984160dec1af532782ca15840bb4893850a0b9242bc5d707b91a563fd8693918e201a06bc6930b3e1a5206ac0d50026035a3e9c7d310ad208e3e988228f7f1efc4498592a64b22c446e481f9162207a40dc8d910354c8e07e8024a64312b426c48cb919a232a3f7c8d90fdd4c7e46f87f791221fda46bc8d911ad4c761bd823ea6371f443f5531982ca029c0bc931781e64c563f288cd0fb14c4e05380a918ad) (ReplayFast.packedGroup 6 0x20fc82683f5085249641fd92410bce0674123806929e64f648dc889d11362324463885d100e203c92a83cf000207341249249049e54ac8b7480f907e413421492590b720fec2f3819d048e4f2c93582d929e2072c02e8249273e45ba1fad241077a4134123806907ea16942fe9267114a495441f85e7077a41341238069101e45bca7f9259082e4f64a79889d2372232401e80fd10ba54a401248a5a09a091c03494c2901f4134123883f0bce0674034805d04b20734407884d114a4f64a6454c7882e53caa21c247107e1dac3a9875f24aa49ac934920789f61804461c2f528810f3e12380fd209a00f441f85b907660f3a0e7c5e7033a53b40e7459181fa51ba123c5912a4509061208345048d164682681eb240e413441f9241033a179c030945b00da548c0a891b924925384a21880f109a229446194c72a421642a63c83f28b6179c82683fb085249642dc94c6a9c320fc826806128b601b492485e7033a0b7c935860129c245bc12781cd101e21344529395209a20fc21494ef27b24962a70d45b209a00f4036883f0bce0674924808707f610a492c85b929c2183c44e889b1192231c42e8807039a0924a95c0d32a53413401e883f0b720ecc00d808f21d200cc1e7c3cf28ba12eca379268a8ab105ca2a55278c024e522c8d395107e18042fe926b24ce1d4c35287270b221832a90c3bd2a424132a92c06d010d548e903815724a9548627084e9060a49aaa8fc605209a54760369394847708ec1af551b806e5152a8cc1172a2f006c057551580da54462fe9394aa17178ca76944aa8b753bca2d55098c7219b217cc2f92a0f06240a053b38bca542c9d9943aa8b720fc92e840b0bca4924a889507107e4924a84920724ba102c0ce85e5076a516aa88c8c711365392a84c83f24ba102ca83815102ae219427591b924aa16dc2dc926b24d2527492c54738ba60af2432c19d0bca0ed4a1d889b118e201c4329473039d4cae1ce932aaa0f20fc92e904d248201aca8383fb080253223f5c7eb067e22444245507a4825444a8381eb2099541e8dc925d24aa055c90380fd2a0e21ac44788a32492542441f550581fa5412a89c29902395446826924103d6057492a550f830e033aa86c84d101d542e0ce83b5100e21940e7949507d154262f294e4aa0f4134035883f081617941da83e90bda1384935950585f6051aa81c03d27c15406175835ea7eb06749e3825127e953fe826804129fb019c04354fb8016034a9fbc19d04a21a949fb54f9a7e6183aa7bc6b70c1d516e4038865039e07341f482d5049e1384a2d54f58dae1d02a79c03727b24d64a2a54f18eaa4994a76d3f30c214efe03493bea98f5384307549d8ede5272a2ac3b30b7251523f2c7e5075550d61da94c6899f133ca1a53c18bc64f02a66c3b3079d52de0ce81cea95706742f394b6a09b4134924547f833a51b412c947ea8eb17eca19541980ea068c17d9418a783229446193c0a09b52ac826947509c253b492e883f0c1207f403c8155240e0bc40ad91b926f2061ca6654ef8eca20faa76c83f08460ed42f2805907d221ac447815f02aa056c4519255240e46e407e94e324d20b1407390e929d7010c08b5475907e413430494ab03fa51d40aa920700ea0bc49d75461833a5182a74c5e72905539e2dc85e10d4a183aa72c6b70c25538e2db87592875527636b85d72939538635b883ea9a718ec2a554af80f24dc2997c3290331498e2da86af0c1d20fe93194af0bee0ef441f83fb265e534c82654a989ea52a2a6fc80f0b26213444c532fa4c652bc2fb83bd107e0fec0aa932f240d53760399406a9b70ef403b84fb07ed535e32386eea9a701b41fa54afa4c6535c82681f729ae413492a94af29a553661d18192a9af4974206883e914f2324453465d844216fc22b865ca9a7534c92e54d587f6021aa69c83f07f60ffc92c840d28fa4132a68c1870285532692c947d8082021a421c8d910860cfa41fc83f24c653240fb947ca99f1e2462c547d907e4134a3e924900de5336070916ea9070674a41547da8fa4132a65c6d70e6d5326a559255295f01a40ab9206a95749540af904ca90b172431c86bf0ce151b62f4847107cd50fe16b9486907f498ca55904d298a52ac826926303ee497492a94c9240e0ed40f792412492067403285f128da021c3198631295e20fc1f4886b111e2034a4381cd05aa093ca429378907f1384920806501fa051c16a9487101e21344369401100e231c41f942d24921da40c3916f018e1c6414c831b04fe2a8c552943f19c152be92a815d237151b62f88065033a002c006803b21d203748b78187019e0504a57824905aa51b443554c980c60ed40f792410be20b5ca43880f109a21b4a63c4e707d153161de85f7085e0fd226fc7310605136e26d853109bd530e0ae91b9298300f4043540380ca500aa5fc7310a050f761dd83dca97b17c403283b506261444a4394ad07d151b6a3681d0904b209440354bb868a0992a5cc03b010d4e2e9c580cea96f0b5c0e742bd8776011c1ed42b9857a0ae41af54038bda52b4932c19d28050f361e6845724c9197631b865ca96b0b1408d54aba95643a40739248a95752ac8b780e1249152aea55947ca967061c06854b18b46169401254af876a0fa427093bc89d70ed416f84eb290e52b6a36886aa957061ca0354a989de)) (q (ReplayFast.packedGroup 6 0x16e48b58429286a45b292fc14701fa49260ae9146a3ff492430ad3e511365462275c24724be185427591ff22a601ac92c916d00c607bc0f5917122d2459c2f286b929fe226c9f29434a3ff13ac0f7824724be185427591ff03d60394933c157248548262db87610c21481601993f6a3ff01ac92c920500be119c0f5920889d7185492f84eb23fe53248b691650be2454c03081f722d2499c44551ff89d6185492f91ff048d4f5e2e194cca3ff07dca8d846723fe4f5ca8fc0e524754f5e02f93d729da490aa8dd4c929413556a8d8bcd02563552a8dc12f025a2ea2275c4eb24be454c8b2861522e2459c12394db22da179c03081fb01d6426c01d8087002a139c0a883e9228e4f9408b889b058a546aa56d4b7295a0fa2a8dc88f22e953c609783e8a4cf2034435943489d7536c30a925f048e13ac2339267290d13aea78805b03f60394925924724761794458940b249213ac92682d527ca494444d85fb2882493c2db86b50c1d53c6902846729e1546635a858eaa0b13a492854c386820c1aa5ec04124bb17341ed4615848e1854a6d81f724b91856123925f0c2a52f40ab94c28c2b1854a77c0412a4947fe02f94ef23fd53fe3b5858ea413480c90492010bca1dac35c94f387ce518c2c754f1a3fe017490294efa7ae4802a76c2d7281553a62609448a9cb14e42c654578bea1db4a655269a8e20fa230ad26900da4954a2b46139136163e30a858f0c2553862698856a9b701b41f948d98eaa2362a64c06d24a9530e2029252a97b10149025341873a4d02a3fc353060d51b6a5b87c51019497e03493e128da497c92a803d048e07bc0fb947f297a119c8d9815d22d152f68b694a181ca491aa3fd25f03de4f84034800d028e0b54a3692550076091ca3f940b290e4592a3fd47f22d951b6034925f24aa4f8401d8041048e521c8b683fd22d5497e9f0803b0082009c034824724be51b4a50917122da426c8b585e527ee220444e926d0d72459aa50c24727c200eca43c0e501be4382a3fc0df21cd51b603483f2a8b74d6493653e7a7e649b292fc3f327ce497c2099256a8af1074208925aa89349b42dc8037113a2204a665267a4be45b491f924724ce179ca1f86931136183c93685b524ae51cc93054438bca0f9aa1fc05d29d150e62f381cca4db16e430746ab8d721aac936540b9ea25006a56916ea7ef114c9ef53f58efe1b5c3be53e7880e0ff492d53d78be2093c9e7d26b1ea14f362db87610c294f262e983daa76b1794a6353a58bca1ae4309889b27ca0f9c1f2805f09ca45da8d9c3f9236a451c8d993a1a49217c49b7c24f24d54cb69a68736a63317cc9c1526b90da54340e652698822101492b5267a48e1ae492f525d883a101492f52598c0a0fda92ac5f707ed23662f39448919b0dbc98c48c780865462462c5e727ed23062f393f49167179ca7248b18bd251fa456c51f2979226603793a0912f01bc9da480580de2012449c3712659224603a9504911f102ca71465d8d3e1972446c3bb28ad13ae03284ea91170194a1f44cd83361332444c78127ad02e624180b882ef05940bb417f82ce05fa0c2c167030906ae0cd81aa8363066c0d841af833606ba0bcc16502f105ee0b2817a82e705940b9417582ca05d21e5c3b307950f461d983d090b30c2c449418382ce060a0c0c167030107460ce81d0839306740e443e9876a0fa20e6c19d0399072e0ce81ca87d70ed41f5484d882e546a3fcc8590ff11fb642c87ec8fc322443f04209909a08223e4c84d0f911f1644787c490d7223c4354873916221ca3edc8b10fb520be462882e9023233440847bd919a1ef2438c8cd10e1211646c8844811b2364046483591b220d2443c8ad1181001e46380068dab22cc36a45939132164a424c8970b2514b6446852c908f222c2964845910e14b2408c8890a590cfe424833e8fab211c19f47bd908a0cfa104c811041102363ea808c800f1ef400347c58f8a001a3e4c7c9000d49262f8806508ce0f9a920c5fd07e146e602f946ca2df0194a434305877a0c12874c40d29410b4e1de82d283c7068c0f1504d834250e27a9c783281506b62e081ac9ea30194a0048c9806a4f9a45dc3bf279922e62bc93ce8f870eec3e148b5877622e2452c3bb2791041e0b781068dc71e0c3714215834a0852226c3bf0899070e0d081c287b30eec1ec43df87760f7a321c7850c851e563c087948f271e043c947918f021e421fbc3bd07ed0a5e0d3829689730f0425c418f82da063a3ccc7810f310f6e1dd83da87af0eec1eb485d8c02536a41fc07926dd201e1dd93a487f3017c0329164879b0d4c1a682fe848f0f3492e945b00ca490402f916f209a091c03483f9100a04fc0e980d487f341341e6925d28b6017c8b793bf048d0f3e25684fc879b510c826824700d20f3c0f592552a3e05748dc803d107e4f2c93585e30c0a0ef41fc84f709e2138407e81a3004a10a492c85b907f6184444e889b1192231c42e88b511760f3439382d5061a201c40290e9249203748b7480f8d321a32403c2471ea23d4ca3d80930976152c37884d124d10f3612383cf0c0a0ef4826806907f213dc27893cb24d607ac92a951f02ba46e407e81a3007a009441f842924b216e41d983fb1ea23d4c36786d124d2201c2a5844b012616c487485d100660f32403c4d127a90fd614c8718879f) (q (ReplayFast.packedGroup 6 0x45c414c82a7023a134c9885171835606bc10e800122860f9c0478467234d454e9598027008200f401d92ed23f6450c260821d22a516462dd840b0bca01a4959808703d649fc032926b0ebe4c442c892ed08664c1435c88c122e2183a2c8d36f097613042c891faa6df00e42dd9153299a216c4408693113a073413a860ea4d7019420585e500d249ac9d992ed01fa516a987c73f25f6016c0fa930b261e07c4969530fa61e079c93f530f807e1dac205806900ca4c3c8fd80fd010e4ecc93585b925d94c3e01f85e50ed6102c03494c725da021c935c0650bca01a49598433260a1ae4460858f22e3469c44d8131a7ca04c427083e88e7f016c03492b30e7e009c020803f007a00ec976926f23f6450c260821d228e08748a9939b2615454e20b9362a28f0fec9b1473f80b6451c8d383bd00d24acc39f927f27c20fec214842f085a4bb498593050b72179c35c860f22a622748a18881011e524c426926f23f60684991473f80d2021c0f592d303460ef403492b307f610a4217842d25da4c2c982876b0d72163c44e8881109a48148fd873f2285451e02d92b301764f841fd8429085e10b4976930b260a16e493586b924fe07ac969876b0b1e227444087fd109a47ec07e81e727cd016ea9091430076016c97d806d228e4c2c2178086a28f016c97d806d228e54848a1803b22e249fc043926b87f64e928b8d537246d016e91b9147234e016ca90914309ce45c4935927f03de4c2c0f581e70bca102c969926f07d21dac2dd930ea4d7139c02d803b2566093c2f8926b26164dbc27383e907fe4974976526b8be2102c93583e8a2e348dc27391a700b64acc1fd9171261617941f4886d2a1a50d4a41927ea86b0fec91b84e7234e016c8b8930b0bca0fa443588a3286a4c1421992ed03d64f643b592d2a86b469c07292b2a2e3469c959843701ca4c128a3d521228648dca89926f2a760fec8b8927f03d607bc969930b0ed616ec8a392fb00c6139c2f283e9261f518ca1d514783460fec047806700760ef4214943525da524c2f0930f22da09848a3517187f6544c937917125f610a421792ed261650d42f39492a2e30184047806709ce17c41f4886d2a1a45c2a9dd5212286019ca5c553989ce10141f4551383e2544aa90d2372a72469ca9d9520aa7f00fc043552180ce5482a9ec03f04814d8e2e393e326c65332a9dd539234e0fec0339237256654dc93f815725a607c40fb926f261600c410e85bb0bce13343fd87fd0112227497d860f085a1ae4982553981ba4acaa9bc1eb2a2554d60fb92d2aa43021c01e815123f5531603694c4a74b10a421693a4aa27055c96954a7885a021aa49c0390b76183c44e87fd27c6085ca27545ba98e47eaa1ac42d260a1ae495953a5a60a4bb48d393a525654f9e93793df807253340d784bb2a254e962f393e682631a4c924916f0036524a044c5f100ca06741da869327ca49248b783e9011204c400353718be201941288465279d49262f880650d2645c6a5381cca2db09848b4c5ff26fd454ea2d9204a28f00940678293073e0c0230ac4b70dbe041a275c5e5113a226c44093e527be121c1f343f987f201ac30a84eb26e245b2275c61507f213ac1fd824703de07ac8b8916922ce179435c94ff113622849f2888522ee451c8a9517780c650d28a3d1690ed603ac84d83fb249245dc9d284e50916148425d815d28f6451a924d1691122492230ac3f903de1852a8dc2330c7a5482a50c39707611856a50805f048e119c1fc84eb07f60394925951b0bca18541f355338d721a8c9265523851a0b22a50c2472a465282a98c2130b6154be9ac858eaa5b13a4393552b89a60f7aa94c59f0cd9548e1fc806b26e154860488214aa3f0dd438c551b8ed607ac9215519909a53ce9ac860aa65b17ec99654ed8e0e1352a55c4d50239510622893dea7ef15fc2c641d1825607429d0c5830329497e5f2812b1ad9494e2b28790a47f01a4a16523d8bfa4dca8ffc061295546ce16284d4a2d721143f151658b72542a1fcc4eb07f6020c1fc8633085e18c40fb916522d61da491e516ba2d61da48b4516b848e45ac460876924a545ae3b49242a2cb091c8b5951f22c945ae123916b22d245b48d9815722a546ce8b3824724be0b54a0586bb090e386a8b5c0e5248e490c23394ed2816480416a814701fa05748d943f9848e0fe48b551758646064a8b9c56309ad45ae8b880e52495230602e93a08c27158c2a543f9848e13ac0fd83f90eca0fec30988c122ca459c8b680610bce1ae42c7889b27ca4fdc43248c180b647fc91d923f0d72119ca79461387f610a4309916522ce45ac03085e7118216e49ec91732a16073c45085fd22ee0b5444294412a3245d2309d51f00b6179c30992450b724f64a8581cf1142494416a88850c0251049279519897e161c097852087f3091c275876507f14f9ea1f86b927cd0fe60fd83fb2a32546c8b2916722da179c35c83f90b1e230444d869327ca45bc0e6824905aa45cc2f6946922ed546e8ff923b247e1ae4233805f29e71794a7951ff8c2647fc9235519810602141fd84292a32454c8b2916b0bce16e4a63914701fa4ebc16a831f039e047425d8004aa33547c30995192489184ea1f86b90d26184aa8cc5e700ba16e49ec94c7039e226c16a8693287e48049d791b4a9db119ca7653f787f6) (ReplayFast.packedGroup 6 0xeec7dd803306b2058c1a784010b72588c9d1886b299a4fa490283e707d2155c22784a90ae2204443c84790176093c13288f3015a2592b11c0650be205c40b6880d287e586e0e694811df158660b7817103460094b0d8ec72c323d54b10c1e72c3b039c7435619843a5862b0dc3bb077a585410f85c112ea58747598eb70072586c76086af0bca1004b0fc73f0999586e1dd821f12ea587475984512c363aeab0ec21f2c2d586e36186b3131158561de83bb2c2a0884b0cc9752c2f02a4477561582de3acc75b8ea10b7e07940f381e91d5e396c760802f08361abc2f2860f113a2204a6684bb02b2046474d560b9d8e3b2cb0596139d963b1c2da834706b2090c755816f069e05c4752826704a2584410f8ea103424eb40128eb3077a3adc0328401118958460b7817112ca258c012560b8bc216d434c816f02e2068c01283bb077a3acc75b84010c1e226c9f2960aac1f087c750560d807e012472d8e9b02b20794757560b877a3adc20091b926ae3a5ab04c12d030122262b3837d1111581e0568178ac0b1a2c9ca56038906154405681792ad257bab00c5d30ba21352affc5810e6204fc28055fd8c5a1cb41f6868b03ae181a429c83910a557ee3c2863f0a9557e60d281a304c957de2aa9584abeb04dc09e8024abe712b426b55f1858e5782af7c5512b6957b6332865f0b6115062d085950e290cde2aa95ea845b150429d8500844f08b419b8226abd70dbc0538178abd34b84843840325dd526e360949aabcf087c15b55e583a609a2aefc63b089909d613a867d255d09c61b282712bbd578e2d38716abc317640e1426d8c5e1df2134c26d069a09a2aefc207045157763229364abb712a442255d983a60c0aaebc68704b9575643987f4aba715949b255d18dda0acaae7c4b5020d57361bc9364ab9714c428055c984ea081c32780ad0451571e42e925905fd208e12e882308f157161b7956f0dda1fb446a95baaa931e549b285d12a9219c2ae1c219055d56feadf825cab831ef441b82e0ab7f1fdc410417bab764d240bd55bd840e09d411455bb8cae15743c655b98fa621d2adbc33d04320ac2adac44708bd56ce3808794ab631f1442455af8cce19842d855ad8c721744336559986fe5662ad5c3c309a956a63988500ab4f1bfcad2c37f2b4715943ca55a1888e1162acfc1c505c55676172959b90721fcaaccc5652b1d565e0d982caab2b12b427f52398f3e35746858def1bd21c7c09986eb2471564e1a582ccab23111c23c558f8cd24d92ac6d38508f1504e39282852825562e2fd8736ab1318041f8557faafe11caac3c71f0e4a3932ac2c10b02ed233e46782b2ab070d3411f55818a52117aabfc87b0f3955f632b8b70aaf7201c8915413a8261e72abcc39904d555de09782e485430a844215575850a210aab9c2a1045555c6ab4845aaadf0da42ab80ad2adb044c0bd556baad205ea411c82310f955a643987e8aacf1804a8e5565889a152aab1c20f0cd9558626c84d52abf012c9e4555180925542aaec6770bb2070c38880490db2135aaadc1d304c94f4e05580c304e606149e995598fb61fd2969c5c725a5532621794c8aaaf010c08f532380de4c8a43fc5f103991316422887f09895556270938aaaa71d0c2c7516d80e245b29c5c18700de4e2aaa8c101022d51c6246849328e1553e03995108297061c0a553d789864f5aa56c4e105aa52b2aa6c7cf108d552e2f3876b27b155262d38714aa8f210c4098228805700ac20c88c0a8e34fa4a388f508253176c09441498d860522aa2c35f2a871b6c14b5541808e0f62a9dc6b724d954de35b858eaa6b13dc9b955218b764b4aa89c5db009a0f7aa87c69929fd52562d385970e294bb62dd85e10d4a1cfc9694129809a0f7202ac3b503360154014889d11361ff49f284cd07d204a404e87c08263010ca3d871909760a6409894cca5670964a1c5237884a0af28d3c0fd0582045a8a1c5b9292942562f086a308ca4bb202dc05b212a4acc8d380e72286023c0aa923700de52caa7dc5cd08620af2a70c04b29c15256a6693e92927155c254946388be51864398846a617173498554358bd651828d3d435234d516e2709372a86b016c84a80e125654f7e15393dea7e701dc9cd53e78b8e4fa2987c5f7261d4f7e2e281aea7b70a3418053a580de543a988c18700de501a987c42b05a54c2e21383daa60b160c0cc52fba9f6021a976d47707cd4b4e018821d27c549be03082d7296d49ae35b860ca3f714bc28051718b2a4e528a9d48327e64f6239fc7fd113a183a2c8c0390b8e2304152813190c61f2c0d7405ba5661cfc97d930f24de016c0138041007a00ec97691fb22860ffc260821d26c5016e02d806929aa016c39f92fb261e1644985926f00d204c42e3915282631644985926f026245c493592ed01fa00e48fd88c110c61f2c0d782a52a6904c62c8930b24de0a64098527f80ca17c4a3048c189825332098c0692566021c0f78437086a49fc98292ed00ca17c44608039234e06bc09887faa4d701a4935880910ce07bc93f80650be245bca4a83e8a4d701a4440926b22a7454c976526b8072533425d84c1023a47ea8b8c06922a710d40434591a4de01a495986090bca102c2dd91530b224b4c3b5861103f6227444d81a311021ff49f293db23f603f404393df25da0eec2198025260a)))) (q (q (ReplayFast.packedGroup 6 0x3c8c31886709e47068c7ad81a11e920d1c1ac823d0b5617240b7834f0a6e0d5479186c50cde18d43ca87730eda1bfc3808f7905fe3e6c08f82d91e160a944d84f2383420d1c1ac823d1e463aaa7acc6ff0f293c8e7c2853f0a6e16342c38919130602b45264f1d82de05c4a5849358b3e19d2485c02b0b920d641a3890b0d7e18e449a8e71007e3c5e11e8670926b3aac49a815b1e2e3c2a49acf1d1d55242e755890b1ce224d478ec0e91f0924d64858e711d5624d478bc16f0a7e15140b680db1dc6057c0aa930f1ef23caca68937905ea13f249ac9351217242c7be8eab06b20d1c29b8545007e00f411e8f0b09ae13040f78f9106b20d3c7ad82672c323b8c576c2591812029c576444f8f4a34fa027c7950ce500ae227802b009e3df4485c0411ce2012c485404f80563aac7c6844f009e088c7a4803f009224d6738890b82b63c2a3e5cd0f02162d02027c02b1d563e3422b844f068e0d64121804f007e01247388f0b0f96218e0ac8f788f971f2c78582c3126a30623e5cf0b078614dc2a28f9709ba242a027c537078600ac7558f8d08ae16fc2278027068e0d641218f491e2e013c43187cb058a1e64a678f9690c739c47a484570b7e06b4401820327464fa41fd840327363e023e5c4570b7e046c25d83d110c61f2c0d64f179e922b44013803d1e16042c0d8880327463efc1e84ed3959e02a4620402b80563b1c06e93571df125e6024865d82b63c82015c44f068e0d6412185370a8a00ac4cf89791e3a010401e84d71e2e3d6432e8ed3086e10b47db8f231f613d661108457189e3efc06e93571dad3c5e2a28537008200f426b897904423ed422b8c4f1f7e3d64a888f169f7f04345684fb58082197476995111f623c8c7db8f638d86127a791c5c10d5e17942058f229eb30ffc6204f238e7e06b278ec44f0056267c1a38359048625e49ab8eeb81ba397a769c0eb1f6925e60138e5b008200fc01e8eb32c1e3a8474d8ed31d823bac4bc8e9b1d6614dc2a284d70982313a775ce9b1d6614dc2a284370d864e7475b84d70d660ffc2608de49da7133440193a328a93a9607380ed1d75267e073935701c23a5a455ceef11563d8a4bbc3a9187524d60858ad09217130c62748ef82e205b4455c26101b1197632e804d008239a232ece79007e3d32015c359069e00ac9ab826a805700ac32e817102da037445580cf1cbd22ae073802b8cba0d1c1ac8243089e00ac455960f004e3a8472d85c127c61fec34988ef1d4a23ce02b943491df1a7c75085c1004e4f8c3fe889d11de3b040f6815f1d5d23be2f084230c1d19761a383590486113c01588ab2c1e197475085c10d3e009c0b693e30ffe20a4b0c8e9704a65364140465d889e01041a38359048600ac455960f02e205b447781ad0ffe22a432e80dd019e3baa477c04102e205b47a68457180a094c0678edc9157583c7ac85c11d9606b440193a3115601040258e8b02b63c8a455cecb004e3efc22b8ad107a2039c745803d021a3c8a015c44f007e00ac76580e71d1500ae227834706b2090c024803f02e205bc9d68027037200ac45580e71cf122ae11084570b7e19746028ad1183222ac12893a327d20f440898f071cc607a420d8f1c8057012401f817102de4eb47598e5b1d3616fc015960d1d4900ae12885eb00ae073440488810055113e1a38359048605bc1a78171089e25dc0d081a9275a242c01283bd11de23cc11096151d963acc75b8ea52c26099c34f82511d8226a40fa86311cb6100c4cd48f386b20d3c7638fef2c42099c7b58251133e02b447948ef868e0d64121897702e205bc0d080252c4a23bcb0d834706b2090c0b8816f12ee0684012890b0352113c1a7961504ce24d24bbc44f068e0d64121816f069e14dc0b889772c1e5894b08826703460094b1196171d961a7c4c4960b1d824d944c8879b0f3e1e24769898d0eda3b3ab11d60f11de586e0548ec6ac23583c0b8816d2c2224d47f78253019e3be249ad61102e205b406c816f02e23dbc0d18025077624d2b07d61b2c1e3b1ab0dc21d04423d527b7d61b04a6093c7b7561b8a9214fc29b85451dbe09449d4561982e205b406c4977868e0d641218f8d12ee3aaa227c34706b2090c2278f8d1d56242c4bbcf49044605bc0b8962508aa115c7c28f7d077600940d1859d2c360f6a485ceab1f1a0d1c1ac824302de05c40d093ad004a3df422b8975014e242a227c44f068e0d64121961902de05c44bb821f04423a840d0802504423a941ac834f26ae099474b9623049e195c4cf56239d4a0d641a3834f0a6e099474b824f26ca26ba4bbc34706b2090cb0c844f2c464d5c4bb562582de05c44b98975004925e64bc845508a23aca4bccebb08ae3ed24bbc35902de0d3c0b8816d04ca584449a802512ee24c4b128972926b05b44bc8975126a58960648eeb08ae3a5ab11c34706b2090cb0c816f02e20eec9d6802512ee23acb11961b12e6121c0548ebaac4705c40b783bb004a16741ed561d8d2225969ab8264889f05bc0b88ec7089e00940d08f55043a3b1c1a3835904862592b0dc431086607f2213c429084e07f24b2c8eb015225ca227c34706b2090cb0c8f6b1d8e19e40b8816d07760ef47dd8fcd006617c4032844f1eaa08742e393e312ca1fea227c44f1fca07d4b0e49658d26520cb0d444f9ed60ef47e680650be2) (q (ReplayFast.packedGroup 6 0x9272dc03b0161036672d80d91d8e0d641a3823f016939960aa8e869cb7036476380452819036606c80e91d0d036606f80d91df113760aa8f3a86ab15ec0c241258b6a183a06cc06726ad028e0b68192814305b40ca404f8bfe3c72018c031009e028406e80e11cb50286027802b0142396c74b806f02aa3a7a050c04f006200ac0288347069e05b407580e71d02397c039807100de39f47358e650be2064c1d884e7014621b4a8680a0814739ac2f88359069e05b41f483fb08160ffc06a8e831cf2099c2e686c30be60cbc31a40a182da073412480d4809f00c4015806900da019c050804f1d6e037477740a19d3e037476c404f82da064c1a7834709ce0ec4015816d032601ac00480a1009e0544783404f805600240b681930a7e0284018806700d2151403684ff069e0d640358265009e054476b40a182de0ca408b404f82de05b406e824f172205440958e9b19260c7408b4031805601441ac853f069e15140b68eab00623b8c06d8e7100d201ac0368f2b1eb609947c084ff033a17c4273804f01172e440638be4809f0ed404580c501860fac5778867024a028c3e0403180ce01bc791402b9f360364018802b272202141ac8347069e14dc2a2816d0326065424d83b103e202841978329047a135c7db40319f3600ac1a3835901b24eb401f823d009e526c018816f069e05b40c983b103ee07ac1918267028258647b784dd06a93edeaa4867289bb00ac06c8f9b27223edc29f85451f92180428094da86ab05b46468ae718062e2409580a71d3d013e01580d91f364e449d6803d007e003c008803106b205bc1a3834f0a6e0d542a2816d0b3216542e882d109ba013c36095ed28aa4e540c983b103d60c8c197935704ce3dbc0a0873919662e242819238a8ab00ac2e485951f933e6c01580d927224e547db404f805617441a3835901b24eb401f823d0a6e013a7dbcfb7082e3f227dbcfb108163eda7e4c3ff1f914f061d489f6a75b021c06c53918ba6010421983daa64b02a452b52d38852553a7dfc639292d3e6e29f853702da16340ca497786b20d3c4bb4ecf868e14dc31a8fbf03f13a9611e867281b33a9472d803101b203ac7404ea580620364752499f8de61e524b7c15b1e0d036606c80311f363b3c018802b06b20d1c1a786c512de08f44cf8e8b03d239ac133825103e6303a4bbc2672c3125be018817102da25bc4bb51b3868e0d3c1d84fef8652046a4bbc0311d9e00ac72d8e8b06b20d3c4bb81e904ce07cc36281e91cd60944607ce75068e0d3c1d886a9075232924bbce8b0d8a303c3628e69043a07b473a8347069e0ec43548976981f39a410e8e8b06b20d3c735826704a21aa46074fbf8ee61e52767c031005618e43608fbf1d9e267c72d80dd11de397a4cfc99f006125be068896e9f7f03640188f9b9d82039c7414f97809257c278ec6c128653b3e2f98359069e5872759c76907522852472c419081a3ec206cc02b06b205bc1a3817111ca03647678edd275a08f47594edd87f654442118e7d080239e2767c8e50846107474040d991ca108c47283fb0062396c06e8e5f01b2102c73e40d986b20d3c0b8816d01b24e441694ecb8bfa1a32759c5d329353abe9ab8edc9d43169c33a496f81c2039c74b48e5806205bc0b888e51d42396c73c93ad1cd2548497687fd1d1622743b2817102de4eb473485bb0b1e50ec35c8e7d12de3a02750c0310eca3a840738eb29d4300c40b78171275a039c75085bb005a3abc44e87fd035e0a640aa815b1d3e3a6c75dc04b0e313abe0b8816f275a3a842dd858f278e50ec35c8ecb1d6e3aec4b7c4252a212396018876511c9242e02c83e891cb25bc4728eaf1102242a757c02f0b7205c442694cd28ba12ec7678eaf01b6055477394b31e5d3b3e0738e9b296a3b3a775c16f009204624b7c8e51cb639d44b785e10bc6179c7458e931cd60bcc8b68eea92df00cc2dc816f0c22531c44e8e6311021ff4a66945d25a612ec7478e69058a012408f48e58b7205bc4728611298e227444087fd02be396c731803325a65334a2e8e6909764c9474748e591ca242e44e953691cb179c2f2816f02e222043fe884d02be396c73e8e6b1cc64b4c0d18e6900920ef401248658c7222fa018c031068e0d3c0b683b1032500c64858f89005605bc0b680310286050416a82f105ea3d6c7cd8865296229443a981cf1f6a015c44e8e7111023c72432c5450a7e13f41de8f9b0ea6179c270816f02e205b4a67802503423d242dd81cf27820174a868ee32902072a018c16f02e23cac7f78865077600c401281a31eb521967df80a182de14dc2a281192366045a018cf2b00c2242c7c485e700563fbca678eab06b205bc1a3817107764eb4012823d1e9200c42dd94551f3602840aa81511ce23c2c214949d1f023e5c3af8864814301840ce816d11ca240c4b7894301420494095946ca99f0fec20b93c91ef952c621184171ce201047be54558ea6542a7f7cf2b1e4600f47dfc1511e153c8e7918f2a9f6b178c3a986109e4705547384f1d808200f47be884d1e1529462dc85bb1efa01347a4490b9d5605bc0b8890b1e3a00941dd8f7d1e463e142298f850a7e14dc2c6858714a13c8e0b8816f12163c7401285a9005617241ac83470d8a3c5c0f981f51ef2057c7384f1d83420d1c1ac823d0b56242c78e802b0b92) (ReplayFast.packedGroup 6 0x68c455805312ee399472f8e7100620144741804f1d16094c35285e1026239f41de8e9711de010c73c8e63082e53a2098c16f02e20f842058471134232ac0128047087d013e02a804f00a10156455805312ee399472f8e7100a239ac127805d00aa39f443f880d10d604c4741840b116217b47458e930d8251d2098c05312ee01444558e651cbe39ac02e80551cfa00c436294fb1cf20ffc4588e8b0be650ca02ace6b006239c447781311cf23a2c4b28e83085601524b2c5b9082e231202ac3bd02de05c42e485f70d8a259402a80250cda068476748ab915600c2732ce9f006125de0188977281932be2fd869692ef002401d802a92df0194743486380ca22c2236ce790b72503405a8045042e39a423487fd113a53da234c0390b8e4f8a0a6c071280d014e029814c82c710c49e44053801200ac02384691efa1064004802b008611a4785805302c607b4431416388d211b47c080090056014c03d805112ca3e1407181631dc511b6004802b008611a4785805100a601640ac8f7903da3aac7ad8f9112ee22c4771446980a611b465781ed12de0564004802b008611a24b7c0e11dcd11b6236805100a63aac004897701c23b7a236c00900a601440e2896f1cca25dc004802b008611b2732c6c5263125be004802b008e25bc47281c5008a014402985c900f6399421d86390d7e17cc767866c9d571afc98c4e878be24f3a732c1c5001225dc0708eef1de64dc477d496f801200ac029807b00a225bc0e289650086056c0768f1a92df056c0298009005625bc021815f03da3c424b7c0090056010c4b749658bee002401580450b9205bc29f854502da1b1421593b90c6a07e43b8832702821402029c05308462592528c1a1008a0092029c05312cb00c47c4816d281a002407094071de923be2e9923691570024a06413186b20d3c4b2813080a7014c018807b281a01140fe405380a60ef40188e97008a22ac03c807b06b20d3c0b6935704d620fc8ba820291570ef474b804300f223bc236c15b08d33c2c0708ed682c705b4a03414da81a00c2029c03108d2058c02980272819014e0b880b1016a01140218009042e014c3fe84cd01c23aba029c05302de05b443380e108da17941f484e126ae050c76b814d1db111b69ab8eee80a705c40b6805900ae014c45541639f02016402881711cca05c405885e50136058c023804514a23df47a480b5042e13343fd880327ca4e8c1f383e927d2111c2b88487228511a6018846d1f023e4402c940d004e179404d8163008e01145288f7d1e92425405a8217099a1fec40193e5274611a2236c5490a7e14dc2a280e101da3a1c23693a91d3f32bca06446d8bca1a94236940d016a009c0238045042e3d342dd961e88db179402c809b02c600bca73889d113622049f2846987ce0fa4236846922853a1e7e8940d1ede02d401380451f62085c7a794e7274e1332732c027005a3d2411c80b6995f00249ab4bcd8d264f94a78916e92f316e49f4469184921a5a32ec42527910fd62128806826318e42fe86c10d2103666d787ab1c6901560b781710b5216ac012405180a203647ed81311d0e10b47e684371fca179402a8fbb07ea3d542e383fb02de05b432e885b11024f9444e91771f6a50ec79d8ff70ed601a47d382f50281197602881311d0e01547dd83f51eaa171c01c83fb02de533446084bb1e42137601e8118826313740988ef900de4d5a098c0db1d8e01547dd83f51eaa171c01c805107f604c432e43f587ea00fc4bc8e8687eb014406c8fdb07ea3f9421b8e8703e63c8a1fac0550a6e15145e684d51dd603647ed805107ea3a1c5e68ff30ebe01547dd842d1f9a1794a638f20979b0fd474381f11f4e2f340ae8f20979b05bc163811687eb06840b7817107ea3f341de8f1d00490fd6028807b0c1201540e8c3e1087d01565e680d91fb601442198e870cba01547aa804d01b23f6c02884331d0e05bc0af811705823e9a02ac1d11e42012c06c8fdb00a210cc743802903a23c842188fe50b7610947e685e507f632bc7f9888f113a01543fe8f3b07ea06ba657c1d11e4205bc269811883a303647ed80510866056c743405180a23a7c6578f3b00d201dc0e84caf80a23a7c732806d1f9a102c0ab8fe503ee3e9a5e6cf6f1d8d07467e6840d1d0d01460288e871d3e074477c806f09b907460288e87179a3eec7b78fb680a305b474f80510a7e15140e84bcd9d3e2f340358e871f1a01c47554bcd9d3e2f347c68e8702aa3cec0378eaa979b3dac7c68eb71d3e0d6429f834f0a8a019c03680691df209947e68f3b09fe093c2738cae83a3019c035806d00d23be47b58fcd1e7613fc2f884e722ee2f3443680c32a1a0742791c15f1f4d3ade75b8e8708063f3474f8f1d80e63c8a75bce9f00da0ffc7e64e9f9d3e3f9478e8fbb082e3adc76393571df23e6c06d8e869f373e6c78e8fbb0a6e3adc7638359068e151401e803f09ae3c8412284c11666374c0568c449f374d5c77c8eb71d8e036c0438e869e3b3c747438f9b010d3ede06d8ec69f3701047438f1d9d6e3c7234ac69527c53dbe023940c9d6f3e3475b94b91d0d3cae1ac834702e202c405a8045047d3c8e77c80e11f193c76763935701b63be274fce9f1d0e3e3475bd3571d57038477c4e9f86b20d1c0b881f5005608fc01d80ae9d2f05bc0b881a300f2))) (q (ReplayFast.packedGroup 6 0x1c6c3be56798f3e385ab3bc7ef2ceb0e547fb40efaab203bab39d471045159c60e282feacdf575c5a8566d86220eaa72ace570f4e3952b35c06f0281599e63b82072ccd59a62c0818eaccf0e2c42156658c5a1dfab31cc770f3e31d29bed37d0331575e1c980c72bad2da63d38b68acc338bc3d38e30acbf594c5b6565d8f3e2daa468c3711dea23447db565b8f3e38c2b2cc581027e063ab2bc6010e714df60ca839b26f959565b487a716d5594e3d08b68aca31e84639564f8c5e1b32b11c7ed2c455866b0c8cdeac37029cb0d564d98ee029c5b6564b82ca1faab24c7e9102e089ab23c7e307261fbc91c5645890e031c0795643a62a03dab1fc55b2c7d59062ad83672c7f04340bb563d80ce01ac132563b86525822ac1d583076158e62d185a90d1958de0088023023158d61cd83b0ac67360c3d38d84ac6319a4363562f815205d2b16c373195558ae1b99326852312cc39486f7052158a6200907aac4f0ca41d856258f3e3372b11c8d50f195886058823ca303407484f80e92301587e80e900701be416ab0ec069028156ee0d9837b007a00ecadd561b9cd64c5407756198f42336ab0bc7a11b0558563438e2eac2720d43f14dc78f3e371ab08c5fd0a05583e0348146ac1b00ec11e560b8e361e72b04c3b107360652b03c3fb0c21580e10181fb00d6506a8b4c20303f601ac8b455f9807a0b3aaf8c5c700723e02994c3a12651070633381c0abdf1cc409f8300aba704ac17255bf80f602040fe86311be556ee9998353059156de2bd93d0ab63031c24480f4ab2f083c11f53fda7fa1bc2ac2c28f0595557640b87f4aab71b24318849caaaf19a473a55398fca05caa9bc5fb0e8154d638d86790f3954c60d98240aa571eac72b550b891a542aa90c4871c5d542e7fb80c5266953e6a468caaa9ef4cc409054f181524c5aa74c4ad2bf5534624680f2a99f0d9c65554bd96d632ac70b54b383a60bfa1c3c3871fed52c6319877e90ab1f6c42a83aaa92f18bc363548f88ae4adaa42c34b0591520e3c2820f06bd48e62bd9238a66b4cd43fa48198fa22062a36d46d1855520624483e308e92a6631781b303f51a0e19e825705c5194e1c8818488c7033454c41c7818e0e2c103827306e205942b080a7119a3f243f187e91036210c3ed881704b60974144828b01de08a411285eb038e1a0c2318653005a0234ad8547580e2034a138c27128e3205c3f4546d9f922c5aa2acaf1195632ea0dfc1bf281d50e62bc93d09fe7157432b8ff2a86718e411f53e7808604629ebc20506bd4d8e1a9834506b24d8a54cc0cb00491b8e06681d504dd0a4614886e2952f2a5c54c85b0a7a722e41c895bea7734ee43f153cf817603ba9dcc7ef03094eb6826800900824dcc22053a7808e110a9b1d33f2a620d7a9abcd6f018e32529a2d59b05cd4ce631886cca63306cc0fe52b38c5a1b2a92cc3bb077a10e291cc0c3030945d645487fea2a7006c0a351438dba16c284ac5d3209b110c21c806d26e53fde062857903093fce0558fe5890e56d27edc4af09a93ede32b8fb69fa302ac0794fcd873e0d7a7e4c5612bd53eee2d8872b03c20bfa395c72b0e5e16c27dbc0ab04513ec623f807b01ed3e9e7c486c69f3718b43be4f918366080a0e0c37b03823e36105823e9f131a2434585b09f0b0e449e94f81892e51c27becee72ab913ae1fe84ea9ef3179c8a94e8b87323a2a174c40105d104962f381249edf0dbcb014f6b86d256da2fcc5b70bf13d6e24195ee9eab15d4b044f4f86d656127a6c37b2b2d3cee03195389e4701bca6848c180ae4aca104c03926c500de01b88c082d70174a41408d82d602320cfc19f04113c861b78ee29ceb0df473a4e6b86e639aa78ec03927cd21fe032887e9e371064a444f0b806e4f5a77cc5fd2a693bd61b895ba94a3175452849658bae259274bc3bd1d2d3bce1bc95d29ddf10d4a5e4eeb80f24962773c04d20993b8e2af96069dbf157c3f296069dbb201ca39823c83b3076403381fc9db31564086837302ed3b3e0e9942e9d8f0d9413d83aa9957157c6554eb78e0e1362759ceaf0b621e0c14893289d5f075c34593529d570614aac80f49d3f15d409681829d1f09f44664e8ba6720ec2743c38f26893a0e1ce955a9d03111c2ab852c9ceb1c043c94e6b8ac205e2734cb1f0152363a731c49301e532ae0548178981f19e43644a51808a08e40e142e98bca00bc2dc82e928761464288926929990ba6017889d113622049f294cd0a16242a173c2e906720b9a4d0c579270e06024bbc05728712596025952a91df00e42e394cc916301a49d748ab825a04bc5da417182de05c452848958ba2523a2fcc5e30e8e1842236c009272904c6a7c81cc80ab251c0628a2480a71d7c308404f80a625dc0278e811ce239940728e5e809f39940298977006201441ac834f1156013c132826b00aa3a0c0988e7d077a3a5c47780270086011473c8edd1cc639a405a84c1042e4d8a098c05312ee01547418e710062102c2f2940d008e11b202ac0511cca0d641a7804f04d61b0431c95f904ca22ac0298977006239c40b7834702e217240f494fb273a52143368e691cf239f410b803907fe4d8c25d84bf09823a3c73181ed0086555c73a83b1004a1c04759404f9cca014c4bb805100aa013c36285f9112a07b472f8e711d16094c607404f80aa) (q (ReplayFast.packedGroup 6 0x86413295bf279d0ad69978d39050a599a154c1c71cae4cbc5b6964d064634e419c969102160c5c42c42a39caa071e5b6964d038e361c9978d39050a0cbc1b5816518ee0c34085817310b21f8c3f3882f071e0a1e157822b8432210a0e3cb6d2c9a0cbc9978d3906d6059463b833919be5a441038393021621640b987e30fd2210c40b829a813b071c04e965d067e3f243f3882f014e5b9c99783390f2e08ac66e8c850dd20c5c08595e710b108ae7e487e9102e1f6c0538371265e09cc44986310456341c04095b11a3908ae10382731f921fa440b80a706e24cbc085885905360e4cacf410faaa2135204ec1c7067e0dc4b73932f067208ac5788b052cbe09cc1038393013a043c14382a902b20a94b37881d0f7a3e547a38e6f053b00fcaf042878c5e043cb4683930c5e081c139932f160a0dc4b37881d1042205441688cb0f7a1f4444982b50a4e088c3c6410f840e09cc9978b05053a23445a2409d872618bc1038273265e2c1448d891706e24a1c7bb87772cf6043c0888287053e0a8c92188d125163b9caf09281007e01142dc83d120aa43f442d807d013a001a3bbc28910b10ce61cd89c68457071c19f8fc90fd2205c3ed80a706e25b9c99787770c5e224c642810b18d6235419d83392dda3f243f48817014e0dc4b7882a7045523561b880a71f921fa43ed88170c5e224c08587e7105e1f8c0b28e2f11aa210c10c968d056923567e487ed11aa0a7477a8cba9c5f042c7e487e7105e1fa440b80a72ae6594a635cfc90fd2205c053837110b2592414dc33d05360892449c273040e08947d882288eef071c19f8fc90fd2205c3f1881b014e58641398207112638ba19fd6e7067e598a1e6c1d3079a1ddcaec433f87360cfc60689c787620d0c1a28ecf0eef061c741433fa65e307c56c836b0ac20e6c1c996510c5e0ec41a196db2bde1f8c3f68c6b11ae2354b4685730f1a1914b3f41c7adce0cfc0e389c715b259449978c1f18560a141b5862f2db60c3408587e7105e0acc15786e50352580c3bb49c79d16071e19f932f038e585c19f96e7138e0dc464a8b1728da09cc10380a70fd2205c4498229044a360c32281a90c5e45a436349c786e20cfcb738285138e2bc41398207061a0e2c7bb967b8f7a2074b3749c7850a585c19f96e7138e0c34b0c96538c5e5bb2b0bc33f2c2e325458b820707265ba2b0bc285067e58941c982072cba567e1b881650fd63f2219fd6e7067e30ac745932f183e0a1456c836b2db60c3408587e30fce20d441782b3055e1b940d496510c5e1ddc0fd838f0e36567a745d32f183e30ac63a830f2dc90cfe19f932f160a3f243f488731a3a3fcc689433fadc65b9c19f8b172ca618bcb3d8b510aee0c341428e8b10de3fcc5a2433fadc65b9c19f967d061a585ab3ec30d1f9235bc2bb810b0c5e1f8c46b80a72dde588c32296f10d8e0ce4b3e56f1814e588c7e487e7105e0dc4b24821f05695bbe317968cad9f530485e56499f921f9c41787e90fb6029c1b896492c460ad47d8c64503521b347d88202ac930a9cb24433fadc65b9cb778fc92636029c0b28371265e042c42c827d1b060a141c796cf04320cfab77cfc90fce20bc3f48817014e4cbc317810b2dda2164ab9d5732bcf0dc4af39622aae70cf41b887892ae53a2e1c7883511ae0b8c3ce81c50cf23a2ab76cfc90fce20bc1b8810b2d1a0acab75c30d062e3612b74c37102ca3f243f18843050a1e7c6c256e786120cbc19196e32dcb4cbc56c8c2b183e31d41b596db02160a1437496c6adc759747e487e910e61e7c7188ff32cf15b861f1900cadbf173c12048c7821605ca42cd0fd118e470a429c85310b1574608995d0adbb172c38b56db8ac23d3ab6cc5770f39214e42983aaadaf1c0c3bf56d586d6156c0898176ada700f408b56d18b2a1c42b67c36d2d9e3f22b24c0a71f921e24b2456cf82165b363f3882f055d5b2e00a8116ab3704cc2ba82e52b36060a4e3c20706e23f241c5964a838f34e44e389cb160a33b46428c1f038e3472b64c20510855b1e9ae82b291a7234c98d8f4ead8b1c0c2d856238ac20dccb118e6aad8710b427f56c18af6060ab5fc01d001e02c2b5ed05b0d6a4172b5dd40700e6019c21e56b98eca4452b5bc00902315ad601e81f8ad6709941359639117d548625091031bff37fca908e14ad63004c00480b2ad5f15ec1ca818286ab0e541aa56ada88e021a115c78904555aae1f68440ad530e141d556a780ea09a2b52c6230efd5a8e3d28a0aad4306940d18266ad3f4a24921822321f90536135814d04cd5a760339406ad371754337569983ae09a27ddc7250f391bde14687050dee3eeaa45c78529155a5e062848d266a50e209dc13b026a0092b4ad69522361d8489f56958e961d1c88a561f81ca44daa95cb6b0e3e2c5aa13c37d2b6537261448ad90152314a6e3cdc71b914606b0f918101b6038c8814289814e509a0b4c1690512210a6e4d52b1b914df6abb8d84a65f4cbc9be55778f3e361a390c7212aed5a4e3198086abdf0e7caf7569198ee09cc66f5625ac4a337ab47c2c90bb20b32b46c6e50efd5a2e03b8146ad130e4c06386870aee121c22388229b8f1e946e34fcd851a3f327e8c4871fa138beaeb8e2ead0f18bc3bf56858fe61f7c0b0568391be1e72b40c1fb040601ac9bf567f8d8e59f633c879d2cf7) (ReplayFast.packedGroup 6 0x321433482e2855f1f9c41783770732321412b96eb02da082c3c0835f05060b8c32286630cd60abc33481a9047a1b6cb3042af86d6042c15746db8fce20bc3f488732dd60dac141809b0db61e542a685671fca042c7038c6b1c2d1b6e36d95432d660034a0742e39f1a1e4c9b281b70db62082093c37707324cbc1718377160a095cb7581270fce20bc3f4887306d6082c0858b1726fa0a1415781a91f1a08f4322809b168a38fc70c4b458ac23f94b3c412786d632ac0938e18962f596c7194b0586ee32ea578c30d055d261613c8e6293031e9c70a491d8ae63eea341c6830f3902760ca809d033123560d081a303f51f46398877c8f2f5a8c54f42b1864a0ec207fc5671eb102761cd808d06ee027464280ff265e34dc40e86692b9a159c28c8d2681ff02341bb839b190a0ac43cb80ff15e254ac5a880c70d0e15dc3ce88dd0f9e2d14293c447090e11e207fc08d06ee0ac41cd809d190a05b41bb96eb06d603fc64a8cdd28aa0a1408587a70fce336c417866905661b943c940ff86d65bac3c08377265e03fc33495cd0f2615342b386e5023615040858f4f0fce20bc15982b705060a140d4948306be35bc9ab94110d2e083434387d122a103fe1b58797265e035c6ff84a10a4e4a94085963304f247b41428e1501fe02a489a483182265b1a293c52719b619ec66345278cfa585204ec08d06ee0e6c997809d05c734e43cf83b1065e34da158c08d04af0ddc14f40ff82ca026c0218173022e1f8c07f93d71085049e0859326813b02341cd837707620cbc04e965d16d902760468377053e1e5c1cd83b1065e0c2404e836b02ca395c6c28e310ac20a140858f4f0fc61fa43f3884310e620bc10282b3055e1e240d4823d01363f9470b409d86d61e5cb1295770f3e02743f18cab1c31027641a88d7050a042c1b581650e3e210c341879d0a463d3c3f3882f0eb60aca046c199265e049c60f809d04ae0a746158379061a2b64142839906d626144c08cbb18ea1c7c1588c5d0aee372462988c7088e121c04642b1a65e307c615830d15b2042c142836b1b9202d4463935d1b0d0a761bc829e850f007400780ae844b07ec14e8200824f066412b8399013a0de49978225123a24645828cbb053e0da41d88b6b162e0c2414296552a56372405a8b4516a215dc2438447024e191432f8665050e0b8c15982b1021204440d48b5b0ace1e5437c84611f12186c0eb86cb03fa12749c8842d2be61cec30342e38dca1bac3ca856716b50a1e1c7882b1062235c41a88730f3a0b8c22f8679038a149cb648266824f54ac58283792b9a1e4c2b38b5b0a82046c0889491219102361c787e30fd2235c41a87db0f3a0b8c1728679038a0184093826904ce50d405d8205101203c4046807f0f8108960ca80a706de02741bc8257265e360c11282871a2632ec14f8ee30abe34dc67687e30fd21c7c1c788d710e634742bb8fe50f3a191433c955b0d8d0a1e1bc93890612029c1b788c70fd21f9c439882f053e0a1c08580a706de23541c78d64850f0de414f836f014e231c3f3882f0fd221cc3f193890612042c053836f02ca23546b28285050d35966b28d6f1c7f157c7f248d58c8a087c3c986e5056d089604e8379016a095c9c480a706de0e6499782251a2632ec14f8ee30abe34dc67687e30fd21c7c1c788d70fb621cc886873b0b0234742bb8fe51fa21e7432280bb08e21e4c0c79207220108961bc80a706de4cbc463822506762352112c37927120c24053836f265e1f9c4178225067a042c6c34e2f8c8a57326c3c2b3216e1b9408d88938ace1e52112c7e9102e1f8c1b78165112608944214d8386de095c1cc809d06f24cbc6c3827d053e0ec469a8e151b0632ec1848ee3050a394c3f3810b105e0acc37286eb0f2a159c71f4d87816a029ca904cdfa6ba05ca667c37919770e64642c32f076131de1bc879484af095c0ca429f872e0a7a635c6eb056530362fb85b0938f0d0c18049178dfe1e423e8c00901a5095e12b819885130e7cb2c4257813a0de41cd816d0f024cbc1448ad9183e30340b2836b07260ec46e48c53016a0c241978323195631d461587e3050a1c7c41a884305c6081412b824b06be442488686df268d0a2604e837907364cbc14480b50fa22c14578836904e6081c1c983b11d520cbc1918b172a560a1488695470c8a57343c9856710b31b5c2a087388fa302741bc80b5265e0dbc3e8830910b23214a2a832f06461f9c0858cdd192a20bc14282b30dca1bac3ca8567199d21661b7828906f24cbc13982071126245c689810d1dc6349c42c87e8922f4cbc1bc828904e6081c46ac10b1125234614287eb1dc5224e1b78173216e1fa408d8859902e159caee82289043159c38a47d18fa202723eac82f0fa9207669a87a71a6d1f461bc96348f2f0e4c1c78c94853f0c8c1d84225853e08923bbc3950af60e640e983230eee1fdc46f83b106860d1417f953504cd1dde19183950af60d540c180bb02460a8e1518e82867f19e432286c6856b0e3441a87ef05c205fc0e280bb04c90aa60628f5485470d4c767409d832a02740cc41c7870a3b1a04ec09d2c9a2db40e38e570552361c15a82a286731f8c3f38843105e570a15ad32f1a720c3c142836b02ca31dc1cd810b02e61f8c3f487e7106a1f6c41782af03520ad466f871f071e0b8c42181c5040a))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc06a81911861454e05a86c30d82126c9c091532af64404895876508464fb40af9110a7db0384852916d064e07949f68c48aaf7126c36086c3016a1a648a985e5081e55ec88385b50c1e226c9f296fb1216138402c85ed22ee056c88690cf216e0bcc03a93aeadf7057c87e557b89361b0436180b50d32454c20785e500b211fc33c80e12df655ec2da860f11364f94a21890b289209ec10f82732dfa426c174880721455bf624d826101aa064464e557b80f60ba4abd8202adf7038420796fb215645b43b28323064e312413d8d9aadf7038420785e500b219e42da860f11364f94a21890b289207949f654498ae2310456784470abe149c0b288790fba21c4408962f08b612a4a2453ed84f6087c139909b22da09841918c9ca2a74e0489d9129081a454c0f2815f2229454e882807b040643ac10f80e1215245b41308323180609dc618410f816a1b0c360849b0afe404c2c5810e9f2f179c306889b0d2605ac43f8fff2a9e4032087d0110eca454c100900503fa179c403900b298e4004160811b1f2e043a8a9c7651cba05b49c085ff201a1794205946b11364f948bb9003030e3ffc02f83e90bda138480b941905f61a243a09153089a4fb2b7cc32b27115bde2dc840128755bd62f985ff03f91bc625f85c30de15bce2f386108263179c09856f18af60e4c45c86870fee5a0aad9c37d0aca56cab77c58b0a9513d627a9588904b01941289435104a0a02b76c73102814ffe2f893fea59b091c96696eb855a4742833d2b50832419a0d8c03903615ba62b184d4adcf319432b8e08adcb15f4aca56e38ac6539426a566186ea59841d856b7802a5adaac1c3772b055b361a683b0ad930de43c956018ac64c82a69d6010cda1e14a6956c5ac5652340c156b39e9e523474f56a38bee0fc2b49c36b02ed58be2af962e8dc70e843714a99865a2a62174c05905d151b61bf946cabef0dacafb4ef980ee3be2b48c359009e19141a38242ad1b00b412353b380ca4ecaaa4c5652a914dbe2f3936ea8270e3ca094edf86de3b7aae3c0772b8d5a161b78178acff0e0c1af567d86820c02b3dd29120b6100c94a56798bae0f7a329c0c30ca559c68c080e101ba0394807566f81da03ac7ff566780ee0fdab31c6050b6159861a583410595597e00d800d016559760808118acb70684b2d41bf86f608fc0df82429f9b05b47e648cd8aaa23328bad1750cb5596e0d2823eacb3175433a565584ee3012b29d653159a09dc563565384f609cc5725651843e0874899545f8ba2517c33a564d8b9a0f722a7c5550aa2153c5a056498e3e2c52b1ad00920aa03ac8345633a01e422422b906e9d43166475056258cca0f7a41fc83f084d574e0d095d2ac3302a4557561787b6003c2d856158b3a16ac33a49358b2a24d22a9c5530aaa15445a555f3ac0219d2af3c00b0012033aa47d48f2591574e0d181f8aba3174c1eb55c38156029c55b55bf8a3a145428d8de6ab6302a4566559f84e6328aacec51b1969566e286851d0a2a38f2abbd05502b6470a8a9c01322a555ce37a96c4aadb16b42cd8714922f159c48b433982ca044c19c96d4820705b4081818e88c3159c2308794aab7044cb6696d49c0f1bac41842eb86be0bac1324d39871a381a693c5d90e212d6e6938b5b1a71349e3748d26aa8f0c8c1948296aa57176438b55218baa070a081c10306bd52f6a5e966aa34b468c35691a482070bdc08154f9a01e056c85f4853870a214aa7ac03b281d537e005800901a152f600d8015019d450e99891430a9551b633586fd0f2551563b2924a8207040c9f7c6df052d4f5e1c6959aa55b1ab43c492ac9b0f15dc0638d86a79f159c9b2537d86d6156cab64abf82ca059c55f535d8ace13529abc5d10e2d0ad609582b4a64f02a4b218caa923b0e3c48e528781863aaa91cc3932471481e14186e5106145a69c28526a26b1604a2c4d278dce349a884c38f0af604ac7ddd68503053ec639881429f2b0de4158c39705613dde14288309eb30de407f4f4786c60aca77ac2931add3b8e0ce94df03953aa62e293e2919f233c6c24e8b8e361dd2737d39103f9398e39484b309f93956394872d2b5d394e12582e09c8718049f74e33807e4f82718c1db0d2d386624780f69c2f56dc38f8e078fe620e46e44dff840e0da43de4dc9850a0c34ae94d878d0e149a6c2c36d0f19360e2d094669adf0c9c7674d658e3e04acace4819903208a268ec30d0565344e30f877c99db1fc43fa87bd103e0a0cb38825a99bb4d2ca844cdba7ba1c5a663c1e504793256a7c8ff6933f0dfc4cf4c7586fe0d7a635c1b70481214e185885298bb09544214c53847a18e4615c5d50cd9307e2b8852690630dac41896d496db007400b80ce96d7025422640d3803600540694b69861a0b925adc6eb1c852d461b581650fa92d169ae8f4e962f0dac08596cd1e9d26061b596d526ba5742370c6e1096a0a5a410c29505fd20760e9839d26a51b6e3be82e3a9ea1dfa157d69303f102360468198824f006c00680b0813b006c058408d832a02341bb809d0732082c997816d024e2c145b5879f16da1e041af82e316d1049e04e808d06ee05b41cc820b265e049c3c08c8506be0b8c40e932f011a0274093837702da0e64105878106be0b8c642836b055e32ac4c094bc855f4cbc046809d055e049a171c3770732) (ReplayFast.packedGroup 6 0x97422482e304920e9c2358f61051649b42fd880e88d711aca9d8fb288d71e0c032887f101a21ac9ff84e12a761adc2c788d90e86562c7e243a7889254ec7cf42e388920e9c7cf82e324d911262f285e71ec90e9e3c283a70bf6543c34743a7874e54ec7e243a78eaa163c171c69901ad0a2e7b28f611eea1d54b7b425d8f0a1e0c0d083bb0bb616c42ef85fb04ba3d7c7ba92630eaa3db42c793910d723d9a12ec1ab24c61dac2c786b904ba500c7e793911f8d097602d93911fc506ae7d78fb50ea616d42c786b90355043e0878fa11fa61dac9e3410f8bca043c7d592631fe209747e093911fbe1ae4a7f425d8ece5bda087c5e5278e1a94a73860f0b6a043c3b38f9e821f043c9b8876b03573ea49c88fa2821f1dac7af40fb84a225ba044d3e50d2650fc7b891b91ec900de7e58fb908063a12013c5b90b6e3f0a003c47f09361b0436180b504ba00dc89d91051d7e4044a8a9129076a0224854805f021e43ac0cd85c1043e06ac6208acf1886111c2af846f018a031c05f8b79180616240c883a11862063c1d38cab27c21b543f18027007a1fec422800701f643020d5c0b522764414875821f0b8206ac88a83a905160ffc89083db07b2175c2b1913d0f221e241538c3f2cc2308a0d5c1ab051701041ff9120835706ac0f590f8835744142f8816b10121ff40d593e308d20a6401a912121825b2ca3e410fa20a126c403912107fe079c87c803f215217c40b5880d10d64f849ff84e721ad02263618037016a126c12e90112a2a44a488286c1227611fc033852b28fa44842df8089043e54fc875408987fe02d487c8067021e43ac01c86d504121fec25d84c10112492486090d700164f52087c0672a7d00de12e80b50d82126c34c828b006e043c1718fff2a9e1122171d0130b6a0b8c224c40b20190b8e9c09005049e1d947cb410f84ba02d43608037202616d4145849b0d32043c806954f27023ffc2249004821f097405a86c1006e404c2da828b0d3217941718fff0892017c802810f0eca182c44d93e507d245dc2f684e12006405c17d8144821f00dc12e810e85c7097405a86c1006e404c2da869908d61c8c802826105c51c8e032813088d7097401b824905c7043c06a4037816a097414586c109361a64a8a82e30e46019ca3e8ec5006e44ac87d91230bca16e4307873f113500de2da80b51d8a019ca3e846b0bce183c44e889b11021cfc88e80372d9d1cfe03392490016021a235c47f21ee1cfc2f2846a9d8b019ca3e8f1c9047087c9f1472385c6126ca8a80b504ba0a2c36086990e46208c78e804107b6175c76285b3228244ac87d87590bca5144a1f4f1d8816105c88e4ec58b6a545420590f70bce50fc349889b0eca1832411c40b21491c8e05a849b08fe1a6439185bb0e7e179c224860f2156227410f87fd0da91cfe2dd90fb21ee087c2f2873f0da91c8e24d86990e4643ec85590ed0892201c2dc91228e471a642da872321ee4294224c05d08911c8e2da849b0d321794391909b007e183c44d93e527c245dc84c47238bca16d424d869900be1124235d0df007e51dc9f0917721991126127813085c7126ca8a80b504ba0a2c36186c10d3214ac0f382e308921794235909b21da017c2da87650c16226c39193e521ca45dc02093e121951c8e44e889b11024f941f484e122ee17b401b90cb21e22244859446b8bca02d423f85bb0c1e227444d88810ffa4f9436a821f1d8a42ac02f944307d211ac237872300725334a498f1c8e4701aca3e91228dab31045678c4303564f8c23484470abe0dac01a956b08b511260f3912b214a439c3b2821f0b1e310c44f80c703d620a488883a905010b8e0f3840b082e44ac873911d0eca087c02083db07b2175c0f58563225e1e443bf878918f90a2e360849b0d32401c88385b52a2a440414590f300d60b8c200947d21fd0b8e24d951522021a6436186c1220e16d414590f30a56427c02f84490bfe179434c87650c16226c9f283e90bda138488681eb05f60b8c39d452b80d6098497d44498bca1122145c28b2a2a44042f3852b0eca182c44d93e522ee433c9f0800d276514ae0348449a19e1d94a32917685175454205910084bb02d436186c109361a648a98f7d220a43cc88384230cf20974880951100ee0554867425d8bce015c092889b0d2652dc9f2889d0b6a04c40ce847f076a3d449ff85710716229c2da80c72892081c12e8823103e14ac22384490cb221843c4828b0e461b527bed1530d861b0424d847f27da10347be80b500f60ba4b7d82772db207f440390f4adf70ba4b7d8c41159e310c61884470abe116c779887518961fb4b1656fb84e65b6487d90f5043e201c86f56d990fe1a4c44d876511653df624d86c10d8602d49f6840d22a601ec89d90f90b165b647be8273043e21fc8758809101a201c440886b22424ffc2df850b29313df689d8c31040207f47798329065e312c7be878922795b6633c8277074e09ec1d2896f10fe3104567880d195621ac3f190e911ae5b629f6c0b50d86126c9f696fb0bfa54441f88013001215f445d84231d863b0420c912107b20f6c26796fd8bae5802b7dc42322514fb68a980b50d861b0424d869927d955ee43a87ed1e414fb607093ed2256553c85553ed81c24fb4aa7951100ee055484c53ed81c243dc89490a500ae16d4098824904e6)) (q (ReplayFast.packedGroup 6 0xb541e584e128d23fa2087c00103ea06ac34981f11f4a079c7b48f8b01123ce43c1810f1dee093c02e816b039249942ef82d50a563fb2087c1f503ce07c40008f8b03561a4c7d28f6901123ce49e586d481131e14030926f05ae50d42ef81c90d223fa2000c1ab0d2607c40f3878506a20d5c235810f113a220400082fd0112179ca1f81bb0f0614f42a18f311db6019c2248f4304ba3cd427f80650e8250d42fd8f3e84bb1e142a3835d0a7a14d40d083bd0c02390c17185d50bb23ccc79e8f4104ba3cdc21682d2889314f42a1871b05b2500c28081cb1e6a094491e8f3e83770184937944b039a50d47d58faf049232ba044c00103ce3ca40f881571ebd00060f381f1035611ac087889d110200042ef85e703761122000c1e703e206ac23586930f060004044943f039a52dc12482d5079611bc2f6c6010a5713ec3a0446fa7ca1a4ca1a94b705aa0734124943f0a8e1e0c29e85350a8611bc3a085fb11324ea2237c4e107d2226477843cb85aa07c41e588991dd10f2e0d5869324ca226478040898002079c0f881ab08d64f941e58f6507d21384044852b0f0a0d6c1a885fb08de1a5a044c089277e3b82295c1e71eca06ac9f285ed1ee90f2e0f381f11ebe06ac235810f113a220401f835106ae14ac17f81bb0796057478443cb80d222c41f680868377079c1de803f0f0a1e0c29a854303420b8c2d88f610bb206ec7b98f0b07963c22295c3bd0f0a151c1ae853d0a6a0684300885d1c860b8c21685d50bb23d847b38f6d04ba3dca000c1e703e206ac235810f113a220434987850a8e1e0c1ae853d0a6a0684000852b0d460ef430084fb1c860b8c3a085d905aa1cfc7b0945d1ee51cfea1f81cb0492225c776945d1dfd1a8e295800103ce07c40d5846b021e227444086930f0a1a8c032873f0e961d541288caf1fa51d560e582d511311d2e1ad835104ce17ec1718fb30b72533425d884d28ba3c649cc8fd48d47079c0f8852b000206ac235810f113a22041ad83510d46099c2fd82e31ec225e42fd82e31ec23d9402f8ee100d21e143c181a1030e501c068868d1d4e007c7c484570baa3db2351cf6500be4e7c770452b83ce07c40d5846b0d2614ac351873f1eca017c770473fa87e019477846a386ae0d4435147279f4201947af452b8a561b561ab835103ce07c4351c2ff100914ae29581e703e206ac2358693007e1a8ca1f8f0105b23ba2351cee101ca3d9c21693e08a570d5c1a881e703e20bfc00081ab08d61a4c3c2835b0a56099435186d5287e09442de8efc8dab1e1477082530b7a3dc2351c1cb191a3b8421680e51ecd14ae1de835706a2079c0f882ff035611ac087889d11021a4c3c2835b0f06068429581cb1132099c2fe954f25a616c42168f610baa3d9ca208f6c8b7b17f434b452b84920d5c1a881e703e20bfc44c446b8d260d441ab8f5d1ef6179c8ff8f2d08d62274440852b05fe3e7416c926522de072c02e8f831dca3dec7ce87550b7a3dfc21492d31f261a1c6a845bd800200fca63800528ba3c3425d8f99058e5092295c6931ef611ac44e888123fe3cb49f287850a8e0d7429e8535034214ac7c183bd0c02217472182e3085a17542ec8f7f1f0e3e3c12e8f988a573dec8ff8f2d10fe45bc9ff824905aa1384a348f9310c64efc772446b834211aa0d5c1f103ce07d40d0889b03563e2c7ae8f7b08d711ac7ce85e724123e643c2954b0ed63dfc2c7946b111a3e3c2fd93911f261a8c7c3446b8bce1d542c7861128d616e47c78f7f05c64e447c39403074f1a8c7c185fd1f2506ae44d885b03e2079c0fa810f1f4a3da40d58fcb280607d40f381f11136043c7b4885b03563f2c2f8806503423fb41d381cd101a21ac9ff84e10b7a17ec171846b0a5516f67b485f100ca0734406886b27fe0d6c1a882671fd2218c77b80d5030e139c79c452b8f0a1e0c1a883570e8216c417e8fa506b60d241a883b107522664237d3bf04c911ae0fa81e703e2226c0878fb91ed2216c0d58fcb0be201941d381cd101a21ac9ff84e11fda00fc3c183510a6a0d5c2a185950bb206ec3a08feb05fa3c2c78f83cb81fa52aa1d3c1f51fda079c7b48785049209446578fe885c71e143c181a10776176c2d8425d8b7a12fc22883ca835707d40f38f6903e21e141ad854706ba14f41a885350a8606841de81ab1f7209747f68e430b6617542ec81b709aa3f9c7f584bf28ba0f2c01984511d863f64a27842d04ca3bdc1278cac84bb07d40f381f103563ee41d983bd1ed23e943c2878306a20d5c0d0871b0bde0b6417f825d0b6216cc2ea85d91fce3fac3a586d105c63fa43488f6905b217bc03681cb1016221ca2d872685c7094431b8ee284bb3da416c835b06a217f41338fe904a232341f68c9309d2057479c88b11e3d06ae1de8f691f4a1e141ad85470f060d7429e83510a6a0d5c0d085db0852390c2d88fed05fe17f416c82671fd20944646410f807e1e142a3878306ba14f429a81a1021e0ef412e85db1c8616c42ef85fd0356498c3b5858f278e1ae47f8865d1fbd09763c2825d1ebe3e7c2f394e724da3eac34c8eca84bb0ef43c285470f060d7429e85350342097472185b10bbe17f41718fc11f8a1d549e342e38b72539c30887551ff50a2e7f894e71f7909762ea85d904ba179c7b68f730d5e4f3212ed26324123fd2087c785021e) (q (ReplayFast.packedGroup 6 0x179c3c28781004e183c34c80f90bf23b440a58ff481f316f402486931136014c20785e70c1e1a64a1d874300ae03ec04f80bd118a049440680e710d64ffc27080f9074e1cec2fd831f0516294476643a78f0a1e0402d8ed5029708e4b4d40f98f0a1a342958ffa817b103c7bf80bd0295027e2de8053081e0124349889b01f6027c07c814ba9c63e6207cc0fb0b7a0124349889b00a6103c04f80e7024a223c76886d514a23fd204fc7830f020b0c69387270e8622ca029c0490d26226c40488810b7a179c07d87830f02014c1d3809f0586349c39387430295027e17185db07761e142a3835d0a7a14d40d080f90b6e027c7cc8fd508421ae4721858f0ea63ff2029c053074f067401383a707ea00bc20d851929990fd63af8fc2874f108cb79419d8f061e0416185d90e2e349c25d8743029e052c7bf414f8b72106ca4c414b884622ca029c47f0f061e04029809f0586349c39387430d6e108c2c740538bce1e0c3c080530586349c0a7872680a7179c1fa88071faa0fec02940f981f2108430786b9074d03e63c2854706ba14f429a8f871f8e3f8472185fd1fc63f7c3a386a50c1901262de84230091027e2db8fe107ea3f52024c5bd01f61e0c3c0814b0092027c1618d270e8602f407c88b2817b00bc348409f80ae03ec2de814b009250d4a1f85e7296e0b544bb8249013e03e405e8ff91dfe06ac7ea889908de3d0207cc05701f616f40a5804901ce226ca1a943f12ee09247e08eed1d6a023c07c944b1e6601bc0d592491f6503e67e08785195e3f1205ec5bd0296027c44e88812911027e01385e728f101262f3805712ee06747bf802f0b721a447cc80530b7200bc1d9889d110225e4a4c8f0b09763c3402482c1023a03e43e080bd013e3b94a298eac8d2316e43c187810586176438b8d2709761d0ca6693592de5052e2de80fb0f0a151c3c1835d0a7a14d43c081a10776176c171814b0d221cfc2fe8e431f263e742fc8f990586349c3a193c28e7f1a447c194e31f321c9e2ed87830f020b0c38b84d302b63c32348c2e311364f943488f930bfa17ec7c190e91f391a464608ee511364f942ed83bb0bce015ca5b82d512ee09243c2854706ba14f429a81a111323cb4a25812f1f3a242c7218f828297015ca1a814b0d2203b47ef4691829616f417180fb0f061e042fd80e70e4e1a4409285f90daa1d2c5288ebd0e7e3b423a5c7830f023f747fa873f8d72554c69346d58bb61e143c082c3036619d47fa46918b7a179c02b94b702960b8c2fd86d50e4e226c9f286908e4f03b47f146d585c617f40768fc68d470b0c693414b80ae50d42de943f05c625dc12485e70d46226c07386d50bfa17ec0a58ef11fae3ae4a25808f274a3cd20a5c2e30b7a179ca1f8057286a1a8c44d80e70daa17ec9f294b705aa4ffc27085e722ee056c8748f431e4a052c78046d5a7ca176c77e8ecd246e023c7e9924922ee01bc79f46a380ae50d417185db077616f407d81f300021e142a3878306ba14f429a87810342049435185fb1c863fc47e98675111e4c647fc876f1a4d1a8e09282e30bb61e143c086d50bfa1a8c02d86c10cd91b5617183f50c0d049635781248d470b8c4bb82490c0e035c34c874d0b1d16f607d81f300023a147c585bd01f607cc0008e851f161a8c07393111d851a8e07d81f300023a140aa8f388d231c949ff46218f0a0d6c1a885fd2a9e099434b45bd81c23bda0a5c06f01fa052a295c7830e6e1ce427082d5021d141e9cb8f2287d71e846c641bb9ab60c446cd40fb837603ea1abc7a11481043ea0093fe81f7141c07d800103423a142e7852b1cfe043c17185bc821f39b42f880651ce60d6c1a883570c3e186c2fa85f305fe3a541338e8d24ca0b64128880d192e043c43584e10cf60faa2dec52b1cfe39b43c287830b6216f474a80890be201943c186210e6e52b439c46219ce60d241a8863307624f022dece6d06a20d5c38d82d905fe16f43a889ec8b7b1e044f8862f0f4227a2295c7850f060ef460641bb82be03ee00080fb1f3e0b8c0dd8fa10bee08020ddc0fb1f3e0b8c0008e7707c2141c7d285f50be63dec7d781bb101a21ac87440fb800208040008e770a563e842018f5f06b60d440d085cf1ef616f430d86210be6099c7d5825101f619ec65845bd9ef63d7c3c2835b0f060d442d885bd04ce3eac12880fb133619ec31889a88b7b1e04b1c86310c5e29043cf8a3a8a571e143c181a1077a141c7d285cf1819141e0008609040111be2f38057179a226a235c74327b11126207841b1f650f2e2da869b0c1907262058e84821f326438e8c928113022473d840d1f6502261ff84191cfd000600083fb0112043cab381c884bb01747bc41c987f600fc0e485db07b506ee7af8fab0e4e50d20a7c74324d5043e0878089000207c40f381f5037614f42a1850706ae0d4417e83fb0392102c0948fa11eca3cd47eb825d05ae13a40a78d7f1e32134c3bd425d8ea61dac7d741c98816105c7d94089800202240fa8f8b03e23e941d481f503ce3da40f88fa51e720b5c1a8835b007e00041fd835705fa53f41328f8b1dee093c1a483b1191506ee000806d07f654fa0d5c7850b79043e000808987f638ca000c1f5000202240878fca811300040fa81ab0d2607c47d281e71ed23e2c0448f3927ca01942f8887f22de4ffca1a816b0492) (ReplayFast.packedGroup 6 0x1836325864d12e917e62be84fe8a27144c51545ed8112008c008832f065228ec08b85130a3228aa2edd299248e088c88045bb8f46286a295c39927e1144e1dd83c122e50fd694b8417251d0e9e2b282ed8afa16320edc019003e528a044c08907f60bb2044c3fb074e0fd420c840d07760ef422481db0d8a1b0c96c928f25b6022483383bd077607b40f9927924ae015c01685c1043e1a54a1a408981121da4289851b1539144e1de83bb07ea18bc224c40d0846106496b43f58892076c044852b0b760fd4362851f153a144c54485672b9a1ec450a45bd8b7e00e410f9175104516ee224862f07eb0ef41dd83f50a8f0ffc205907088df1bfc237452b8112146c2958a9d15420eec22481db0a8e0ffc20590710d8a1b0c83990750f121e6c83b876d20f1151e1de83bb20da105c83e86c50d8641fc84087890f36420c3b690848a57022428d879f1541130e3d484a38f462ab2238c7ad0f462aa2237c3bb07824d72235ca830f5a29fa224c3fb074f076c251808987760ef404481db074e0ffc2068e7905e50fd683683cd882e41f21d3c1db07760ef404483a71cfa0bca1d3c1db07760ef404488e505e70efc1e0858b0b12152a0edc1db077a0eec179435d883658a2179c2f320da101483742f388220ffc83d41db8832076a176c0190022021a171c3752df10b061de83bb093618c421c428b815255c20edc3bd0776107c20692d4839b00ec9d341cba40a104ca7941c98bc6105c2dc87532a3106f61769500835718e431e826a833b16542cf867082a716ec307414b8b82208a07dc039299903e62b28c76817b391c3d28db8813f1cb427e40798f4637e2029c4911c35013627f873a809351749ac8052804f18b492c40058f06180c17987388007112473f84011cf50006002800307f64e040018027000a07a40008e7f08463f2a001c027009200147c181e91f961e143c080030d321abc6158fce8007012401380051f06000c0738eb903d23f2c0f28fa100f200043c18781009a027c7c880bd0b1e2274440814f02a612ec79a871728f63f542618f18817b1e0c3c087430ec2349c7ea409f8092009c0018f8301ce3ae402280e1283e3bc2026c049004e000c7c180e71d7201140708ef1036e507a024c1a1000a01342ec85d50c0a01e400181e503d201247c58f8f013e1e1434c869b0d1a3e4a024c00503d2079400181a1009a17542ec80790c0a1e14024809f0d321abc352868d1fe1027e017815f1f5a1d7ca97945c80f301e4001800503ca057c7cf40798006009c00281e50342176c026815f1f4101363c28783077a598a001c027000a07940f480010f0a1e0c0d08e851cfe0ef430282e30b6216cc2ea85d9036e06f47448e771d221d8473986af0b1e22744408e7b076601e429a854309aa12fca2e80030066397404f8e8d0bc2013204fce731cee0d241a89511076252c41d48dba809b19e431b88610da23a54026941902ae399a026c35b06a2507c1354027800a07940f480010f0a1e0c29e854307c2009c7428e771ce61794026876b013e226c9f291771cce03e473d83bb0bb60b8c45f81d703b6180c74684fd017903e60028001004e01340f48e8503ca39dc3b583e10a6a150c1e1843f01f2176474884d5097e1dfc6f340f98002009c00281e903ca0f841e1843f009a068473b8e850ed639cc3c2878306920d441d883a913ee366c9e285b0813f50ec2c785b3013d02f68dc938b1cc1013600281e900020724013c027000a07a40f2804982be3e92013c15f000a009c17186030f0a1e0c2ed83bb117e103c0f28f7b1f563ebc35287530b1e226c9f290e8804f00140f2802702be3dec7cf8fad009206e40d980e701c23ac4a0f8ee8809317643c187811a4e1c5c3a184bb2dee4d640a74027881e179402c800503ca0ba47cf920911364f9448583e709c23e7c3c2815902a63c54799889100ea03f4a1681471e460f340ed8eed0d2e11c47e04005800203ec2de80051eba39b40138f6100920ba47b24049877a106c3c2854706ba14f429a81a100923dd472185d50bb23db47b986af1e361d7ca974049883616e401787830f02178c3a98fb5298e227478488810582053ca2e84bb2a563dca013c001000a39b407d804d02aa056c79491a71e1100162de8001004e001473f840b004e00042de804911361a4c73980051cfe0194a1a8e8d10fe092405e85fb1d2a512c73385e7287e398407c82d527ca55549ff40bd8f0a1a5a002c0bd004e00042de804911361a4c2f387850f0606841de814b033a17f40d582e30b62092473d85d9039a001425f8e90833b00042de85e7004e39cc024889b0d2603e416a87831d1a50d40308e67033a17b474a419d804e00043cd8e8c8297009c00085bd07f6105c4038e7a824b1e0cb2b40f9839645bc12482511cfe06ac74640bd800203ec01380bd0b79012600080fb004e16f402480bd8e8602f43ac8e90817b1e0c3c086a2813f1e143c086990d5e19b47444049804e00040248e7b0bb616f42f387850f02027ca35858f1d121a64336409f804e00040248e7b07f6201a024c001004e39cc2de85e70b72012474887592dee18443068e7f07f61a943108e8c80a71d7c9ec40498b7a179c07d87830f020b0c2358d26804f16f407d804910121a4c440889b013e06742de80490d26226c029840f01f6027c05e812501ce)))) (q (q (ReplayFast.packedGroup 6 0x44ab9413b802204ea459c0111ca91bde00886f688c70044231489780224d8a443c0111d652196008886490c70044ad7482380223e22407c0111f4d1cae008872a901b0044afa480b802257b23e0c01128091dee00888be8243004409045b1802216c2012c011004918361ba860c8eab4e542cf844c89d74e74004930a82a717c40328f8109d6054a3a8c04107b1013629e8543024a013235cc7830a6a1e042a187110cee175c26b45bb8f0a1e042e4866c826300042dd8f4b1d5a088c7c7405d84b201740984649980e03145ba460f855a3a722ddc0010c1e16ec7ab460f843e0874764402380020d6c1a4823d28e6008a2dec00106b60d243c08ea48b77088475145a98b521a1c33d8cd48b53331433e8e28898712b426a4471821a05d2235c011048608fc047938c82f70dcc056817a87770d4c1a282c882e300440b8802a80330034a224011803200440cc42c38e621d520e5c5b9039500460088019011a11c423583ba842b0e5c2dd4089863a4eda00fc39926a5004600c808d042a0ddc00f801105860cbc3178c852c620e6c044871b0f4626bc4b096f114f10b0e58282148023006404684c3042a006400886692d921d441bb9411058658222cdc3790b45085600c859b06f2168c00c859b06f2023428e8515151208542b395dc88d73d6428a846a8b37006404684710032023400f85a90b36130c31786750d8d16ee18e93da8b5b0e5474f4089811211c47cd880a88df0de464243bb8f521eb4552402784460874951402386b61dea00fc01f0032023200fd3050b0606543d486b9077658e4008801f02da0e6c05880270f02008c23793310ace58dc251892926261f0454444a386f20e6c642446f86f2160c29795cd0c8a168c10aca5d125226347b78a728047007c00880b12c7219a49b095cd0a5e008a013c0270945008e2c196390b52008c2d6801f0f020de4998856708de19a4b0482150c1d11be1bc87810776160cb1c80112d9211bca0896090d9a0b0c3b9875088df0eec2c196390b52007c10a835f2c121b3415d87732ad9009e013851b08dd009e04480270a2a28aa2d1c32f2c1111be237802710150b361ba82cc877758e436083bb0b76168c48b87b10a2a28122d1c7b10f5228521ddc5a90b461a5c1dd96390d8257342b383792d924e2419783292ad90eee3d185a30b5258e434b869914f2298c3d484a30b36008c00883bb003e32ec1bb8375016e2644497811713aa070c0568f6f0216192485b90b30b7a42ea405c7a3148116ee3d885ba8f83043485f477b800208fa01bc10d2c5d000e00180368ecf00041ad8349047d1d861bc83b08eab0c9caec46d586ea1b52207c40f20dd1d461bf85ed0cd24f3cab6474b86fe4d923a3c631010d1cfe06385268e4f271c15846d586560ec235cc49109162912351c38d1c2d1a461c892868c431fbc329460faa8e0d7a306d485076117b61bf86690f25144e1bf958e8783081c06493d2877f1214ada43bd8ace0d5e33495cc868f08145a842f38cd23e32174c12b23590b3618e94a083b70dd40ed42c18ace135a0edc28d063a0b32059c62d0d99015629388770fc5006600c82c100a901463f68e808033076c02a8051011200441df83c1003e00642c486c505d2287c2a5878106920d6c0008a41047e25c4059865701563b2200cc08903b60ef40118019003e16342b5857d0afe28bc0688947144a03141ca83550fee237c0a1812d22ba456c23284e50f39076e0448a250112162c50f89070ac60064008801f0162021cb1b80a9090e53e202ac34700aa0ba43c082f280ab16a42d183470d1a1594044858d0afe076c1ab8a35144a287c4a3867b090a01521abc011003e02c41de83bb08760d1c2b2858d0afe01442d4859b06ae19c41bf819303ee07d4b66823c86af0d1c2b2858d0afe3bcc0c9434781120d1c1ab834700a21e843d3863315590d1e0448051146a2aa43cf863315490156062919e80a301441dd83bd00aa10e431080890b52168c2cd80190022007c17482f30f020d241ad80010d1a19b411f80b30a2603442f6860d068d17b60008f571fce3fc476492ed1f1d144e0c889010f5e248a1a3c5a90b3619b42d1868d0c1d0ba600c8011048b503401541778af203141ca8eaa80a30eec1de8055087210fc00c801f1cb601443c0802b05e501461dd83bd00aa10e421f801f1cb618842d485a30b3619b4028817705e60d241ad80010d1a09143068fe71fe23b24350932482ef0eec1de8055087e007c72d8019005501462d4859b0cda2aa453180a902ee0bcc02886ad1d8105de76486ad1d8501560bb80550b1a022448380110032021c1de83bb003e158c5159637143e02c408680a9014742f485d90c105d2400202ac0550112028c4fb8191128e004400c8087077a008c1dd857d03b628bc0a1812d2036457c8ad82e922b105de02a8089014627dc4838191128e0d1c179878114820d541b985610fe21f740bb43478112028c4fb8347069e17b41d840558112028c4fb819100a9028e04486910a260e8c051451385e61e043d28a4082ef02240bb963f0212144a348c0890d22289234dc57d09f91a4604483890f4a1eac5208a3b0aca56cc237858d137228ac2bf8947120e5b543f187ef1fed18861de83bb093610e2308c7170efd183e4b08aa914f219ec06291a48c1b183452b86571311) (q (ReplayFast.packedGroup 6 0x2804af7850b140d0bf618485ab0b3a068c0c98ef301f219c4317822480c35afc030810b2172029c054894912e60644acc89f90f5e294a030c06104a315942ce800f0dfe136412884db0a720f6c0e7c49b0b190186b5f81a50342018405380a912e60dfc11e40618b3a003c1ef810b2d7e0dac3a181a3034242cc85a8173217623243f385c70fbe0bf41fd84df00f6058485b863300c243042f3936f00923ddc0e744dfad7e137c197819289bf042c80081552162061c84b80e105b90bf6085800f002e021c80080811286289c0c88327097e27cc4d089d885bb042c85b42d98c5e2352128c5ab0b3a03fc48b837f0ce1092e09196ae836306c412583090346069c16c873105fe57bc128893885b30c244d8818b06f20b5a128c1b104960c241a0838304a21f8c3f782fd0346137c09196c08497270c12582d884a323d40d883090f0206940d382dd06be09444d9839705fb062c4d842dd83620c2417e4251a99e26ea0d8c2510362270c16cc2d90dfe142c4df41b184a2003c01082d903621bfc08e41b18aca09544df825111ea04340d882dd06fe0ba600781a503420074b1042dd91ea04343c0800f003a259c0c980af014e0eb41bc8e9b267d0b6607c819284a3159400780210496045c12889bf04ab1bfc9904251832226cc47a96410fba21441c48ec70f5e259cacc89cc8497270c2b2857f032226cc2c6824b0a1e26da125c49b0f5e27320d8c1a3237a06848db8f110aca092c9b2800f032e26fc3c085ab0b3a00742858517138626dc2be858d09360f7c338844d239a085c2a585c703621fec9f293ff239e13bc215877c8497003c01081a106c20dfc1bc896711ea26cc08b8197137e0434b2091b70fba2144125878f23a6087c1c483aa84970084007811711ea065c4df810d23ae15943bf850b0a2e12fc4e189b7239a15f4218858c832f159448b86ff09b61dfc26c816329c9062e17e89f1032e092c4d9818b267e1e04155418b84aa065c4f8824b136623d41288021001e045c1d08993070a0d9c0b281a30312062c16c89bf021a59048de91ad22961f8c16e8c5c85b303fc155c7a513a109560c9824b93e2065c47a82510042003c08b82fd034a005c0d3824b06be0e6c0a08939025646b408689bf01fe23544e8862f0f422732125c24b0f020b62125c0170042050449c812b1e61065e1288021001e27c408b82fd032e095447e824b267e1e0449587a3123206449c48b6d11ce23c40618ee884970a140d18017004206841c1839b0732050447388f102ce04acadb91ad241a480c3f882ab0f7a092c9084255832e0944010800f13e2045c1c28363050a003c0d0801d0f5e1e943d8891f12562464acc80ff0aca02dc475890f0f2a04443728f0f236e42e4159821b0fa9065e0858021001e27c408b8251034a0bf40d38f1306be0e0c0d191bd034246dc1b58165050a16942d781970d060ba44c0962b0f461f8c3f387ef108620bcadb82b30dca09544a789552c021d043bc4255834609548de468384a2008400789f1022e042c0d091b7034646f40d282fd034e3c4c1af819707060dac0b2828501fe20ac37287950a9a15947a787e30fde235c41a88432b6e1a0c12ac39b0742062c4cb825522951a0e1c181a3237a005c0108141127e25548d683990ade0b7c341893690570dac0858285056620c44158a010fde0e6cadb894e85d3005c0108a1707360504174895c832f0e0c1b5810b050a06940d087a50f62065c3f1882b109e3d3c0b98f470756153404d86e5043a1e5411e898e832f1e941d1838306d6042c0b282850fde210cadb89f70fce1f7441788511e8e0eac372824b140a1e542b281970742269a502c95d074226b24fbcf4f2daa157c52f80ff148d094601089f105fa005c128814105ae0e6c99f878105ae0c3416cc9d103221e8c4e442d7861a0c444d942518042003c4f8811705fa068c0d281a702ba0b5c1af8383061a0c444d983990736264c49c812b0af656dc8d487f705b2237c8d582510f390b5e78482d71e090bf60078017004205b44f8811705fa05044fb8a05127204ac797815d1e052816010801702da0bf40a08a051e5e05447884a058346068450282a51e4e0b5c7a24a059e0e0b5c78149f78042005c0b682fd0282003c4f8811711f226c40858f1102ae3c0a17ec34f02da068c00b8021034e0bf24f8c00f0042069c0d082cb05921c1c08c49ed931627a64b386e9131d27564b3810b11d50bf617e8fb105fd271e4e88315142d26e61a082fc935f2494053898a93530a145b449a186163dda242c4852b21266e8c096712cde409407390a690cb09ac432826493331b9432296229323151c836498d8b62241c2f98438931309acb50846292f3004c00480b092eb1564408405580aa32aa4b8c57109120f8c23d43a5874a46ac27391c683a3111c24387db10e61f3c078845b08ea01ec1e181d092df172c9b54961ac1e00349f04947814e59cc19b492f89b23aec26a465d8aca15f42c689170dfe5804261959500961972494c37d0f291a5601680570d2a52da118c231046e0d7a16dc2db05ae49da491d21905b2482a008c08f00860042485c37f133e51b49b286630b61241e31c85fd0b612406316877491cb18bc36548d9818a111c24389a0879f15f41e748c58c76024c226401180224c8a460c0112c2d11860088460917f) (ReplayFast.packedGroup 6 0x4552098c397073226544c981670736005c0108141025604c43f896ae82630e5c1cc8995061a0a141b48383105a1ef47b583ad2421047e70b898a816f00ac1cc839707360e0c05b811f131e27444ae89ef0b2226b208fc7a3026201840158399072e0e6c1c1898312aa27944d38591139102de098806100560e641cb839b07063d6405b898313ca269c4e48919157e29f45268285040e0da43f5956e816f04c4007801d005602dc7ac8399072e0e6c1c182870042003c08f856f045624e44c98f85137508ae1b4822b1292253c49e893711ce55bc14282072c9508ae1b481670456243c4d189df148e081c468422b82ce0da40d0822b132a276c47c82072ade02b408987e3054242ca115c16706d20684142859111e22674b6a8113015a1f8c859822b216d0a1e01583990736259c498896312f623acb2396d482631b9409880f9050e262c3d48982850f04c4015839707320e6c1c18287139e25644f589ab0b23059c1428dff0fe248e2143c6e501f20d043d486e513921bac4498a7c826300ac4f69615026224fc3d087a7155504c61cd839707320e0c0988591136e1b942d585a50b3a16bc46084c3050e27444ae89ef135a2a4c1b481670af6081ca09868714e90a1e2d785a50e720a1c32b805b0c1e27ac3928a8e826326dc2b181308b23164424d8131923e1e8c09845918b5e169439c8591050e195c02d860f13d61c9454787a305da247a307c6e90e3e26c2143c2871375164655589d112ba27bc4d6836902ce15ec142871f040e212c4708c0f0f3904c63d48aaa805716444a1802b137e003c00e882b015e04c4322892b0c1e1e7c4e7460f8342271c05396230c1e3a8a4e3c79f124924ae3c089d11256270e053810b1d39164601587810b2226fe197802b130f0d241d8494380560d24b1347b7865223522c8c98f0f3e262a015c00f034a005c0d3801d00560de44a1835e866f10cc26d402b866e069400b81a7075e00aa19bc9bf066e270c4c3898f06ea16444c580610f6e260a2c8c3750b3a16bc3a189e90e2216424e1c8d506ea16742d7862f0e22262c4f6859186ea259c41589d5062e475a19bc337137d0a1e3748a5880570d7c143802a866f0dd44e1807b0b220a1c4e3806111aa18bc31989d712562a7c5538a3d014e0cdc24a827d2c85275e2d585a50b3a16bc3268a970a3628c24e6c9ef0c9a279a4e3c59d0b5e068438889c713ae276410f89cd21c5276632281a1139a5a7a4ebc1a10446088492189cd8f121d7455549c7938e088c110924e938f43bc10f910a9387271c4dfc1a5034e25cc1af49b7936e2aac4e886eb151526de4db89bf0dce273a4dbc6e90dda2a122c8c04f267e16444e3498181ca4ee22c8c591075e23522c8c1f7130226dc1ba81a10b2203ac123821d0b3a003c01085af04a2045c4ea8711135e27a48f7459183ee003c00e80af0b56167400b80210342021c08b83fb0c6210d4337912321da445c2c890c29303003c00b83af130223524dbc9b71386271e1d795d293870ebc2d5859d0cde003c00b874711a926de007801d015e0dd42ce85af220e0ebc94482510e2226bc3ae92b0930310dc0434973801e005c00e8943815e00aa49fc9cd15461ba4553491f953627243748a9e92270cbca5842e986ee0ba2183c7a5060d240e49587a1123d0bf617e8a1691eb09ec13f89869057003c010811689df0314a6842d78e4a4f5a157c17d0325018603082ab865e09460d1800f002e068415788d48363126c9594197a35a056c81f4061832e0aac128806103620b5c2b1857d0f4a13ba16bc7a5151506c6155857d04a2018450b8a010ac616340d882d705fa169400b849b27290b5e2be801700425654b7683ce83630aac1288a01095a158c0308a1706da003c01081b1022e23f44eb84d902160b5c14286e52d8e58aa3eac72513511a0e37282b28557094403081930afe0aac50b8a8b0ac613be2c681a3001e005c0d087af154e126c31784df810e07f2183c7af154d0aae15587a511f90aae12887a51402158c0c9857f0b1a0aac17ec7a1141d0aae50385a5001e005c00e849b016227e44fe937313e6021c05480812dc10946030819304a20aac0d887a50a162a4a155c061032609443d28061032609444e889c7125627bc1b5855b2c820e143f487dd10e6214428b83ab147a09fc553862f09361b3453a8a5f0c8a02a47f24251936623f450b850b140e06c44eb82d7050a26020d8c1a3034e0e7c09f8731060d065e03082ab1365062e2b1858c81a303440c591e3082a47620c5c4030812476a068d03320620ff481a40618362003c010811700c205f4128819701a2042c3c081a5034e5afc17e8e9b03260de41af8397075a062c4ef42fd8152291a068c36b02265afc0be85650f0258fc28b850b0fc61fbc0c983791de6137c2be858d09de05f400b801d01a20bf451044ef8b5616740d281a109363c5a17ec1a5034e0bf226fc17d034a005c0d3801d01a2299c17ec0c51fee3b5cb3f419780c205f42b285ab0b3a06940d096bf032e243c28b850b1206244c2be858d0326126c1bc8f171de5065e7ac819280c30084007811700c2239c128890f0aca15fc0c888fd0b1a145c481849b0f5e247a030c021001e045c0d88061032e5afc0d281a103260bf41bc823c832f06c4010800f022e0c240cb819105ae0c240d3831513ae))) (q (ReplayFast.packedGroup 6 0x194c0618279266923360d9960291830ddc64248bf9e9e584c4d448b3876e0ee44084897861a0c4467e489380e64952446c5650f31218e59487a11659009eb28802690472d6c69b8e410dda395a407c7730bea0bd4a4841198086027408c480d84c2023ca3a480b8d8a4d423dac20704e65a223cbc4e909ca486a395d32f1a0d026610880988b631eb43d08df28b5f486c272921e855b0ab4085811116650ab657d810d1a0506be15681ae8b571b443a4952c835f4ff40d740cd8ba218ec07d400f801e03322d2c00f0f69004600780108b3b003c48344d1801e2632265c00f121511ae007846a88c7003c8a14461801e11821e0c00f117d04ee007813a869f003c4594321801e0c82174c00f08c50b6e00784d085a3003c26542ab801e218a150c00f1045069e007880e834b003c39541a3801e20320d0c00f101504c6007888c8243003c09040fb801e16c2012c00f004902bea4f879480c3111c1a740218d0e0f0200ec15102ba484200bc15102b640f2007c017034a00840d380af001e01840988f4d03464ccc38393e6801f003c00e82ab015f005c1748017015e0b440d080fa838f0df438a40af912602bc50b41a18746071c15081a105b50a862d585a50b3a16bc1508a0b0f5e2a5a138c0ad04e23c8200ec01d0f2d224e057879f1425073e2b181ce910f0e84179401d8f620072429c1b71f19212e36586390d99033606680cb004a04ec77a482b8c5e2026100803f03f51ede14995ce829317cc0a447b58ace1bfc48b86650cbe1e543ba83430c2e3d4c2d847478c525b5a390c55d088e14b2380c09311751bde2bf8192873f12b4aff4147801a00240a34027804e440a190c321073d0b2e24582ca8463000411844718ab611c20bdc55f02f51ac60b693288a8f10342a3435d88260d721e5c5e107950bb62b182ec84ab159c12a468f86ee4e22044c3970111130e2b184c28cdf010c38c42fd869a0bf2307c42d2a2916460008f4a86730dbc19c44d18f0253da265c1c1110d0bae1ce82ea884f0de4aa4439f873a1bda1c1c6b325590e061b1885286e30c4c390429b866a0a6a1a7c57129010c7e1b88fb6860f0e346e442fd86b6225a168c37f05a10bce3c08c7485bb15dc02a42db860e0bf216cc30b050a3d1a168c6692cb500ae1bf82f2801f00ac00742cb84e6031c466400f801e0662150c7b10f5a283a143c36b195503ee07d8a128457440c3589106801f08ac0d0802b1426003c07d402bad7e00aa13ac5650b1908ae115800fab320684007425189725592115c1a1038d086ea7894ce834356cc030402b834a06841bc823d0055071e3d587af1545068e0d381a106f60b22098c32d00c1047eae5858c819f0594427885110861f7410d9684815f1eac3d28aaa802f005c015800f065a01840cc401d8f46285a007c017001e02bc00e83090f56033a087c0a702e5033e084898b13d60d940e388510fba26bc0b98924803b02bc00b801d001e0c240d381a1019e0df4168870b021e262c4f58a85038e21443ee96411249043e3d580ae819f02bc06787ab1555033e00b8309001e02bc067898b13d6071c42887dd1f922492067c7b5015d02de21d81f7087102be00b801d001e00ac509896b015e282c28c85110a3e280450389f3016e5804372870b13f2285c05586572c4623f205bc4ad0ac616940d185af03420b1426a84270e720f3a057c7a914250076007801700560cc2007c01700560c7c0678a13005626cc4b589730346003c0d28021034e068400e80af11fa064c08b80a70216270c1cf90b3216e0d7c10f80b704e60e0486189970f1e099c86386bf0eb24302067c7ab002e0c7c4c5827b139e003c010801d015e26bc492811705b9005e12888d50056033c00b8a1313e618c407dc7a7141d005e06782512ba6235401581a30342005c1888319146e18c421a842f086e2a8c05b811f01f6043c93a411fa52a043e2468a6e81f7502c8b7810f091a202412392911102142c477401784a2033cae988d50056068c00780170342021c07d8631086a10bc21b8aa3016e047a07dd5d311aa00ac0d1800f002e06840438631086a10bc05b92812506490c93885c70be2019428c851124d203ea08fd2812506490c93895f12509033eae9800f002e535205bc8f5141e09f44b5402b855602dc19485af00560e5c2d28739019e0e6c0d1811f026208ac13a8923242109d616f82db24e108ae94682db243104c600b80210281047e05b800f002e1edcae9874700560d0405b81a703420b2c164859d0b5e047c38784d10996574c03d8109019e0e641cd838306a20d3c2d5801d089a152c2b58131120604ac88496c506262aaa098c93104e624da08fc0b7034200ac1a081a705920b2c00780210e160462067c0b700560e5c1a081a703420ca416580cf023e1c2c4ef851913d5047e4f5879f13dd033e0158341016e069c0d0839712d20ca41658399132a16ac2d2859d019e1c0434789e7139a19bc13a40cf865e0b6205bc02b0736033c1cc8937126202dc49c83970042005c0a0827307360e5c49e830d03460eb493885a511aa484494582df251a1db4a4840cf816e00ac1cc80cf0262258a067c2ab004200ac1cb8017073605041cc801d019e0e0c2d285af0e72047c4b489eb136209cc0618317075a45ea08fc1a3018608ac139811f12cd08ae8bc918905be) (q (ReplayFast.packedGroup 6 0x24443d887a311fe3d64496447d8f6211f2408c51514051426837919101c24a42240ca090a12280a23ec7ad14210a2e2bb8a6a849715b423a4185830a12ec23e824b05161202068c10b01a106160c2847d0496243a0c2c185108e11f412588e910220a2c51448e988fa092c4858a3890233d6412581911022158451f895f072a23f2408c16508fa092c40889530a1e2512408c47d07720edc2bd88110fe20e547fb8e9f14d1061623e81851412092c28789f4908f144423e824b145a1d0c485447d830a092c23e89f513f6123c23e818513f623fc0c288470aee27fa423c55f076511f647d857d049611f423f858d0a9a15940c88847091e251451f857b072a0dcc47c4847891e241223ec8fb032211f21d9c3b307720edc262c1650152211a23ec47d11ea0ecc1dc83b7098a0594054845b10de21d442287ed0af639ac4af447d9de61914478847d098b13141ca88e891f7092c50e88fb095a145c52448fb8322252c47d812b13ba048c2be850109fe1804398873314b61e9c3cf8a5514c2068477948fb8322252c1258a1d0a2e147c5248a5b1eb223ec47ac8f5125a157c53041858f56061248ac57d28b1243e48a850f1209243637982a091fb243c2448a76830b061452d81850496287447e8a4b0a2e1e945248a61120f158c25695b30cba1bfc49748fd830a092c2878a1c91ef0fc41f9859500120f6a476c3db09851f3603b93948903142c516428b8a2e143c53d418585161f3448388fd04961eac4598a3912b629c424081849167158c2c685390dfe245cb71955f09b11f3647e856327ed0a2e48388fd08fe22ccacc88890f560e241d9828b124e23b447b8917062a02ac3228ec72b7211720c2c389030a1f34474c8e9121923c62bd88f0830b25145118389018a121c0c2490f92be23a453b490b8a1e147c54849098c020b4a459c24b0f5e22cc519490784961e9451f87cd1259240e1ec83d7001245c247ec3a3049623f428b8905051611fc27685650f4a28fa47ec24b14521f3448848e9818a0612459c9210f9b123c14546f782fa536222cc75500160f6a1dac367062a1f947a7424b8496126c22c83b508fe29541458920870304bc1c044598f5e0ed2125c24b0dee23a422c86f70f9a24b237bc459076a0e8c12586f712be159427646f78afe09d42bf84590b1a158c530890f151913b637b858c88b31e941dac45904960ed445984ed0322257a276c4ed0322092c47e89510ac616342b0816507720edc2b588450fc658b44a548fd849615840b283b9076e3b643f1884511e315dc4a648b3876a28644ff88ff0aee0ecc1dc83b702ca1584422886f13f6121c054845a876b11641da824b12821f362bf8274876b092c1d98ef3032219144a683b52b3224cc4a580ab090e117443a87ed1e4223a21dac191049625344ab848d0322092c4ab8565076a0edc2bb867b08e621e43ee87a712b6509c7ac893b12a25b544744459849611fc24d84590f9a3bcc3228191129625342bb84ed08fb059423e47cd876a0edc4fd89ff142215dc33d847310f21f342af88fe8f9b22cc0b288fe88b30ecc1da83b70f9a28644fd89ff08b228423e6c3b9076a0edc3e688f114c229542bb867b121211cc0b285612a9923c60c883b3076a0edc4af895708b31574325867b0aee1164a1484728f9b29dc3d08a6c89db092c262c19111d10a2e1d983b7299e157c1454185876a0edc2bc93870309092e262857b076a0edc125847f120e290a125c24b0aca13142c6857d09da142c52544ed849615942c6857d098a0e545218ff70fe61f345258a4909da3d642888a5a89db15ec1dc83b5149627ec524812d0a221ebc2768a5b14aa1c6c2d244c584961594262849b0b1a15f447880c514d215ec1ca812d1216157c48648f18af6059c1aa87f10fea22cc3e7855f121a0ed41db848708e913162bd83b5076e23f44788903098923c606284c5898a29b2423d46108b513162bd824b0aca059c1d983b9076e1ebc3d389ff14e203e4a138f590dca26f453281110aae131223ec3b9076e157c0549462849711f4125847f0af6211a125c24b08fa059c1dc83b70af6247c09688f114f625d43f88355018a29a2478c24b123e04ac09689e30af611f40b385630b1a29a447889a5122a14fc29e83b9076e158442287e31e9e2714525932b1e4225fa48fc47d0af60e5447a890a91f70e542bd890a849715f42c6854d0a620bb423e824b0af6059c47d879f150d23ee1dc83b7108a1f8c76c8519124d092e2be847d02ce0ee41db857b108a14b43f187f927a223ec398824b0a0123ee47d8ed913c1242e0b383b9076e14b43fc818288fb11f454a857d121616341768a8d14c2243c49649198af61e72487c10d0a9a0ecc1db80a92c5e1fa4439845b090e29da485c3b5076e11fc53b8579120f0314481c47510fa1fe41aa447d825a15d41dc83b5076e0e5474f87f50fe61f3c3e684ed0f3629dc062847c91fb23f4243848d14a923f6521849314d923e60b383b9076e14b43fc87ed030a037c0bc4847908e23d62b0855d1211211e0b383b9076e14b442387ed0f9e23d4521962d121923d61da83b7018a11d2478c3b70af203241da88b90fea1f3c343847c91d71604aca48e791ce031c0618be691cf33240628b9291c3371c3d88dc70f461ea46e748d584160d0c149823f267a011401248d18152) (ReplayFast.packedGroup 6 0x42ca9c496b814e542a4a7c96b129e25f43d58e4c929f25ac19081990aca56cc4be8e0f1c5234bc5b180a9299e157c3f488731fca19149b2837f129e0e241da497d8f5e25aa4bdc37f01fd25d61c495b31a222d0c1b383b502160c542ad83ab1c0a214437f87dd2b4a0e440b94973818a15e4b3a867b22d125ae6e08da303320c845938dad12d61e9c6e1496d894e518a4b5c55f01521594ad98cf9050e1fa44398fe50c8a193c9b2837f187107a60f4826880ab031c02a496986ce0d8c5814967818e258e1b5805492bf02ac32782288dbb1b7408284b892bb19ac33180fa92b31ec43d68dc092a3180c3a0494f92a2253a48fc91f12b1256eac38d7c92b3302c13b8c3892a309ec13e8dc0929f30e413f8c6c927b0dac0bc493192f2501a424c1cd281d1f163e28848918359245b2408b9262022a2aace110e3e358a23cd6472c590e461c880ab01522b5a1c8cc51014e2d0a190c4790aaa384c1c88dc5064209fc72787ab1ca218bc13f8e4f16ce38b4a6780a90abe111c24385770fc61fa443b88731fca116c32286c70d9a19e424d847307fe37ba190c47907223714709855511822d9c1b394cf0152157c3f487dd0fb6214449d8def07121ebc3d583b50756393c7288d3306120c4424d862d2cca36044258320918311e41c88dc51c2633645b394cf01521fa43ed894e872311e47098951127a2fec5b380a90abe0e4466c88c118e257ac3f187ef0eee56dc6c048c1872a1a3c7168c9506d623024abd4291fc90e461c880c304e631c41bb829f1b0204ac0bf87f10fba05d47a781091a660ca44a9c1b30c19254623c8e13127a2fec5b380a91c5a24ae24380c51255253eb228e2c8f931e0c9dd4185830a1f22424c185109121860c288608b2706142c947bf830a1efa3e2c1850f89248eaea8ff288f31e9423c49218152248223cc4791245246e0e98ecf1d064efc10048d5aa2e050a466c323053e0d0c767447991aa246c2aa847911aa2334b1687e30fde06444a9879f17f12336466891b8f3e3842466d62d0fc61fbc43b819112362544466894e923758b43f48817063e246a466c2571199246e3cf8cd691ab155423c856111aa0b8c48d81911a222f6c7a787e30fde59d46fe491b8aaa11e446a962d0fc606443f7891b12a71ddcadb96751ad9246eb1687e910e6246c5c08ff317c9246e1718ba12c5a1fa443980a90ac20ddc347820b12aa0c245d88285162e06a411f8be50c8a3f9246ac56111aa32e40c88bdb01860d543f887dd1e9e3b64b15891b1a22381408483770daa0cac383959291ab58b43f187ef032223544a9495586ee0ac24a9d62d0fc621dc4a8cb911b0e2f924a7d239181525362bc80c500a9252e085810d1a4911e623c8554929315643768d8488f32d0c5a78487088e064455e8579018a1e7cb3a8b650fe21fd43f988710f9e20e47f98d8708f22b5c577879b06ee0b8c1588b03060e2c524a2c20704e608a249ec1910aa9248e2aa8923127a368a4a0c3a1031d24f659381932c5a1fa443987db0fda02a42b08165127a328c3cf8dc3128230e47f98dac92830e841058dad0aee121c2238fe50e42116c32284a7128236544a1c49b016525061e18081078a03c46da80bb0ac6099413584d50bfe24fe34483c0863f09cc103831e927b58b43f188771b0e36b249dc0811c3124e61c6812b126f0434b624933a62e39aa498c0c3018a3312496c3552ab203c2495d33506a9249e21c89258c024132491c7a11b81248606180f30fae1f643f788712b02194a2aac9211c9615543d28dbe92431e8c2aa87b11b8915562aa808c92373f24b168c5092231b2c345904c8aab1e8c2aa48c1865234ca2aac91b11822d9c2aa89111a6657dc3f48873102224841bb820b0d1e0ac471683091b020a1458b81a9047e08f4322809b1eb6384a490c9110a3637bc317832f12264d6c9fa82250c06074c3a0491185c62042460c19510220e6c4608910923f09ecacf491b8f5a393a488cb6719b231c41658e2c91ab48e4b3a8cc4919b48e4adb8c9291731eb43d18e4e908f04ac6bf48118f521e8c72847bd97f21c7c5d8467f855623522c3c7f10fe61ef441c8e52819315e406444818c5e23343be447d8c5e56cc0e9832703f6089441592530cca070a064c67f019222e49c2848488c315bc24183b9888e22e406486872b190ede69c93d087670a84135428b8bae0f5a0c2c847051615540c283b70ade296c2c383b2876f1ea4145425586f211820edc70703b506161dc828b04aa1e8c1db87ed108e0a2cafb89d306560edc3f6828b108e57dc4e98375030a58221dcc47d0fda0ede423828b0aaa05941dc83b70ade14b223ec2551eb2211c145847d0f5a2a045248f2112fa555c14389c088fb145414542559222211c145855502ca0ee41db856f0f4611f44228a190fc6095424088470ace144c4fd8f2112d90956423828b0aaa0edc1dc8165108a1f8c4088847051615544448255136a0424b49481190220a2a488c7b10515243e48b85a50cca197c485c72d0e5203ea482c211027523d6322891685170614423828b0abe293a145c3b70772211c0b2828b108a1f8c4238185265e23d2145c185051523fe16d854b11fb18ec9b248fb850a0c3c70348f98cd61e6247acf4f1395211e4238185123523c62c081a3031d23a6107820d2ac9211e28e89270a2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c442c850080ab4c1401d837701a627c42c1963b020618c4b188553073616040c781230512161428e8a290f4634fc1538ce516e6387c1b5879b00a9040e982858306ee58ec1cd8581031e0a2434c83b11432034c1d182170916127436586c90c4a07cc30d81f727e61984334824713ae03ec4cd8783118a51cc2b48509097611a410487ff2cf60204414908b204a094c140403ba60a160c4f883772c7600ec05d87ad0ade1ea471a8d3b19c2386c5b780538d0e258a01dd3050b060ddcb1d829f073623c425089f101a6014c2c08a19031e04f401d8a27095a083c04287c1022e1ae449784db0a6a10a4081420f873616040c78377053e0ec44cd866f041e00040f98239045e24ec503869f0f261d943d18e58841f266c25684bb07f616040c7813d042e091c1048509008e1f0435c892f0a6a20fc081403ba60a0e6c2c0818f027a0ddc47889f10762286434b89c5010e002c01d8a050b7a27e4107844d2b7e12b42b3854a8d2f4c141cd858306ee12844f8899b2b7e28942568a190f0227a22b6c9d5199603145ca42338ada5642069c233260a03541bb839b053e20141d8816d01a627c44c18d832a8e520cb08869693070ddc14f8a2a8f6f189407d40538f52014a119c2330be63efc34b820f260a0ddc11f858303e65822119d30506ee0a7c4f8930506ee160cb04898301ae27143348a2b145a065498283770b0658244e2963b143227c42c0839b11e2063c09e89f904661eda4fcc1f106ee08f43e080851449260e982858306ee582450c8d83032a0ddc2c0839b11e2063caa3813d13f200040da8982945b183c2fe89de94574d1c2fd946694531e8c71c4a278f521eb433f4a258a3601e628e80789447083ca194a21872e1f2250fd18320ba036c882467f8a2a3912153cce516e6363469f838b117d077e15396ea82e3077c33f817106bd0c0e0f08302943b0e641058377052e4d3450dc01f029a331a4dac20b06ee26d250cc04f0062285e3228f2a8cff0a540f0867e942b1bac5fa42c1895a0b02509c5c92dbd263e3d4898e9423462c06e9112941f0254aef4a0b8b324d3a4f4c567118b16044f4854b001601144629597089928268c5928501c241a2503d2a1210e03848cd4a05836a5832181c7350605280e0d983bb266527f625689ff13fa021a35cc6b92a8928069e494e10f3127fe020803d09ad27f6034806d2b2927a62c089e90a95040e2c081370f82040a4fdc5310a5e2694ab384fe8207040c3dbc54309f904e609c87b6937b08044de81f893f307f4b7a937e938b07c44e28240813b511c4bc809c93ef106410449b5a6c226d411f48f18036003406988f093eb083422649f380e214024f8d30506ee276e2c189db2c1116c62c185b10f4637da04ec09d028127be21c844113db0104b3c49eb8f46391a038d3f309f9019e0388067040127a62c0818f027a021c47880931335279eabb815f02ba40b2357c5952a511a962a285428d3f507434f92fd0d4a4c0a34fc69f0d5e4bfa4f2c9792971278e03392fa93c30cbc68949df8d96212c34b49dd818e2f8a4edc32f260918469fa861093b3462c0ae914c8487090c2ea823c8dc34f74b6e45438a861b841af49d789661b84a4180fa93ab031c0618be892cf1a1c4b349d3850a042c68e49d18846105c8374481865a12024e7c62f034d273609b8296939712b4a7641bf854206fa0f4c439008211020dfc20b06f608fc0df81e90d8d272636586c90c2e0aaa4e3c7052d49271601d9410938718042fa8440938312b427e807728b123f613b8af285b723f416d49bf825209024cbc37f0a6212cc3ca899726c926f62e78634910f082c44349bb8e2e1dd24dbcda701522caa4dac045281d26ce0fa824091f30dfc37e88f89363110421d85cd07bd26ae06180c51985225e31f8b6a86330c6444b89ab1a95262e4c58bf2893307fca89843e80a712640294319912e0c624d7c1b3263926b666680c5172d0c6618c831519dd26ae18b8ce6934f269c67e8dcf0dda36ea4d3d43d19fe1b9c67b49a58a6247ea44bc313112d103e3e082f286bb57a41ae840f25a9268e963803d087d189e30e862701f5125625985008917125424584911ba10fbe9c0954f26a507761f781dd0c0d267600d84b52ac9265e3358714932b01b4a534993841608f24c7c48b092238024c6c2ab0ecd262e37686e71749260e3e0835e92ff08f412085c92ac525d6039802492d30dac64a494f8b4e167c39b41bd837a1f24150826692770eb41949544923f0054004811c90ab1c6c1db447d8f5a38ea16cc7a90f5a393215bc193064206644a788552b32247c1c88565056e09ec6288ad718b6533c2af87ab0fd21f9c6378873105e56cc23e8fe5183a30a4322810b0f221b9416c42b7ab32247c1c885651b4630e45938dad06de157c79087e90fce21cc4178fe50c8a087c3c893650dca0df467c810b056e0c5c1868dc308fa351a42ac1990afe0c844a79599016a260c19085650b1a0c84acc856508fe126c49d896910aa25fa4b4c391016a0c841be888926ca574436290ff220a105c3b28dec9277566424d847f2b6625d442ac39110aa533c2af87e90fb603dc1c48081076a341242ac96916062cd418a838910aa24ea4c1c3911b4630e45938dad1e42121c3f487db1276365424d910292ff1eac70841538072171c0a9497d862a) (ReplayFast.packedGroup 6 0x74441d824b08c20b92125c12302aa23ac07883e10fae21dc12543b38742146c28a8b3d16c232149ad832f068a1ca43a383b284670ef417187d50f4615442c18f210fc621dc28d85c3017614747b782330c8a19e436387eb0d91147679087e90fb602b428e815501e1170e2a8856f1e42146c3f1883510ee235c28a8165077a0b8c3ea87a30b020e842c19669024614742238f6f108a191425386970c5a1b1c33c847307c2170c27e8d7b1a5a1c6c1c789a88b871b1c344868b0cf215bc2e1838f0f3a0f047454697893a593a2e1c7d51aba18b4afe8913127e1b1a28ecd751bc6348c1c788bf08c31c6c9ad43bd8f521e8c2b780030b02154471c83bd0d2e111c7b78f210a2a19143f187e91c92235c43b84ad144a18c40e886c7017619e414484731b1a0f841c7960b09f902e600193a100420e842b787a30f5202e435c846f0a3902e6001855118c62b7c63e844702ca02a43ea82e308c214546178c230fc61fa43f3810b06d60c34142884510e620bc1598b170a3602e42e186d30dde1f1c477480b894e2112161c13f05851fae316849c88c358b423046b98f0216040b685670d72573432f899c8fab0c9415883432bdd1f161ba832927111f0634596988f274e5caa347278f521eb463c47059706195c5ff469f83a607fa30cc39d27f5168e0558aca8aa71a2c30c410383a651fc74140018002040a230cf4f1e42308a1dec7a916e500ee3d4803a848704ac1c6835c837b082c4c99691048600040de40538f521eb45b7403b8f5a3962010c021260a160c01d80530f46166c66040538076014c230930480a7008402987a30f5a338a029c02100764c143d180031826160c57b8f210fce20bcace85a3122619a41ba86e5193615a4644403b804200ec3d48cbe80770084982803b0f52000c6088af506f23c8428a87e719a220bc4448567190e1e54372829f0ad2326201dc7a900a5008601093050aa600ea1cdc64f2af90b2e79080ad2ce5022609196c480434c1401084610077000c01d87a918ae2d241658e008043000c01d83930f521e8c9828e1f18b2081c0448d6b00422f841cd83bd0daa345a1dec00318b20da41428b4b04b705943f595ea80431e8c01d800318b209cc0108e028113081c1c98731064a02245f095ef16960a0c0b295eb06de1faa044c397040e09cc1c981672472030c3fa8ced103e0da412d8d17038a02220cac3970e621c1201dd3050076000c0ca837927420ef42519304877b1ea43d68c7916de19fc13982070ace57741de419580060e4c3d487ad0f46396463d82070a3637dc9ad89130e622dc46c581651e420dbc28a87e3108627ac14287071a7900ee01d9305032a11861bc89da832b065401d93050f4615bc001869f07361b542308731027e1c1619287268d3f2d5c3da8ade88c30e4c0b28461040e3c841b787b50fc635d4aba8d2288c3318c4b38c22832b00ec98287a3000606545628beb05962e1a0cac39302ce11846318b57040e3c841b787e30fde210cadb96af050635d409183970e620c94180403b8f5200ec3d193050b0606541cd88f10d3e1ae428a8e250f6a319a35cc3790f0216041cd816d095a22242b393650f2a152c32f844d012a025c14495448d3f38e43da8c7c8d2f02ac0548adc8cdb1a5c70145538cda154a2a7c553121e153a334c7310cd11a5e7ac8dfa8cdb3d642a74669864a3e6a28ec51d0a2a319a320c0ab2c3117b62f6844c8c3b192c3278b868c33186436545ff815202ac56345ed8c820d7a2decb530d0e2bca2ddc67b171916c60258a008b0b12b44cb448384fa257a119c483046515a61b589d28a87172440543c9871e0f22295c42929dd14261058e8289a31db44b740cf86de033a245c63909a10f2609787d4878f0e844c443bd86de251a024c41700910d7608596c4854f3c8461a423987920f1c3e2422f821a33da107c67d1b5d08266d2827d18650796148870501f5075602081fc82e307eca9f82008207082c0b840d3809e285cb4840a180820f7a03cc3ed0c3a007a016c377053e1e042b3854b2b9a1e5431d89f5127500ae3998820803f1cb43034005900e3b7411f40038b060654982837700761a3c194829f04160e642c180a10a86000c75789f10b0200140658187136a1984155844d0f060d7c2a5801f134900161bb868f0d3209241d18217282e14ac0f581e503da07540158f8d0d82263c1238a07000a0fec28e858f113a227c3fe8829099a0a04016905a800b1b0410596051dba0d7403c40038b061284982803b14321a3c1bb80d30006040c06580051cb607c44c941038732082c1bb93970206522c1af82f300021d9c2dd866d1326174cb5d41038d1e0ca41bb829f1439001698283770076082c14f868f0652034c4028a190732150c4f889b50206007c1af82310b7600140fe41038b021402001d30506ee00ec1cc820b000658f4502808680074c141bb803b04160a7c34780d3100a0e641f78a1913e2140c4da8edd003e0d7c17985bb000616c200fc32906ee1b7c9f78127132607949a3801e81a70ddc34794170a5617fc0f28a230d19015671a868719c100ee2c1803b0329014e3d18ce480774c142c183772c76015405d803b01a627c408186312c6215bc3d487a3145234fc6728b7300a6387a081d305007601540c3858306ee58ec14f858113e228941ab85ed077a)) (q (ReplayFast.packedGroup 6 0x74c345940f1cb6011c02181fd0d8618c4aa7823f08d603443cf88c681a333fc0688d9c918f369c16e8db088d72cb43cf8b2a847f01143d2823f0fc621dc3d58e391c3e15dc293423f918e2632022c7ab0f4a2dca000c509011e082c2358001047e011405840018c8a199c027800088d7207428481d30416023c4bc8127281e396c23581b513eb54242e481fc93e3082c629933c93d7046c4d3867723bd27a627f95270a012776afd868c93b71fdc2bd968293af1724a8449d3978a1e845e049d18f061e1407d47e586ce1f94b2044cb8aca132a4abd1e7081647d2465c9571b0d0fde03683f68dcf232c5cf86e7174d232e3748a148767232c1d98dca938b038c8bd451385a6144a4dcca0901ca03b480f498b931630024d6c7a5135926d64da87a50f42372a4dace590f5e373a4d7c7a70f563732465c27f04f631e219fc55d0fe21fd446587cf1b0a0cfc29349ad8f5634fa4d1d6e70c9a192c627499d84e630ca046c0030119265e39894b293234e4c169420f841e2642155cb6f0cf62d52000c20b073a1f24150820b073a1f249a981e100020aac11f4991994a19ec64f498f96763d6459e498d9a2e533c58549899562031c55c49838dd635ea4b7c9ad018e030c5f54967ab6230ca4b1d6751bc5251e18589469183093c460495fad6252e24acc9dd171d096e103825a9297468427291948b4701a40a142d985b2168a32cc6591139251e1b196a8927f0c347bb493b8b8630da490c3432cf908be117889f8216044459245bb913e16ec5c944d98ace13642d884d492270dacaad42db8a760b6a468c49311a1185eacc8616921f0de49c4488782da221a482c9a302390b6e29982da835f05bc4ce40af8f0602ba01ac035035d009e013824691e30d14abc45bb913e16ea2d1c5a3162123be08496c48f2755bca388792854f0a9c6cf48c5a466139c97b424f8e4a093a320c6412b862dea3a0c06f2d4d15be7f98d908a8f1d046dc42d981520b62224c36f2ce65a1217ec2a104d61f0417e43bf8c960efa1e6c56f0892151c1e642d1841626bc33082d09173075c30f8200914f16643ba47418cf636aa0dcc1b92bf1084e109826a877706e4b5a83ba8cb3229c32c45998b3216543a0489f8d0e19f45f348658b425b4242cc0a9014e306241fc6e7160120ee0fd88092a41083e343820e8b0f4f2c3be424f8e3a2c6a126c1670256161c0bf824f049a5702340c6810d0a2182415c7dd2db520a61a194c28b0720a44e885829053104420e841f20e12086843840b20f5207e02583da90234eb4b3c47eb80ee050a3eac5d12bc619d23e3c7c702ba057c81c47c7a3aa056c8354017802e46ac0aa902c8f6317ec07d47ad828e1c623d4c009022d1e8e25f88308a2b14549ca4799868626e2165c36f059501462b8805082070e543f788d706aa5abc05d81232bca54d408143b98af60ee23c9c36f2b911bee256892e8d171bec07d42eba7a20edc3f8874905d512a63a7925085d720b42b44103873a040a0a6c447029906f628189a50b3a4d920a6c5712bb501460b2956f09520142069c0d304160e641bb81bd144224c40a682eb0d16263230bcef301f21bcc0d086172b660cbc112860313c11c9e1b7820704e60b2a239c38f0aee11cc48e879d07c20adc38d84fc8df70e740e98327034a208236ac56309b1188e31186d38cce1b32364c49b267113b624d84ec8d73537ca7e46978df6068233fd5d1114a1b3216bc28505ad19ae0d09364863f48e4aae831e8b87157c32780ad1e4255a41df42f381f23bcc2e883790aca1e041cc820b0d1e034c17980af03221e4c432459b86fe19ac2e587988b074b8420c90868adf11244c845518c3e07ac9e245158bfa144e9c082688a1b157c49041af8b8a06ba251c12f025a2eaa250c49115fa04445a044918216043468740038f62143400142d9814e309a001c2d90006160c6d187a90f4638442cd8e1288fb0c541b183aa85b31ec4001849105b21244001850d11710b66286851512b20b647ac847c854f0a9c591449189224e8498284a30941124600185130aa214343d4849118de2d941bc8f210fce14544178e3d0ace222414f87951a6235fc37285688aa31434408454f868a0ec2289c9f10a25147609788be8a37142c6dd45138942000c28985672b351286001850d064112463d48dc2877b1c1c3bf43b384fa30f2151c31d2a45092e1998caa8433252c581811116b102e64828fcc80a70c9c0e9882b001e3a0c48282a2807734a47ac8d3a8043245c2d286650cbe0692001d305000600ec01087ad0f4638747ac85151c110086001803b0f521eb470d40038042014c171839900761e8c9d087d50a9e000c23780b5169631646b58d1706de029c1c7830d050a096c58b832f043243f2029c03b0f461ea470f93a10d721454705403b89224c14010803b199e00ec05c858300424e842508003271e02ac33983a1016a44cc327865705860cbc36a8d8b22260c3469e403b8172000c3d187a90f5a00ec3938e350cfe014c2b38e2f1edd02e605c9304846718bc197877e817302e49d0802107421ea411986b908de0de41d8824b0a2a2d7a125c3791e4214543f38e25105e3dbc32296c9053e0ca43728d790ad234aa119c7a30ade15441de87d505c608cc5ab8b1d161602ac223838f061a0a141d980bb0a36145459e8b610c5a) (q (ReplayFast.packedGroup 6 0x12b42be85652b9a1e042a580cd0e6a0f3c1f6849e86030c8c18047e18aca24a21c0c7072c010cfe65882771b31093e196877c836f57444df418d98da06345c1824f036e30ec3d28c7b07021bfc19394b1067d0e062858c64836f06440db424f80c206dc0c68b83049e064461d424f98da0e043f18835185a1c941c281b7025e26a412781f8870330b41c28367036e31b44148c7b2b6607e4392812f0622042c4d4838102e620f407387e102c120a6b168c54867f143c623418d905230ec0c6833f03f120a61ca81b7031a07e4ad98c7b065631b409680610aea05f4b6284e30212319432ec1db0e0e0514167877f03ea065a19fc1b7049f56cc3d28c7a831b01841ca8c5f12d23152030c18d00c22abc2bf833f0ac616341278ad7112e126c2878ace867f0184557818d03222b342bf87a50cba2b7a127c33f15be093c0c68061155e0644566857f0cbb09d4414818d15aa126c28b8ace849f0cfc56f8061155e06340c88acd095a19740c6856500c22abc0c88acd049e0a6449786ff118d19760c6865d118f1eac56e433f831a018455781910f4a2b32127c33f159a1eac0c68add067e2b3456495b3049d225e19f882915990cfe0308aaf03220632030c33f159a018456d8ad312e62b4219fc7af067e2b6a414c7af15b50cfe03082ae849f1e9456f406182fa0cfc127833f15ae15d456982a9018a1fd43e78ad1031a01842938acf0cf206c2127c193155e2b5c56e8829112e15d41bc8889053e2b24565824f076d20a60c6882915aa231c19fc33f158e2b4491c87f50f9e361c56948c78a162b5a19fc33f031a15f42bd839502fa11fc24d8ad3159e2b440628ff7088e1fd43e7852708ea19e41f088c715be1e0477985650cbe145c0d78ad504aa56541e787350e820502463c18d15a6126c567847f018a15ec5688447072a3fdc3fa87cf08ea0f843f988390a2e2b541e7871b0f3e2b74171873115920c1c565433f831a15ec1ca8ad105da2b544638adf0f3e2b741718ac915a61bb40628ff7067e145c3168ace918f0e9c0c648978f3e2b7a414c191155d208e4118c7b0f3e31e2411c7a10f4e31f240ec9a318d120660858cdf0a41202607b931502e51f2624993268f770cec40c4737a186057488b45ff8bfe029c574472b911207e20cbc19702be057481546e78dce262a382cad10c9a2d2a30ec61d16f619345f0468b8e0a2f721cdcadb07362d1a333c12d025e2eca30ac30d050a1bb44674521850a042c57844df8b9a174c36641f983f2137c5d185210a132c1c0b28d150152533c2af87e90fda21cc2848d291a3e184e2bb85f3890e111c74084bd08b514265838d15299e1fa4439855f015217cc2848d3d122e19147f28d1e8be71eac69d4521832233ea284c4df174607e40c887a519f5138e2ba812d126d137e01d82ae8007000c41144b780061caa235c0030f75118e0018520887b000c6ab439d80062fba174c0031b6d0b060018bce846f000c6cb41f9800634d20dbc00318e506360018ad882a7000c59b413b8006385209cc0031be100ee68f813b072a2c1c7fb87f10fba04e4086803b1a7a58b468a413b872a2c1c68f8ff70fe21f74438813902120434694813b02a61e7c69e4153800634d4779864505da0b0423f83c31a2a157cad0413b8a2234ba09cd62f1a29043e1b7810e82032c6c3d98b1881971ebc58c406f95c6361c5884067965a02a46d4400f80ee01a421e400183a62074000810700de054c4f8800f06ee0d24b48820b2666142444b806701960ba409d88290272046c080818d0c2606620a9c1b5010a07e2033c001103a041c33389f0801f0d0c28481d3064e18cc0338809001d01be000881d020e06dc2318a1313e20d0c2f986350a1235bc0378327001f003c0a941d98f5e364a0dbc001020e20744f884630a12074c0db823703b2137a0dbc0010482201c0db8107103a27c4231837704164ccc284839d08d658f4043446b83a6080419381930332032c174813b105250c409c811b02025ba2231c81d0002041c0da8cdd048107e64fa8240827317ec30a81390e6d054e0e9942f073a265c9de410780025a441059333103a14240e9839d1d5e1a2406882a10d161f241bb81f90d8208dc35f88c7019607ec18481fd03b2041c0a983a5808a11aa16ec2dd165e122459f42dd891e121c598415386c2225c33c80bb02a60b744d6879f19f9054e0438041007a553c4e8810b074a061c0cc818d1052118c36b8563134e27ac8dd895723ea479c8e0815323dd041e0fe81d9052a0214012813b096e041c08d8199031a073a1d2c10b00f6274433c954f010e00f40c3818d1052118c38d87330a9a0c847a783a50fc61f9c46b87df02c2138c3ce42dd9a460b7468b48c7873a0004b48820b103a034415087c90ccf0ddc0c941f9873a0004b48820b103a034415087c906ee14240fc80cb032508d63d587a51bf107e60008241036a207406882a1052a14240e9823503e607e211fc79f1b3507e60fc942e846b000412081b5073a5a44105881d01a20a843e483771d5e274428486cd112e064c17484b7033215fcb7741f982764cda068c66718d5011e6fb87a51b31000602381d3000208d428494f503f20ddc193808f936a1e7c4d74047800208d40e9850929ea07f4312881d0d120e747578001046a0dec1bb83610a12023c04d86790176) (ReplayFast.packedGroup 6 0xa7459e42e582a6078c59e959900c20f1c1ca871f062656dc09587ab0fe21fcc58f881510723bcc50082e50c8a0cf419a8228878f078c59e81530f562c7c1bc87a716725664030827315ce0a7c3e280b10d462bea178c15303220b9e3d58b1e83c72cc40f18ab50f4a2c7c3cf8b3b05ce255405895b70fea1f3c1bb8b2f1b0e32ec57342e7965e2ad40308b31124659d20f1c1530f4a064458f41c5879e2704a8840b18162350421e8b0f03222ea474381c5184a0dbc0f18d4e838b02c46a0843d038a35740c88ba90af62c3cacc8d591a9e0bcc4688c8c838b2c3c1738c8d016235040e28ba908f2353a173c79f1ab602c46a0843d05c633a4b6d87e30fde06445d496751aa107160c8843c816302c421e87ab1ab656cc6748b0f05ce3094acc81c485cf09ec0538389118d0b8637e925283c732546a841c58f5e3562058c7a51ab901d60f589c903da0bc403a860526fe071422180b106b61e144e885d307aa1d9c0f18141272e597c4cd41e3826e0f1c366868c816307ac05882f100ea05049cb809d133502c604682f103da07ac0e2844105c2272427884f70886181403a937f03c60b9c0e680b5281e02c49bb80930a96158c45a94150d924d2a173c1eb030e266a170c16d288e3a5a109c44d0c7e084a0e2c1eb03da285c0e242c187b65bf41ec41c5a70202344e482c10b02071427e85310b19071616089c90b0228bc0e2812306121c6c17082e7106e1f742c6854d0aca158c7a784f906520cb411f44f9855a58ac68542e185e20b0417085650ac635746a985190f4a356c1978d4085c327242c0858c858328bc178807513920714091830905c21c6c27c82c1107a2ea4b5787f10fba163417685651aa63b646ae483d86120b9c41b883d0fba1fdcb57858d0aca158c5ea8ed9179528be1788075139207140918309145e0b8438d8ab514622c3a160c2c1087a28c62bd934527a128be4e48a31011a160458f858d0aca1e9459e460583d627240f682f100ea0714b5586050c0620841708581145e13f2518c19102a528be2988581096f163404642e182460c240a0810509fa15ac2be82c1087a0e549e887f310720b8414284b6942f4e0441049c9a95e02340f681eb088227241788145142e15fc13a8320942f05142bf8275031606442858de90f4a364a4e4c1ed03d620824a4c3ff08164a4a151c3750545113eb6a9349129101ce039923c8007113c00186ed16e60dacb1f87e30fde59d471c400396be392422780030ac23d3c3f187ef0f4a269c0c886e7072a3fdc712478b8f4a3922227c44f134e348469f878b1a56000c58481912c7e1b9c32cd6770fc516d60fc8a171cb21bb472243cb8b6a18dc32c83ca8c47188c15089c8945b029c4634a2b812e0d7a514cb450ad1210e1c681671086081415a445b888e121c22d4a27ab0e3622474c12d025e2eb2251c8e90946358a512c7a10f4e3002511cb730dd62d82510cb5f0f3e2d8250ed5332495219643294ca942f1ba43758e46942b1e7c5f94a01842e265c0538b2e93f343440aa900893eb27d40ad8151200527d68588155200123b64f588ec93e31e7c6d4401d803a46ac0ab91c28f97265c3e54967a16e0544867489f932e259c0538b20845f08bc44f8af893d7130c02596008bbb157c054962f0fd221cc22d845f078619142ee433983f2042c19c49cd939a476420b91e4939b102c1ff91dc85930ca4164423f846a08fc6ce49bf82aa108c0ad91b0936b52e4a9e47b78c361eda0ddd3eb037526be4cb84a0935304fc4e64997815202ac030498d9b4202a4592498b822218524bece5105da3922064c0c916a925760a28d55032d255e90e815520d1251e3d28e369043208420f841d080a41f2410c8210846103497749378ae604ea494c7af1be91e5e3cb92c48b3715942cd4913a5764b24229911691d3128c0958bda912f1e945ff488d8bae223232ec67b199515ce33e867b196d0d760648d9086b30d6447442c382761e9c6d3413b82760d744948e1b2b6638741618da50656244c707889717ba04b41ca8573168e138cb628e0902121972489c2c31b4a04ec9b689371ace0e3c4898e1d02760d742bd812b0f3e386c5a389392d8a38240848380926f244c70e835d0586369409d831d03222f741ca857b1252386c3988b47042a1de409187072d8a043470449299252244e09d835d0aca509c444891292531e7c70e489782760b0c0c88da486bb04ec1618da506ba06445ee812b1ace0c8c09d82c31b4a225c70e835d03222f740958d6706f25282489ce1b0a32382244bc13b06ba0b0c6d2812303222f740968e0f0afa04ac6b387870f3e386c19287310efa24544d28501045a1de42e5854519b50d760fc82c31b4a04ec0c88bdd168e0e542bd96af02160dac1ae87f11c3a1f74416856501f25734b1f81730dca382405385691eb21be462a8d671c36257428f85111bae383c1f68735079d0b0e5a38297874604ec44b857d0f4a38743c085650f56386cad9819303f20e244838e090ab60ed413d827718aa32f4265899f110e0b0c2cf81af052d225e1c488970f56386c707813b2b6607e44898c55014e09ec463491392f6142c70448cf895a0504a239379035e135c2cb83da918f0d9c4be48978f4a387219cc1f902222d72185c32d0779033e18582851226156c19c80cf128d20a617680f90df2)))) (q (q (ReplayFast.packedGroup 6 0x1e7c1ca817d189632d41bb93891bc6008418480d3192a59d405883351ac9089e2bd86530fea1f3c6c3879f1bc5078605c81e10f3e37da0f0c7a701710776143802083b3023409c81bb81721eac3d3823f186256646cc4139811a02e40be80210f3e0dbc1ca81e3042e02d401080ad02721fc405c817d2d5e048c2d695b7016206ec14e82b683771e042b1857d095a245417687350e66064c77980f9019a150c2a587651d8104e63ee8f21004102e609c80b91b3504e6010813903222f4c1ca81bb1bf20dcc6f08c951bb106ee010813903222f4c1ca8565037637d41ab8c491bb20dbc17241bb827200843d08df903222f4c2bd8ef301f2174434c8dd90926157c4688cb307320bcc62486711d1e18e431e80bb04d502e60108139125208d4acc8c4906ca15941c48dd9140209ec6558edf0abe1fa440b80b91966096c138829b0c8a4d9c68440b9827224a411a959918921e041c483a305662f4c0b6802104f6376476f855f06120ed40dd8d09051a0df430c81d31d9e0eec05c41bd80ba0e8c0d287af037a07642858dea83b30e8c2be81a500ba00843d78097037a05945e882972c8215ec3f187ed1bbe1fbc74096af2b6e129c09195a9016106f602e81d91bc9054e04b80212b66054c6c98d031ba603e42af81dc82a7008402e8153037a07846cc8d8f17720d7464e41e18ab603e40eec6e514520bc20ded5b300ba07e46808b9918fe15ec4684153ab66054c6678cf082a700842ad85652daa1f8c3f781532b4a23e41bf84cb133e0bcc3728bb91452142c1aa96af0162365405d81230e5e07840de934082a70084667805d02a5025e04b80212b6601740c882ad023607746cc8cf11b26363c1b58557050e02a43f48817044e327412880b5186242ec13e84830f920cf40af87a284a30644ad98cf12b4a132c44386e5050628a4285883101623654184813f0605089e02e81912b6633c414387e90fb602a42ab8d990f26261461880bb2b4a1b94514850b01620a246ca41dd80ba1ebc6f2805d00420a5c2ab95b30a120c540c88389076a4cec19f95a5240e221a0e4cd012daa374a0d2d5b300ba07240c995a700ba56cc48b86ff0042241c0ee8251186236546cc80ff068a0d841a086450afe09d4053827d08fe05cc40487e30fd201ec41a87db102e0f2407982272b7a02c405d81a9193a0c9c34f81d304de1de431486390349094648380212b4e01741c487af031a4cec51641dd821607260fc87af19e1068634180f8833314c4a72411f8afa047a051c99715f9025e1eb95d105c10176046861703320234acc95b30aca18bc02e92530146025c48388b30b4a558425784b112a2068426d9551022e00f40fe41a19dce39ba051c08d0aca13b204bc08d2b66025c02e92530cbe199415680a31216143c15b40a380ba18bc3ba4097811a0174929865f0cca18bc3ba890b012e0f5cb1280a10936270c9d64097812e023402e92530cca197cad9862f0eea242c08d82e703620adc34c808d2b3202d4ac489cd07ea142c85d90c5218242d485e8ddd0b721a1c3914097811a017492986650cbe56cc1ea862f0eea242c08d9599016a0b9c0f594af03625744248809680bb0234ad983d50c5e566417386ff023601740f586c7036257449c080b5079a0ab404bc3f501450176379862f05ce01740d086c680bb1a640cc808d05ce0f543b785652b661bfc08d86f30dfa18bcacc87810e86167c303819302da15fc2c680b509360f5c12881dd00ba021c005844d0a9613c404b81c907ea145c1e5c9971682029c62741c9a17642c486090c9216a105c8b24097816a0ab40a885170f96434c86b81c921b901763c38699011a15942bf859f0f0206bcaa1959902da181c2ef811b087a20140c484f10f82152c226809706be1e3c02e82ad010202d428b83cb20a642448138aed20210f2ea639073201641d44cb83ca80bb124405a83f52176431486090b5212e0174861449189ee108c20c91dc887b046c21e8491137e13de81b8417206112460408151208e41040e49048887b02d408d83f513e909461f98013002a09421eac62f05ce525c046877f0efa4fd4ad995990342180c112405d8b7e01720ccc62f064e0664332865f034a1df20cccf9503320b9c36392530ee61db413642e785ce02321e3c81120990b9e17385650b1a15fc30b819285cf1b0404695990936001c1fa856526ca0d0448b83c70dfa0f5c77982e71cea1b0c1ea92412a9e54442be8077031e064a1eac3d5023627344cb84912ca50fd65008ed287ab25241fa43c78d820c1eb64925303310b9e37e890c85cb32546f042b39bb204e41d18929047e566462480ab04f624ac6f041e39bb62f5464a8de282a736646188d910b86363a010c2e7163e00841e380b080430f543f988390fe220b40a981e3167a03e437282e5167656cc4c782ad00422ad457d830d050a0c1c159871b06d22b3c4f084ca87ab008455a82e51676078c59e95b705e33e5405842e7a9b200860a98191163e00843d78b3880430b9459d815303c62cf40c88b1f2b662becacc806104f60e2423e88510fa621c40108b35120e2ccc156811b165e02d45008b310aae3a64309402183c62cf40a982e5167656cc57d8191163e5664030827b071211f44278835079202c4010850b16650b9617287a716710b961788ab505ca02c417383c783c6) (q (ReplayFast.packedGroup 6 0x25c0298cf0812f12b4385837d09b1014e01580970172011c01482370076367409980b100a60084085856910664c6c08781ba826704fc14488eb121244d205cc047005200ec6ce8053017214446ca4097808e00a4015803b1b3a01ae0298bb903b2363a029c047005208dc0d2802a80771e8401480471b3239a46c780210ac208dc015856302ca36442bb8447038239acb1187e30fd2191443b884510e6361c253845b193a0f0c26a87030dea273a015c029008e364c015850b1b2900ae01580b9008e00a428c8d92805700ec014804700562ee404b8236807700a402380211b3a00ec6188d8f1f921fa4439856e8077008401480471b3a0dcc0158bb91b261e7c05c803b2c7e1fa43f387ed10e620bc02380291b3a00840b287a11b32363c7348d910aee1c8471f84a70c8a1e24aff8053016215a4678403b808e00a46ce8021193a363cb1687e310ee361c6c8402b855e00a60468191011a00a403581c51eb200acacc823502a500ae010802b00d602340148ef30c8a00ec0e48133182e0a1c62041c986de029caf589450a46188440941c5826600ac01082ad2c5e072201dc029026600ec15681c4807700a4099806b00423d640e2810b007634020e2c02b011a0084b17810f19520bcc6204153817200ec2888dd4805300ac01080292db6089c7a740298266342c0e08133005600840148d0b2c5a3402014c02b00420dacb6d810b02e600a40538c4a80531d0c10b837700520ac4058402980420dac015810b02e63d3c29196d500d60c341c6812b27a23eec3f887f3005220b441c85690a420f242e293e31106118a099c13302a602342b29427017214640468565284e02e401580211ba63c8462295990f4e37920a9c133005600840a98ed92c5a374a0a9cde900560084086815282670b34010802b02660424b15888902a758bc6ed413380d602c404681c5028a2224190813302a602c439280b90e760c4c194921e838b0234b0087070ac612b426b96010afa076ca488601038a56520edc563095a135c48a81c5a88e0b02069c57d268e0712035c08d005600840358bd52db62e64b1581091db22f2c0a980d30171054e2b187070656076c990877f059e07d44ae40d380d61e7c5ea406b805600840358b9911122f2c086962f178d01ae01580211e9e157c5e3402b811a00ac06981911732023403580d303221594a138889017214645e540d380d60de43f187ef2b6e0a7c058406b824a034c05c87e30fde1e7c035412583220232069c08d00561f8c3f780d30b5a054c04687e30fde034c2d6819117aa0644092832b03c62f443e28b89047e2de4128c1b32cc108fe01083730fd2205c32680a72b79078e1959686824b1c1c11f40d381a60494046802b02a706445cc4125811a1f8c43b819105c62f1c5c48d871791034e3f187ef0642034cadb80b081a70b34398808d0fc61fbcb578123122a034a015c7e30fde00ac0a98125034316b41904125811a06440a9812503c5054e0a981a0847f142c5e54153811a3d6402381528057023401580b1024a1f9c41787e30fde00840c885690dca03e4adb81e397a21e845ea402b811a04940d08325072e0a64010810b00560c94398877d03de0a7c1bb83f5016a078c08d823f2171078e9c083ce80571cc43be87790b9600ac0f18235893e0bb20f1c04702a61c5a0d0c0b9011a064409281a10f4e2f420d0c1250cb21e9c6ef4125811a04940d081e3046a15f425681c1064a1cc44f9877c846b06843c383210342049404687e910e61f8c3f78235017225540c885ad16f22f247f98bc6846b1e7c0d041e383c606843c383210fc61fbc046850b0b5a08d20f1c12503c60c94398826c847f057c80041e3834207063cf80b881a715f419287310a0208b44d2854501a50686092829d011a00841b5819117aa00841ca81e2824b1f8c3f7808d01620704092805d032256dc5ea4125838202c4142802106d60a643f3882f011a02e418788fb024a0ab40d08de8824b02e40e080b1011a0a643f3882f0042158c2b485110dca03e46f7857d098612b4b0089eb11da173449784ff022e165c0f08125035d07060e080b1011a1f8c3f781911ba250e45e341c1804202c43f3882f0ad21e240e0423583222f2a0e0c08d0fd221cc3f187ef032256dc0108bc9037f02a471f41bd824e53aa0d3d1a10a0e48ca083c4ad29a5014e0e08291037d011e3d281bd046a041c3fa87db037a014c5ea8047189609ec6f180c51fa2376a083c1bd00a601ae4b18bd480a706f40238c4b0712041c7638053062202c2029c1bd0f5e37dc0238c4b004201ac3f1881b04f6014c65a82072bae378a083c1bd008e312c42887dd004201ae7908dda808f06f43d783a3020e1e94023823f1a1606cc196862f1532080c03595bb010d041e1b181bd0f5e0e241d187a5008e08fc010810b1bb6041c054855f016220644638a2904a206a413b86e5056e32d431787751bc61ca41a78487088e17740d34107837a0e246ed80a9118e09dc0838cb484a31c9428e82278abe376a0dec08d037a1eac05c41e18eb61d943a7930c83bb07743a2875923ed07768fa874d23f904e602e89ba81a71de4370877c807704e42bd8395017202340ec80d311121e9c01d81dd004225a462141dd85e6566465886530fe21f740ee403b982e566401d40d383b204e405c81e1044e) (ReplayFast.packedGroup 6 0x48ec27083f90906004492385eb00e64932282c1cb24021604031924300be13841fc8429248e14b428240118a22017c27083f9048e1604922801121c2120c923842f00e615fc925448380c6490c02f858107c202da008c51103964804031924300be13841fc8011236a07dca63924a839716042739247085e10a4a82805f09c22492031c05f09c20fe4123858100c6491c217842900e6492c922924d09061dac0ae85e1039646d487080112402249ca82406380be13842b383f880bf160421b842d248e163c921815d236a017c27284e70b0e4944a1b920080bf160421b924b0b1e490c3b58433248a10b492385e527b2160421b924b085a491c2f2889b27ca0fa4031806500be480491d9167273e074c402458f8b4a46d42c0842d248e10dc2c7858728aa1604216924703d648ec0328437249617941f4886b114610cc9ec92448b0f138427385868b4b160421b924b085a491c2f28433248a2134440889d28aa4f622c7c581085a491c29682d5086e492c2f281eb247601942c6d40107d1161e45892008a5b1394273852d24a116062c092470816492c1ff8eef2489160e0ab92008b03547403685f72496105ca3e92448aff120c0e5456f8d6a10622b3c4e7277e48022a4c1990bf114b617a920085df0bbc15c45298f422eda291c5af09ce1e5a290c1f902123ada28fc4df2695147624d83a688a7114c22b908888a31144805448180325ac446a444990b64f941f4439d999a1e7c665434782ae4262165c32f06463632113c2e312aa1202103c1b12cca250c31c85171f3502be11380af142a2fd2057c39d015e2dfc1138bf32b321472057c2cb17ea02bc103827304920e7455d8561014e1124322864d17e21b2404089592c350b2e057820704e6147c5df839d1de6191455d82cb17b102be113851f177e0e745c783990a422fd42b2837901f23bcc14f86e50c8a17443e28baf009e1c545cf8abb071e0a142b48347015d148650a82278a422fd455d838b173e0e7428f8bbf01f21b947ca8bd9044e2eba290c5210f422fc2290c51f177e0cbc1ce805d17ea2aec5ec962d01521fa43ed88730a4211fc24d808117c603c47f989590d1e2dfa290c05d17ea2aec5ec962d0fd221ccb278645037e2f8a28fc7ab17e61ebc5f8805d0f4a2fd228ec7a717e1146e2fe9666815b02b432b845e826345cc09886d48a2f1b5c3d841318bf604c2287c49706ca36ea284c7a516e113e605480c5090e03c43eb87d90fde1f74125c24b1fed13de86b84e7225113ce279840507fe4b9a279d2dd076a4bd2276d29307fe4a5a26ec40b251d0fee1fd860a89b30feca6644d787f64fa2231c3fb08c50fa61fd83e887cf0fec1f343e587f60f9220cc3fb0b1d008620c80208837106c0104417882e0082247c48f004112262448020892f147c0104495892e008220ac4150041104e2098020883f107c01044918a1e0082206c40d0041102e2058020881310240104407880e0082202c4050041100e20180208803100401043ff87fe00821fec3fd0041108e211802088431084010441d883a0082241c6ab14390d661ad835884a30ca412842c986ea0b221dfc55d077d06deaa081b685b7152416d426f8ace09ba23dc6bf13ad11de27986dc88871f84997438bab664cba126c38b0499040e2bd8102887b1e7c6d844118f561e9470f43f58f561e9471c43e3a9b65a8c11a43d58b9a207a1e6c0150f510f1600c871887770adc7ac8320876b1044010437d88f614a423b41e383c6255a038d459095a01c21b2c51700410bae1c6812b06ca148c175436594521d2445f41c7a6ca071c3c8435f856e5734190435d8e52125219fc4e709ca486219ed21509d24a7a189c20b06ee0e641af430f91fa2ca2185c5ed0a95045e08b8587061e1dfa08bc0fd022d0c0e19387d0822f00f426e830b022d064607e863303220cbcb6983bd09b906461818191061f259421f419181fa4f2c03b877d064a06440a043038efe0c94195811b0f5a158c37d408181020082178c9710041034e9a680d285cf187434542e58bfe265c60242e1937228244e290548567039480d40b993ce0acc05c963485670acc07680e729f10ace0ae903501d64002156c7a50f56380c02e8e0081472164051429b84f6595214bd02d206a039480c4291a29605448ab428d80820762138c117032f09c40ab8196850719f432e4271832e05440aa902e84df1be47ed425b82aa27dc91141e382be078a11bc23702a2056c822423f8b7604b42d44237a35e055481a42358b06110c01042278abe28a2110c7af178507ee22a948e83c7055c82241d9a79222341ed41c987c600820e2c10b021a306a0e0c4df07bd06ee288851a826704cc94641a58afe02320a9c5db02a6439c10f912a82a7087411092608267446c07592ce817303b407391128163284407280eb2141025e22088210041025626f83dc80d701dc91e40539226443c2289112808f0f34010403b878a0082015c09512e900a619881fa804300a4023823700a63674035857f1b2215dc01d86e5008e00a411b802b0ac600840b2858d0f22363c734847f0c8a55842af844712d901ae014804700a63674035802a80a700a40238d910aee00842b0803b0dca011c01482370056158c0b28d8f1cd258b422387e90fda14b443984a72b56116a01dc029008e00ec6ce802b0172))) (q (ReplayFast.packedGroup 6 0xaf20d8c05d036218b4b32855312861a2436d93f503ca0f049ab4259856641120e5d093082e41e20d6d075082e42420cdc19b01c2066c20680e72149066e0a980dd02c7408c1ff902082a7402c1ff900c829f053c8c78417232d053e1ff840b23250526010840d0846463c9cd919281fb428c20b90a881d303a489483ff224103a620584172239036e88f8417226102de84183fd2119024634b844280cf102c1ff92ea80c7018c13d82771811018e61b8273194100ae2b184ad2b2a00ac2a540438152019c01dc7a1027500d638e8a26805f42141ff9078802b010cb51804300c600d424b802f27e6024400b80b70bee4e54004964d20ae171c01c9381209e4fcc81e905f002a4c3c0cd80db0076419407e946f20c500ee827901d0ee24d44361906104d20964668803b197d036e05b85f7272a0024b2690570b96418c25f80db01d103f625f82df0bde1b442d588bd1102502443094d707a103a682f90571426401c22b8223189d02de2fb9395001259349f980b681b717dc4bc93948123125c021806301224fcc27580b78042055490940918bee4fcc98780650ee213d427580910512063ca488739075a130c13788e081234c3c7398e710bee4e540099381012252a42b1849c8123407445d82690ad9019648a808c80c7018c032407385da0232032d6a30085018e02c804b811a0bb44524035808617dc24b802f006a0164a39804a80b3016420f83b520ad016682d80212521012e169899a806b17242fb86c50c6a0cb43b88773006a5a8c0108155009657441ea8057ac020232025d3f3242500d683290630da202342fb8365006a40b41ea939507e2130c48f4043892e010c025840d07fe415ca7d900700ae1b14ae880590a86419427284a5079e017e70880a916c9016620683ff20ae57443b8906509ca02341e783ba80af012c206804307fe415ca7d9007092e00bc82f824100ae1dc43b9906500b2418a02bc40d07fe415ca7d93b1200d012e021802f03364164010928f29f6440402587710bea150c0a481ed2532054c94d81ad24e6170431b87fb0bd61a543df82d50d9e1ce2025c021251e125c02b81630096056c8e34057a53e008494794fb220200bc94c80570ee64a7402cc6d10f1217040d68801116e0d943774057a53e05243cd929a8087010c82d840d2529010e202841f20b100be0178497002300bc25480570022412c0af924302b646d40178043249610fc3af81ca80870044825815f248605549008043101e493a02bc01120960554900815b236a03f40af924300ae494427d82f52d15015e3a7802e80871d6c017c011209600bc0aa9200805f0044825815b02be46d4921802f00b2010a017c0112096017c9238057248a00bc92584e109ca49442fa87711186493c78d885f116e14b439e86cf0de20a643d6405980be491c017924b03da48ec2f880112096016402b924500420fa443388691102221478d8463249e12ec162891e80870044825805f248e00bc92581ed2476015c92280210b223d2402190e10022412c2f880fd00b2036c8b381871e464de427082d50b19017e008904b00ae4914010802f249616447a480770856091c0ad815f236a490c02180e921c1010e07e80430cde009404882b905de541a02bc02f2496004482580570022412c017924b0862091c07480e30906438202bc40d27e6491a017c0112096015c922802f00c64f6402494c7113a493c8da8881029e12ec008904b296a017a031c6090022412c211843f0bc64f2c92840578022412c02b896502b646d202bc0112096493c2db805700bf057c921405780be491c03b80112096108c21280752476015c2f39607113622843498885296e056c16a91b500964ebc270846309764f5202fc0112096108c02c85e502b6057c8da92432c0e226c34993e521d20f9c1f4925109c214b4402889122ce48ec0638976802316040318429248e10d492585e500be091c00891b502a2480405b886b114615bc2c08063086a5152008c0730b02018c21a924b00221d7c3a9924f293a4942008c0630082019438c80650b02018c2149247086a492c2f2801100be091c9008f3b10d2221423184bb0235072ea4e924e80cb01cc2c080630852491c21a924b0bca017c12382c5249e16dc03292011e7621ac45186b507f5019603982c5249e16040318429248e10d492585e50022017c03a923b00ca0fa443588a3111d01ce2c080630852491c21a924b0bca004492181570ed6057490091b5016e03f4434888508c612ec9fc40638b02018c039842f28a902de008805f048e16041f283e908ce11940329167249a48ec130939e80e7160402f8439248e018c05b81ef248622b491d4063a48a004402f858100c64384039924707f21414434888508c612ec26091b528f602dc0e545058022017c12385811e760f94900846709074c448b343f98b02017c922806321c201cc21c92470be207bc91d40738b0210bc92580730bce178c91d925103d64f2c0e5c583248501ce2c0842f24960044a6393d9236a22844428463097612fca3d811b249e4804162926680c7491402f82470b02018c217924b240a220444e856e80c7018c8b385810022017c9238439016e07bc921923b00ca17c41f4886d2a1a45bc43f888b05aa092444c920080c7017c123809b290d0046282805f00c6490c0e5920100ea) (q (ReplayFast.packedGroup 6 0x410a072d04901ca03ac8b1969d21b9107e2119296882304bc294866687d328945fe879f17fd0ee60ad914a876f01ec11b80ed002d038e1db80e101c647221dbd14d01da452212cc25920790ba66d582e92b3236e41bf856526ca36843228b25037e21d43f68287076e33da077c0ef06a90ede1c587a71b750e7625a85f8872309dc13f8ce2871b1ebc6d44353848e10741da925a850710444f88da680ab0a0c02a430b883e10141da906c8007000c37342fd894a127a171c8d30f190b8628580ae85630dd415842d78656271c1034243ad6e5302109c1ef0d8d076e02e87ab16a905fe4cb8c4d014e2cfa037c08d00de02ec062817f0186076c10987c5049a1b040038ef3132e0b64051857b1c06090c59f424daaf209a41a281eb2711084e04681db016a01bc0bf80c3073202ec16f8081143216242c5849106ca0934009800904260b5c0038e5d04d21d042a5938113ea5974264815285af286406e8391079639cc9d5424d811a0b7c0ed806f01760d94248858b0b1205fc0618081143205f428a81ed01ba0e441e58e73119e56520f6c2df000e07b413441db811a01bc0bf80c301760b7c2bf897913ca160a061c0c5018605f45758cb7192256dc05487f10fba3c8473586492b3225ba0bfc06f018a030c0be82cd072a1ddc5758cb71906157c14396b30fc6022c3f796af02460a7c191837912421cc41ce406f85be020423f892d00de0b7c046808102fa026c2bf89970af605fc3bb82d9092e4ec417180a3061a0edc16b91090e360c8408481db094105fe16f80f5811a125c0b3406f81ea01bc14e82df010211fc49680f500de0b3416f847f04ae265c17280a30af60d5417082730fe201844158c5881eb0b7c046808108fe0e34095817f0fea1f6c078849701ea059eacc805d276103d616f808d01020e34095817f0fe21f7423f87f50fb603d40788497049a1fe40b384f90f9e0bf465f8e1f07d21a1cb788ed91c220df438d8e0b07c20f3a17ec2df010213e417e82e51982089cb6d8c8082cf059c5a48ae905fb14b4b7841678af60234095816705be11fc4cb88d9077256641f081c915ee2bd45778721044e15f42538ae110aa13f2126c2f115d62cfc5aa899700ba089c5ab8aff06da0932178c0a701523804626805d044e380cb6d8d0c80df0b7c046808108fe24b416c959900de2c4c0548d5e80df0d543fa87cf00de0d543fa87cf0fe21f7404084f9191e35ac34396f11db20df4178871b1ac20f841e78d6283db4e041cc957906a60d141ad830b271207b436380472ba2174c25782fc8b070ddc16f820b2af2145400286c3008d15fe1bb817d27124cf436083e68a5b1c6c136c32f04d9138e42187e2849b0a14186824c894b159433543ef84160fbc132449b89360ed420b92a089374a4420e9292892b14441904467872a138a185c49b06150cfe87e928501be45ea19ec33f0679050e4bc812702850a6e14d899c88af43640ab911688071254247813a85c30204348414b894a305205bc64b1c1500562e7857f0296091c00a85cd0b92172c312862b0c5216cc04692530a5a07bc9c08403016e115c3ff88a90f12160c359821f1cb2196c63d875d0c6e284c170880d08cd160e2c892908a5b052c00a857f0b9e17242e586250c5618a42ca9253137a023cac1882312be009a201c247090602dc9ef92b7257e100c83443d1892e15b21bdc79f12dd096e00c93e082d745f41ff917e829718ac312849e80b30bd49c440158c4a0054315849e802b173c2bf81f70b9a120c123801503da17242e5862b0b6605ac1bd825b2112052c25f880327460f4402c808c84b700840b5c46925c641bc93d814b043e1fec34988f325ca553c8c8816b0bde0d94974885d04b511a6234906f081a4b52234c02107fe41ea22bc58725c500560fb85cf0c5600521bdc021211901660f681f70afe173c2e486250c5618a424f824708ae085c50984690ff61a4c2cd80590b0614b4a15885300020ddc1bd83308b0716549ca93f30026529411b40598b9a0162296c52d20f6414493f908a8a5b100c29688f324f9115e24f85c90b2a163422b849f0b1e02d42c14591a0b6100c94a458f85a64e54b58899a8b1b4a8c844858705a603848ce4587a5e2100c8444583a01e100c893457f8c56125431285c90b9618ac314857f091216063cf8e348aff023492984891c6d15be5a587e51c19133e40f84cf08cb165423280132729159e6d0855b1641150e9178415244914b6201841525e514169e594af05fd13d63d78ab289db1ebc44b44dd880648a2260cc211112319a110c7a7044112a64a38dae894b07e43278cf2816f02dc97a908d08064b9a24eca231615126e515854a8907091cb46803920dd02de05b92dd081241da05bc415016d07ee117811b134e475a01ac03512b5014e48981fb00a5119e83592cb08124b0a232c59708990e6e1cd80610c9e1c12217cb6102160fee696810d161507160e2806087f30b7c95940ad8abe3c84ab480ac87e318e428b43e98d0e031c48e887b05e10f9e1cc820b06ee286a1f2c40d07fe415a1d6c4ed082e137217ac34129750bbe8d186b5233d0bb61d09376806716e401984d885bf126c04642bd8aee0314ac69674820b0414b0e426f84de0394159c8c509d21394914426f84de13a4272915a854b0a948f7426fa332139c8b1426189be) (ReplayFast.packedGroup 6 0x11fcadb96af085e35c40918731023d10f609285e30846121c4a38493084510be21184870926160471b4423827612343d08e02884306940c7441b86720fec3dc822e882b1e846d9441183de1ae413444098cce35f40958bf683bf077c96642c18582488c26e904485830b0420484152441103608d93f906ea5612203c7c501a90ff619c83fb0c9a07121fdc3fb0532044421743f5935625621ebc12d08210c6e8f986b72395017e02f831a87ab1fac0a282932b8d0d4e23685430836108491142c1894a4102111c357016908763d08e3883970ff4209929681bf123c141400991ee15f406f82c1001600249ca87550b2a0f5c26385b881bf133c3e1406780da52e4a628066810f03ac1da90ba80cf47ac8a780df2181017e02f84070826476202fd1e507fa477202dd1c507fa471a017c3f5087a36ca010c491004200bc02d808725f21014033805f2601021e2058417083a4b7c97b805f80824e4404380690a060c842b2835e80b7016c842840b2125016e206842325f100be040805f005e017c010836500da14ac14694b9010e00fc0e583d5136a016c22c8353074e0874111964f1039116630786c70c0a04ec0558c6487ab017c010852b00da530422c81510c2613c4043800b0afa19141ea804f08ca1e042b287550a95184e91a8417244d1196295802100da530422c815d0c260a342324613804218ac20b92d088cb0d94303832d085e1e941174459a3ee105c8f043d580be0a3424b836507aa049422c43d5a7020f5222cc0af06120ca4191832f1a5635e45af810b22110f56036802102e10766197877c839744fc20b912480bf536c77580210396201c0fe402f8afa008474a81cb1d2600bc2b184ad1382152c2328458805f008448181ca804300bca6281d9005e017c01041d9805e5a8c01785f727e6019482481510c2640ea010c02102aa4fcc913405f83b200be24884970c6a0f542068405005e423c45294fb079e0eec02f901687ab42140ad802123d20f5496f46359dde07dc31583ff258a055c0ae922d2a0647a2315d2bd02ae0574913950323c111a623492a08b6316c458a4131826214b2312c4ad2cb9188661a87a518c518762b189ca8c335adc11b4617a24e0ffc88f45b78f4a1eac2db4613ad6e4e52305c123023d181e24b83650f16143a302c60b0c0a181a305c60b0c0a4aa2305c6050d524c22303c6b70d424aba302c69d0d661ab495545f58f5e30da2f7c565024117962c4854a87df4e041f7441f8bca103420f45e5a0b2102c82e45b1825e04ac55e457f8f3e2eda298c4df07b5126e3d38db089074a449498407251d0c6e18d91ea88db41148208413208d11a694a840125210f662418ea9048d0a962f782a4867f15fc949802120b90c6e8f1840123b5087624b83650936087463341b993260d049a9400d89120c2c0068491056e06e417ec08700d215220dcc1990a5a172c185803d051a15f42f681f5048e07dc17e8365096e15940c984d1027e06e40ef8ceb062233da0ecc33f2735028e025807311ed012e45283d70ea20f642ca846d012d00361d1849103b215f4025830b0bda07dc0fa82fd048e0a3425b85310aca27ec29689e500d2540c2688087059e077c46484f3001a4f7c4008841024a0be4a2383b105aa0ddc18d80a30bc90a362be828c809715f402580970ea20a362b189fc83b30c842b28379024a11a40ec85b1051a006411b4469864204941bc830b0bda1ae40fb81ef00b20a7c17e808b02ae05148ae430b861611a22f7c5ef07fe4ae22f7c3e1080217d2152c5ef2581077e0ef82a48bdf105c95a438d871a04ea2f6c5ef083a17b22f7c5ef080a0ed496b45ef8bde4b821c6c7a10719180e30183ff082e4792301d1dd081647622ffcd890f5e352a2fdc57d096d17e63d2899704f631622fac40b256917c63b496b88bdf0ffc97745ed8816105c96a45eb891a04ea2f2d1370ec6444a125c1bf10de21d43f787ed0495178e2f1813b091a367a2f1c493090e36ba083c57d020d17862e8936a8bbf12b42e4458387964ec437580a2820f158c08342fd85fa10142c142fda56e0ffc95f408d85fa023216bc2d7011907b60f6808c8187030c046416782ce02322edd369011904c6098808c8b9b5b9404645498a92023228ec51d0119081e103808c8b9717e404645c9a2e60232015c02b011906c60d8808c81a7034c046419183220232146c28d011907660ec808c87030e0404645c78daa02322e2d5a3011906660cc808c8b8327ac04642c1858202322dcc8ed0119047e08f808c8b6f25f4046418b831602322d7c90701190e9e1d3808c8b5720a4046427584ea0232265c4cb01191696364808c85e70bcc04641cf839e02321e7c3cf0119130e261808c800f001c046459badc6023207cc0f901191646779808c8b1f5694046458dab320232213c4270119162ea0a808c8afb15f404645638ac602322c4c58b0119161e2c4808c8acb15940464583876a4ad22bfc423082e415a289c5f70a2514b634d808c8a470994135934b0ef513b68ee815124490e7618c8522823b02342be839d032e565408e443f89da274a023c43f008d14a601c91468a2b02342be802a87cb14541f2928e89c70dcc186828509c65b6a28ac3e50042416227ec6250da513262e98234895f495419fc00924b902c6058833e81670b7c05944a587fa))))) (q (q (q (ReplayFast.packedGroup 6 0x190405a80070c8a031c5be8ab917ae1c9c5c640c7841a031c5c58b752af606fa063c687018e42b2106c06115621ed455b40a3846a028c04b42078b421f341ae412f825e15fa022c9ad021601120f2c22117810736455884717f102ce9d688b5209902862b082e2802300440508325016659942e882068143028416f81b18346062a0cad15102ba4632075c39513b616b2050c0110c5a0b7c19396650efa1f4439783c680eb0e14b3640398ac63ada008c62d05be09bc03a80a10afa0d7431180b5002208d401c8049846e27d4075801680730b7c039811b065a0652008c01100ea0b7c0508549085209bc2be835d0c4602d41f0811f0e3601cc270862d00ba1d0c05983f9036219e4150876f0b6617540e6912121d644f401c84bf08c64d7c26c401180ea0b7c050826f0afa0d7431185fb016a14dc29a807301660fe40d882a10baa01240088247290e03ac84d81e504be098c106404985be017413780750142047c2a4857d06ba188c1fc867903620f8438d8073009207360bf82d90aee0e3c3ce88dd11be1f3c3fb93d10c8204940e680dd01d60df2024c2df03d61524214832f05be047c3b783f90afa0d7431185fb016a14dc29a80730e861a640c983a12cd2097c106896711920cb420c889d0ffa133413d822f217642d486385e70091083615c811a839b0dc40e641e5a166054486541cd913e265c1c483a2814309bc05085990c5a0b7c493805d01660fe450c884b0aa619d415089d1275a1b7c2c58313096e068e0d28192814318b416f89010142051c9d6967910960f020a3c2df0aa5028631682df122101d6137862d05be201403a8145034a062c05089010f820f1a050c599028e249a03ac8050c5a0b7c2fd8075279607a421c84df0b1501d616f81990c5a1df4480852d07da028411a81a300ea174405941a383b2064a03ac2df00ea17ec29b807300ba0e840f28717010a169c05982650346083433a40a185be240431680730bae0284b3c81cd133507960f282bf0576522a137c62d05be0eac1f9826f076a025a0a3c147028a162c0d284b684df24042eb82df0332017421480410a5a162c19084b7034a051406a826f06790fce31682df08720ed61da85fd07f10ed631682df13bd0eae31682df07561cb44ef43aba8d20fe21d1c7a50add0dc644f831105b10d3e3cf8be0866b2bd45ca8cbf09f2332a18fc7ab113d0bc6915841724410b765eb80c717150b5e30b8405076a447206dc0db083a0ed489042ad92f20fca139c57d13d106564b2966482f7115422841738c82001a081c489005d03be2b0855f1c0500be01780ef087a040c0bd8195177a06946d8879f02e636ca0cac12517ae2fa4247879f17d614742858be482f703bc017817b1b3e04945eb417b805e03bc21e848f02f62ef46d581a5039d05ee08180ef024a11fc5f480af00e614445f24103820603bc21e847f00ba06640bd812517ae2fac24780a90c5a0b5c05983f910962e743229623089e1b9405789012cca158c03995f3064a2c14a34417b820600bc21e805d01de367c5de848f034a073c6d5817b032a18820bdc10d00ba36cc0bd95c50dca33d41969664832b069424781cf1b5601746d980a9032a1914b1186e512020d3c0edc50b056d065623f964e805f10f4017805d032a0ab2017c3a301de1eac5f481a502e600ba0cac10306ce0e241d1843d08fe06640c981a5039e065419095ff08b20434b1f87e70fba1f7c42887a5074611fc6ba83111d8e0eac31080ed0b4a05841a7860a832b142c22c417388fe09d2081c0ef087a2ae40818b57024a076c5914103824a1e9459140918122176a077c17d032610f40b9827301de123c701831f1c061d0c08187f10fba0bc47354103ad5e16b4adb8123064206546af40ef84e605cc21e83950af611fc16e832102060fe407786790fc61fbc46b96af0f3a048c38d811e820711fc03981031c72146471341038f3e15ec7008e252c5a11e449c87e31996040c6b942dd872a3a7c3f887f30fba20e407782dd2c5a0c7e3cf8e0085bb380c71c8cab050e0cd46918371059a35d2077c74305ae0bc40778e6b06d6348a139c173087a11fc16e8b57167e1574139831f169e16b43f988390f3e2d5416b895515fe0f24589431f96ae01cc5a6831f05ae19a40598aff162619141b6898a863f12945ab4273967e2d5c05a817f00c20c7c575855304e601cc23684a58f3e2d52236cb4d16ae0b5c0598aff0faa046c3768111218d09ce5ab879f16aa0fe4059862d212a50820b9c43d00ba05cc16e8b550a3a14445a741738aca10f41ab805d02e63134630848f0a3a144462d4173887a15941ab817f06f211fc1b780c3121e0a7c19480ef0fc61fbc2d695b7074e35b2077ccab02e6042c68640c38aca088c1ab817f06f205f406a899b00f603bc14f80c281df0dbc1aa80ef0fe209cc3ee8cab196d11663d28e26855b123c156443d885e10f45a9843d085e11fc0d0856508b217ec7144459887a04ec2af842f034211645f3850b072a388cb59872a887b124c21e4459834211fc22c44658e16042402b443d885e068423f843d17ae11660d28274887b10bc0d0847f02fa15943c385fb1bfa1e9c2858e010cda064a217c4870bd506862118493087a108c2438e3717ce2d4c1b98cab0fc61fbc0d08423090e38dc5a9837319561f8c3f7843d17ce) (ReplayFast.packedGroup 6 0x5ce3d387a11c3d00263d0800882d713e4062857902aa06020b3c1670d4e1ad49554167a5421a8495241638a122ca20a9c4930152590cb17414f8f421ebc6d941498b2218f412a41398e3a031a08ec0fd0292058a07ec96f0f42239a07ac49d0e2620fc58440d18b7a19ec33e8aea818f1c946b440c380aa1c742d4406391d2497a017c02f000e018c03983a7018e14640174063800e034413a81a50aca018c01781930a22146406140d1892a00ba063c79f1c4d030e00385fb06420d7c5a78e2117ca0d5c32f825518b6154c0614095832601cc0cc85490a5a17b418593e12a0613440fb81f513ca511c16784f305ae095c2c1408b834609d2031c497005f001c01780110096018cb5192410d95018e017804b00de18bc00380970116158c04a404b8022001c2be80730096040c0318207018e028ca8e95670b2a093c09c40c7800e4e6ca6293f30c31018e008800700c502560038199002227fc298408b800e004404b8041012901be008800707c6018e31785ec805f2d54037802f0fe21f746558e00805f001c01780731c56018c2d68be8805f00bc6d88e2500de018cb1f87e30fde022c5f483550eee15b2045cbe92b6e35ca037c02f1b620dcc1b78e3918c215941ab4063805e04946d8402f8f4a38e42c68c61000e09ec5aa80a7005e02d4881403f8716046a01ec1250289008e1a6854e803f001c24f401589220ada003c2df0102001a004c015132e029c5a54007800e00f42c4808b00de06940b682df09220adc00f8047100e07f400481b700460f3caca84ad030e0624a0c83590a960bb407e87010481002616f803d000e007c20f808b092e01bc0b680b50012227c0b385f8803f01bc16f808b09220adc24b8007007a0694317861b003e02d49d88153114a49741e79595007e170200fc61b0c5e01bc16f8491056e06942c6801f29f6181c1e79595098600fe09f9490803f01bc16f86c5048254c440381b503e60f9408e81870335001e01e808b05be2794003801f0d8a26ca00fc2df13ca124415b828d02d600fc068858d00de06941d683a9054a07c40f582410d8219843038e63003e03ea01fc3650a1e2c946d0862f015203a200ac99718b1001e045803d000e0b7c4f2849106ca0adc146816b0c0e18bc1e580e8800f0b7c4f2858900de001c00a818727c201040bb80e90d8a00fc88083ff21fd00fe9b2821305ea12441b282b7051a018a003c2df01ea001a00ac2df13ca005415b80c70d8a4e4401f40c780ba1b1c9b283070bb6084c0fb879928ae0e7200ac06f00ba0b7c0d2828d09fe12cc06386c7002a071a063c2df02d62794362803f82ee03a201ec589011601bc0d2816d05be031c4f294c52a3a536c14689950c1e16842ca859f001600fc01e86c7089a053c2a584f102fe0d041a6823d02e624d20bfc2df29b601bc0d28995001654742cf844d02da279401f94c50c1e1b1c0a7854b09e200f42ca85a1051a4e040c789e30372099c49a834502e701743ca8715053205cc4b38177863e059a0b9c05d05be125c1b2850f04f613020a7c78106920d6c11e8934818f0b7c9c080c7100e13ac0fe40c78b1201bc0d2816d05be031c7b186c5273a4fcc98796a30bee004c0c78289069a0d440a794a9089a169c3178738829f08b4280864309661eda063c2df27021624045806f02ee124415b80c7029e00840b9813d2a221e6c0d64173834a063c1d08172829f01bc0b682df0c0252a49ca814f0026577c363417389220adc1b28497067e06942809135096605cc287827719a105ce02e877503fa093ca9540c785be553c48481ad0f360082045c12500df0b7c045819300de031c0408a1902fe1ae44f2824d0d824d840b9417f873205fc105837707de0014023417f816a1904004d0111cba102c20b900d0012402a063c19300de022c36282df1ec608349b086411432020428980c702fe229492e856329be161c0f6420d9262505c05a417fa6c219040a941779d0a105c73d414f85be544400988ba81fb1b0413540c785be022c7b1841081170b7c04080fd01aa064c037898905ba02a40a7808b016a05cc803901504a608345ba8b8d12de195c063408b8b12161c0c980fd05be0ddc248836507a2022c1fa822712aa12b41ac80050bbe0f349bc8272829f03f40c982df13ca05dc2c68257029e0cbc317877d2c06559c40380e901ba0eb20bbc0fd032601bc4c4864102e608344b7814f04662664a4b414f86f615b207ec19305be02040a780d504be05dc7ff94ef298a03f20bbc06f029e0f840bb8b8b01522ac20bbc06f0c82163423f817701522f5c5f086870ac20df443c87dd1e9e2e6c3cf822717bd05de1c98ab715722b1422386870aee55fc3cf871b04da2b0a0b5c28d0ea1053e0b5809b029e0b7c23f808104c601041ed80d10c8205fc132817682d7053c06a82df04be42941318eef081642a20a7c0d505be02040a7816305be279406a86991ec61b140f781f503ee09040b58265215a42ac84e909b2142087c1d4882521490996320899705ca01bc14d416b85be05aa131c2df01020354811816301aa0b7c0408fff100e098c8138f630d8a40a4120817f0d0e0b92131c2df0815097e16f808101aa25e44f2825f2046098ca7d840b204d098e16f89e5010203544bc816304bf397c73082df00124e748108417204d083606a858d0b22)) (q (ReplayFast.packedGroup 6 0x3b60c980e5834a0394073c00704e90396590844319e6042c2e2837f1866043c3f488af102e1f8c46b889f06c2191410482290676082409d86451b3e10f42bb867b0d7a1e743d386090e361dd46d340cb81962c32019c491002210f424886330a16055c0ae830901ca02ac9179223006614a44408247113a079caa5920e81cb435408b90be80931cec01081cd01ca16c419080e702561e9c2bd83950812001c2c6804905b230a42519139221a260479040e78ed203d437285b106422ec43d38409000e012425181330abe0ca45148ba081cb008428881cc80431cec0a280212466486407680e48043051439d80212432058c91a800701ce1adc09d876503962ff472680eb09f20aaa0b1c4372092039e07080e722c624c486e413982721552025c01100960054037414f890e265c88940458cee07ec08d8007008a03dc8e8412f800e070200ac015114a0a2c3bf40f7890e0a0a06dd63302f6404c2299072812f001ca1086bf0991022e096812f1155021e5af8cd1015e11e472440498aca088a020c01500220104043832b064a01241d380730342046c11b4049824a025c11a80110116005c11b86bb08120edc02494dd04b1022e08d83cd09a64dd43ba40878082064c11a83c3002a00440d28275096e062c03680bd0a9a0014054810d2c5e1fa4439845b029e12a2020c32f0116021c190832f036200540088040810f0054008854900e610a40f581a1000a0cbc03d801500221d0c05e806d021a02a4b1787e90fb603dc078832d0236476c8f5825d237d010628580bc802b021c00a801f012e17b419780db064e06c402083dd10ae229a06dc087002a007c04b85ed00820bf2036c8630f5e058a00ac06d0029028e248835e80db021c2be832f003e028c295828d00da52e406d827502ee02a41b28b610f4a2632051c01f010e028a0f7d38106820d144c882f4817b02f43d781ee823f127c0514087802a18bc196832f03ee1dc42be801f00e6047c0c98275030e046c20d808683df1e846de4015865e00520f6c0fd031d07961a88986804b0214041802483ab04241c041cb9c6a144471441c9aa3608ea0e3d01f02ba40620ddc6250b9502261b38088837300bc6d741b78a1614443c581ba836b52a49ba418f852205740ab914482e30a3415281712d6e063a0d6c1ef03ce15440ec87312d010606023818109220adc1908379053e2584301815105e2102c1ff84ec833712c42e4418f82ba180a0c0c04729820f34b5b888902e7124419041678906072c234412984422ff43d581e48233046489391290826447208cd1310802447a07ac2b701f20c82071c7a11c4d025609494e1081902261b98dcc80b7001c365403b8ba61672013c27904fa03d4191803b00b61bac013812517e9016e18482cb1c9231f467282852daa0e6410587e3024a0ad4373403b8dda1ecc6bc8cd10732138c0928bf2804f0bac4c1400988760c2a002c00501c6016c09d817302ee00241bb81251976016c09d803b01aa035c07e857305dd002605a805b0ce604ec01d809504fa002411540058112016c09d81770076100c0138173065e008c002867302320252002c377000a2814a9285ec823309f495086ad2545009e044817700b6100c01d81f513ca040c33980270129040e1bb897e812b016c09d87a118b1022602d813b00760254201808120b6022435d86b30d52422423d908a812b0254071c05b027618cc0b9409580b604ec01d808900fe0254211803b00b604ec0b392a10d5a4a8c33995ad2a12085c95385b30ba617541ec929110064e8c26b409581121aec35b80e7140e21248984089ad7a1aec35b9086810f038c14b405b80b618c40bb8a1900b6004401d86cb0d9a025404385d128420224a26870f0f060c4c6c14089811205dc01d86cd0d96025404385d12842016c008807306421d3c12b80c6812b1c6c044c177024a00ec365867901120d3c1ca857b0f3a237c3fb9675005d02260bb812500b6004401d8e1f17be0e542bd879d01d6236c19087dd169201cc76c8e0a810f05dc092805b002200ec0f08e1f17be0e542bd8b49010e01cc1908199025a23bc2e3408780b600447058bdf0af60e5470f803b00ce2d2408f810d0111019e70f8b491c162f7c2338e1080bf0ca4501805e80b705dc04a805b024a1ae202dc095007605dc0c080730cfe279402d832900464ccc121805f86ea0ec41a5860d2d1e07d4a1186ca80b7279408d84a10206017c3048067010e016a02fc6cb00be17f40c74103a17e453406e91c8812b05dc01d818100e6025419484a1023602040819034812b066c30d862f007605dc0c080730cfe0494040811905a6025208cc99b023202d414b89530941066e01d818100e619fc11a4181807605dc0c081250642066c4f286b9005e040c0e49127232a037494a419b82ee00ec092819b035a537c29841ad83020c2a0cdc1250302266c13080b50286095c25182c08303066c0d69255112653240c041ad9dd61b2c2fe851b07ee049410083530646128a0cdceeb100e14c425781d4831f5474aa79511030325e44cd417782ee0a0a0bfd19b232210048ca417782ee00441c64177871a124402582b68077001c1c68007007604ec3d0817e807705dc003803b093e15ec1ca80070276380c33d8ff70fee237c230879c8077001c01d417f824a2f820bbc0070276) (q (ReplayFast.packedGroup 6 0x5400880090db6014c0ce859080e301a43be877f0012046c16387c52c0501a6319801480c7056484b4041868e27e200ac01500e218bc020824302365adc04a8375024a4e240b9861f0c5e4e5400493790376579c08e404180820024031849f0012049404e80b880c701a409296ac808301c400a819703ea0074306800513ca040c4cb804100c501c600a80f90eda278401980f90de609d41bc808c8083071413e8338802b1df402580150b22574403884cb008101c6396860103010106004804b002a0de49c485912ba20e2c2b287810efa067436d82db0efa1dfc8d98225295206b402340158efa005408f8041060a0602020c11f13ca005403880e900821a3c0d6817080e31df4ab3811e807f4fd43bf93572b06010422b83fd00c5002601980090e621df49ad807100660024398877d26b60ac431487791f2a1c5c1038e62801300cc01f8009000e09d40088172807f095c05a400984ae04940048077021200fc19086730082115c1cd82e70b5a1fc43ee962f000900fe7ac803e80ef04940048f9500a501be0318219067213dc350805880c742e40ab90b080b3436c273912c80a70c8433980410e6e0b9c09690b102ba4342020c9970009002602080090c66038a020c053001210dc9ad94b105f60102029c0330012062c029806926b618cca58937513dd014e01982750316002400880191362014c03b86af26e500260198019072e0f5412d806f00b2062c1ee800880a700cc13a8143003201bc1ef800500a6057c06d4059800e0494031825b0a0e03ac3e38059092216a2075c0d700b3074c02c40e380320b34071877d05f607fa037c3970c521dfc3be85d705ee01ba071c0e30b9e17643bf40e384ae070a037c505008d018e16683c48083095c1668224806b23c465d40338afa00cc0d18035053a0c8201ac0350afa00cc07a86e5064206942b580411c522f940318b4f1ada0e540c187a70fe238ac416838b0ad2346a020c06f0afa00cc190804107160eec08d8219034a051401a85b116c612342c391ae80df15f4019832100820e2c1dd80f50dca06940378bed174224fc5d8406f806615f41908041071614bc1af864501ea1b941ca8ff704961fc44168d110ad2358a020c57d0a5e00cc1af86450346069402040358afa14bc019835f0c8a068c1908379034a00bc01a829f00830124460813904961ef2019c57d034606942b58033005e00d402080490e3a1c943cd8bb50b5a03143fa87cf0a4e031a020c0330346001c2be825706460a7c16680230686124431885a50d96212c48d8e31107500d60d180070afa2394119806f0c5e0764b27851f07e100ce2c38035087a038c075849103463d642be81a50a7203b40028033021205742e38041243a05140a18257029d01060d1857d034a0c943b78773028a0102019c1a3065e068c7ac80ed000a15f40d28033235e050c0b190bf018a02a40aa403383463d64002852f0a7206440f1921d006653b477783bc8067068c0c881bd0066134ca5840ed83463d640d2853f0a7a14ec29784e902ae054427383d7064a0b348e892cf257e0f340da40eb81c610f401a810b0f4203ac0d18f59034a2fac5ab8d23072a03bcb5940eb8afa068c0d282cd06561c1c0a2877901da1242071c03501d605dc085850b0716038a0bbc1a3006a03ac195843d034a12440bb812d018a058c203915c82c715f40d181a50a0e06444ec415595821e8456240eb82aa03ac248415582ee16b43f887dd02aa142c6fd82871a3103ae21e8177006a05ec0b181a30cf61184075417b872a05ec4b496b30276149433d82bc82f707e44b9850b1a1d05de0d282e082c7142c5ae41558a162d32085c1a517ce2d4c09685ad0fe21f74085850b1c45042e0d28be7072a068c2b5852f0a723d6471b96db0a425b1201ac035034a042c3d38be916aa16b43f887dd0a1638940908d2111120872090c2871c01042e2be81ca806b15f408580350e361cec28881a3034a2ff4075877700a900d621e810b034a00d42888bfd025a03143cd857d034a069a01ac10b034a00d42888bfc806b15f41ca80eb057a00d438e852502aa2dbcb5981f8821712442be81a5091a19ec0859675018a03ac3fa871b0f9e0df41f082b30a0e252a085c57d034606942978177265a058c288850b144a2b0c05780f906f2048444494570c022e9421c810b09a647b20bbc57d034606940bb8049260e05549a6934b144a1e9c2858ba50b2203e456180af0216122c26991f082ef15f40d2871d0e4a2ed45618155174a042c274817700321c648f684e51df2478a0bbc57d24620acc8d783cd2479058e2be894e82ab0b340d1413386ea0c741d8411784fa25aa087d02902aa4582020c0410ef903b62cd80ed086a1dc40f140ed80821dfa072c9170dfe03b202ecda102ee076c590856701ca369c2b2819300ba0c1c9b286e5068628a46a183272bdd039607285191b4103960c981770aca2c84085805d0f221d2c07286e5186602ec08787e7105e14442b482b70512350a072cb21021605dc2b2874b1866043c3f487db0fc61fbc44f83551776069407282b700e611fc003820901e5039624887a7039e04ea02ec1a500ba039c0bb405d82ee0394372878f05860694590805d04ea03fc09d847f1b42159cb6a850b14521f8c15b8d4310ee0a2409f80bb297e367c1f0867b06f9) (ReplayFast.packedGroup 6 0xc048800f0742061c168801d0bf604dc04b80b50a660264012401d8066003400c8003028e02440e787c5007a0ada007c01900061f140c940038066006400685a50c8a013c01181cf0c620074003803b100a00bc0c99447028a14742fd809d025e19dc29a8041001e13ec9bd81e106264ec4001910b2c3e42ba017c0230076201400e8007024a0c64198802f016a02c2017c033003a00ec1988319001a00bc0e7858d008900ee00c800d0c62016c01180070076064c0c3813f026a3a0c0358211004a110201dc01903a600342d286310646095c41d4019807e00ec1908019006600340e7803d803a06da01dc007001a17ec318803b0b4900660068631000e169400c85fb007701041f680e6803300cc00685a50c62049401f8023039e007401e801906460b3412b829f2a3e19dc41d848105f600ec02f96950ed2446202fc033001a04940e7801d007e0c84033850b010d00ee019800d039e18c400e93b1135e0772014c0331281008e019800d004600a400384b70c62169402d8041007617f48264041801a18c4003843903d20102014c0330b42001c25b800d004618c405985a4804700cc003800d0332140401186df0e6617ec29b85350a920fb428e8631003a169402d80e71d420c4c0c983a108421ac4118916d0051008e019805f001a001c2a4802f07da0664280851d09c2073c318801d01f61ce42d280e7019e517cb2c88cd000a0e9401180f7088e04342ee405f801a18c404a400d807e003402f80b504ae04940938979028200144f2801d000e0204247904501b6022c19040db801a017c05a8257024a00fc1b2801d000e01cc057812b1af21e7c6bd405f8066001c0c5800d024a017c35c808106ca00fc00e8007000a123c80780a91441017e00680db007e001c4cd80050486123c02f80df00b654540b3811901ba05fa06fc01d007e19dc003899b04860d940fa81f7048e02c407187691a5500360198007096e158c06d800d01be016ca8a823481bf00cc006800704ea001425b856306ca00741d2802309c2020405482ad2992037a006c033000e12dc2b180db06ca1a64006808c8047007400385b7004636ea06fc01d000e037c8074043808601b2059c56301650086004802081cf001c4ef40d9805e0362071c1a903bd036e003867e81a70024213404980120122067c00709f902e62b194ec816f002439d40a3872a2462050c01d03190256003884a812715944cf408d805e388a03bc02f18bd01c60178d7080df00bc6644069805e2d4a031c02f1c6d014e0178e34809715943a540418ac622d201fc03301cd00d62b184d48057001c0694027870a033a011c79f1b79007601980070316012a00bc05709860f4c2128719037500560048015002e007428c8b72803b005c00a8009024a5b543f187ef000a1464600816b1c71005e14c801507f6002433b811b1c9238347238b61062e157c00b8a2923ae0c8c6bd401785320fec7068b610012392418b811b002e002414c827d04f2009c634868f19a5005e0548153238642dc03d8323024a027400b40158012005400e85610046268c01580050c9628a412b8d7680570a6437480b70b69008e2b08f4f0fd221cc1b680090142001437481bf1c49007600a800916be1ecc5ae4015802a1bb40888009053219dc08d801d23f2095c339401d803a005412b839a803b0054004844f000a195c12b8822802b002400a8101089e001432585191b1100562ac86ed02220db40048615061a0a1400288310c9614645b74009865e0022008d02902b64542004c0330022062c00380150012007401e80d7024a03547ac849f013a06442ef84330f8e001407e80d1038e02a403183b8803b00cc00a8011024a03540c580071eb2007401185cd01ae10b42158197077a001407e81bd021e03440548040804700447ac8321006600440c58007002a035c09280d51eb2002400280fd07ae45840c785bb01a204247aa948d2c5d00760198011003e062a00ac125001200549cb880529be007435c87c504e100760198e650d1e0044004935b0c6652c43e286d703ca08940158950802b00cc0088563001200549ad94b1006a1b5c3a391b30a2e53a4a9b40158066005434780110316001c7ac8563197600d40f7934b26aa17340514015806600440c580070ac6002401e84ad002a0a3401a91b31172277200ac0330022002401e868f031606442ef8381086610c477382028023002400a801100d24fd400e803f07321f14011846f0c2220142cb8522807f00cc034877d003a002400a93cb08ee0044a0c803f09320494b0e814502de1cb407e87810aca0de447f403f80d21df400e941900e21dfc00a801100124f2c24c89ed024a4f2c3a1809d297a035c0ca80d1126e02a4852909721524ed4851401d80e2049400e80d500de063a00ec01d00a600540388197010a01a43bf801107321f1423795e1007d01be00e80690efa00540388197010604943bf80110012506c07e838b04490076034877d003a1cb40388125002a004434784cb01aa07b2029c0690efa00743968071024a005400880b512621a3c26581ec803b00cc00a80690efe01c40cb89ed010a4fd43be8927003a049ca068e5b0972024c0f285e4803b00540388197010601a43be9375024a4fd4008800900a61a3ca9b80d5003a280c03780dd031d014e038812500d2)))) (q (q (ReplayFast.packedGroup 6 0x11a016c4cb03ae01e200ec0070026002415b87810aca00740258663012603d4021401d800e00240168d9f056e004c2d78033071630d4055811b045e02d400e402d800e002415b8019096612d401680438326001c00482b7002600cc00f84cb07da0e2c2d7804b0cc6189c3968503120a04fc117816700820c6a016c007002600cc00482b70b5e0e2c08d822f016a227c00ed0c52186038ca4d4019800e004c019801f00120adc2d7801d12e600a4265800d16ee170c00c400d89960e2c3c08565001205b4035811b045e02d44cb800d218900a61f6809e803b0e2c004805d19e5004e0038009056e00740148013091a013c03680050086111c0168055095a0e7c0408157037e0dcc4378d4d0cf601d2040c4ad000a157c223848d00121a743258d4d00ea1f8c0ba893d02120e040b540758012235c43b80f680ab002403680050abe111c0218165091a02f401b87e30fd2235c43b887302b20efc7f28d4d0d3a15dc40580f6805b001c00482b702c605ba014c7af003b001c00482b7003a002c0a38005005a00a403680a90abe533c3f487db01e20204319857703a100a605d80c5028a0a24014806d0182048c054855f299e0c443f487e70fba21cc3ef885108b601d41e180e102c2042408685df017900b600e8007001201b40038009056e043c0028147299e086c3ee80bb01fa21441448075018100760038009037200ec2bb8005003a024408e873f005a21e200ec147000e002415b81b9049200740c9402d8fba58b4036401d801200ec002855d088e15dc06f806d00860594044802d015a055c3f187e90c8e19443c488d710ee211443984a708b657fc1e180bf071e28a407b816b0d0a187405e84ab10c2164c413801d050224ca027c009032500b600496db1db258ac0b581d50179004e00380090829002e3d28062800f001c190800b0026014c06e804506e604940a18395192a0012009c0f30026046410e87a100aa2dca009c17d005a092406a89d50026013c3228147000a1434064404fa30a1a740209186805b05f4009811105aa026c095802d018a013c8c29217272e59aa027c09b009e0014083824b01d6000c1288b08813704440be801302521a3c04d80e707cd026e32283770d1e1f149b088531f1a026c38881f32d2e0e0c71c41298f423392009c27d00260464088c377053e0faa009c01301e704940a1401384f2004c016ce3919960e643e28d2109c62d52009c6a9287203142bc87f50f9e1214002400b811e001e01682b7025205c4079888900e6007c00b808b02221be438485650f0205b4256806b0c76283c06695df01b603d414483ed0016004c00395430a5a0be4207411180961ebc0c0408b81b2022c01f808706ce02a41c48157118e1914025811081e703640b8812901e6012c3228177011600fc1b3815682ef012c32280d902ee05ec08bc157037e0d9c43a82e90fda11c206cc11701b105463d7803e81e7051c08893b102fe11c43f487dd0fb6214407980bb03020a2403a8150830336c40458da70b8630f203ac36700e905fe71280991c16170c633417182e22caa094c129012a022c02983870fe21f7401f94cf008904a6094811712e605ee3d78da682bf2fa45ef8b850b862b0a08bc7af093500b609285910c8a00b40298045012a034e125803e814f09f41b780a7022e1eec2774055872a045a016c59101f2174432281250f0215940af802d05e6036c31d80551cca01ac25687c501a501561cc81aa805b04942b680d500aa010401680b5276242b20afce2b16ca2fe41258e10805b1644331804100aa04942b680d51df603e43c0856501ea05ec03d815f002246341628585005a046a0bdc12501aa15b40208055066a09e48c341778f5e26da0b9c257028105c63d7804482df0d9405e416b99fe1e84043416981221e8465340c18f5e1e94060410f8f4a043a0b3c58f2a86221a0b1c01f00e50576225806a82b318cc1814157995655a40df410584fe09ec0504015820a14b2001c0030029032e00180ca82ab000c0e54151800617fa05ec0030179022600180888187000c061414f80060aaa07ec00301f904a60018128820f000c083414b800610ba0a3c003087900ce0198274828b000c21f414380060fa209dc0030295010e0018042827300ccb61413780060c3a09ac003047d04be0018338825b000c2d5411f80060b9a068c00301a10476001820e8233000c411405580060152088c0030765023e001808e821f000c1c8410b800616ea081c0030a8d0406001938281ef00cc239402d806600b207ac033035d03be00188e680db000c03640ed8006067204fc033013d03ae001889481d300ccafd40d38006034a073c0032699038e001934a81bf000c50640dd8006396206dc0030ce1035e0018672819f000c58c40c18006362a05fc0031a9102ce0018db88163000c63240a580062d7204cc0031c89025e0018bc0812b000c5fe409180063292045c0031b95021e00181f880d700cc2a54067800630ea02fc0031651016e0018af2808b000c5b740418006035a01fc003027500f60018ce28077000c6e6402f806612da011c5bf09b1007605f819f02d202fc0608239030a029422d40198006002427a8ac0801f2d5460f8b48801b000c31f868c800f00cc25694592cae13fa001c00d0c62001c01180190b4a016c0a38645009e) (q (ReplayFast.packedGroup 6 0x11d2009c0010a220ada005c889011d0026b1682872c5e00ec232808680070024009800b02fa00fc00180d5055e0e543e28969010d000e0be81930026002c004803f0496191405480c50b22006401180b5003e00840018086804700043b490a0803f06ccac14019801200fc009800b049619142c8801900060ca4043401980020024013802d007e0064009800b049602a4014807f00fa031425d801f085610c401090a5214614442f48449004500860028027005a002401f801f0856006433c817d041a02d44bc812704ae05cc2e680c3026a0082016c001001603143b4802d028e462c01980378ac600ba019c17d001603140c980331fde4532019c009065204ba016c001000a05f400580d50ed20024009814b007e24c4054824b222619140c983af0b224cf408c836f072a3252014c0090026002c27c803e804f125c000401f8026002c06285790abe02a40e887e90fea05e41998ff68033004c00580c50af22534293833310fa1fe47fb40138012002c01f844702960af40688001002600243e28777010e1a8c06740138012017c006c7ab0001002e00580010f4e01a2005c00b001a0002005c2af0016004c07c86f90b221e042b180ed019a00642568a1900d5006600280010f4e0552009c00f00021e9c046400f8a320002005c6f70002002c006c7a700021e7c031400b80021da41bf8009037200fc179806f072a48e43f887f3053e1f7441c807119561c7c095934280131e9c000400783660b22002c7430003001c0008009000a04940058be916aa16b428587f11c4a1f7444481211a41002e00480050b221914092800100162b0c00682f317be2e542af80a9119500360008009024a002c0af80948017001c00480c50002001400582a90fea1f3c2c88645001a19ec4b980c7001e029c12b8c568017002400285910c8a00040698044800b0014004800101e500160008005043a014a002c0070aea0aa43fa87cf018a002c2938004801700040a7800b06e619ec06e400b8002053c00382a90fe21f7465580048013000404780010016006400987af00120dbc0bb8c3c80130064000800901b10066000817080272224000800b01b21ebc67e836b00130604000804b0012369a005c001008a004c04c88890115002632281568003009c0058001001200a400c80e500b90066000800b004e00a4004800709c200b400c80a100be0dbc028815711ea02ca00cc04f000e00040058027005a02d4004889f003200bc00f84e10cf600cc37f891701fe1914076834106c20d14080815700c21ed457294b10dc609ac1939373100a0162019c50b12762c92016c00912f6142c17440298716002457c808719e602a42e18c1512f6012c3228116804f00041c5800b001233d46cf8019005e007c0038b23050e1f8c41a83c91a8a0c9ca5886ff0a1636aa005c7af00160004013897b00260232013c1510f5e002c03b80ab000e138408280010716021c1c488c700d1002e0a887af00020e2c0438363003200bc00f8009000e138400580b5020a009c37f89170c8a055c1c4847d109e20d4a5883c9064e032a013c997010e0c5408d812f0059002e000838b010e0d8c003897b0096191428581570149000600087a5004d000601380050012002c22380070ae213843d7838900da0594054855f299e1f8c3f48877029a21144398d87017a129c22d803d078600d405c86e5010e28a446380c100020412013c00900da0014004800b088e001c2b8814709c20594054855f005202f401383731cd602b40ab87e30fd2192c3c48877108a21cc0508d87094e116c0b483c3017205ac5148001017d009e0048029017a001400580070ae2051c01d867b0b8630fc01387e311ae21dc48e8d871a9a00040b440278abe02a4004893d2c5e33fc08487070072136c25383c3004d00a6002855f02ca001c004800b006e05343f14027888e131200cc5650012158c05e80138a16001a006c67b2cea4c7c051400b801a1ebc005400d9b661e840dc4007801a1ebc0148019001a001c0098033003e002415b85af0716021c034808d00ee009c0ac80708053001c00482b700260e2c0068019005216bc3d78315023602d401f812f132e00b674c8997088e15dc021806101620a1c2af87e30fd22114439802c808715dc1c4827b1dbe3b1c05288510fa6155c43885f2805b12f422d40298f5e021a00cc00700120adc0098033003e132c1f687810aca012c33180f5071616bc049862728da242c2818905001a00a42a2858f0dca19141bf819302b226a40c48167030e04f435281c9081e01041028085005a021c00c808d00d22684038402d84fe287c35091cb02b6418200cc087007e0d8c0ab81372d12016a006c00700260e2c0048019010e00fc0dc800d00ce012c322805f003b0dac0ab400d8032001c00482b700261e1c23588e300be0e2c0438369007e02ac00485af0166155c0dc84470aee037c019801f02ca4df40ab87e30caa1fbc4229675094e12ac04b80290d02003200cc0070026002415b85af07160074322869d0096227c09d805d0c9e30d403085f50aee0064223816526fa156c253916a803b001c00482b7002600cc00f801d0cf2047401685af02061a84354847f07161e042b280b5113e19ec3cd8cf51b3e2c8c15385570226054c3f4807b10e618cc22f845d1d8244fc22283c32952) (ReplayFast.packedGroup 4 0x54014936b0bb2002400c800d0652178426880030002560c32080b50be100a600180010032003444480238a3202ba00cc027003a005400480190ac612b401480850b92009c2fd871902710076002801500462194002801d002a002405b85910e12532c2cf825701b500a6219802e8047002400a82cd016d007e320811f0e6d00760048015016e0e5c0998019800a150400c4015800a0034004801500260e5c00e801f0b4648fc149832305fe079c15187610ced007e002801d0012003400a8013072e0854a4a86770a8216442e880fb052a0c0200ec0030012003400a8013003e085401185910c8a00a455e8be5174200745ed40298a220002011c003000a050a00fc001004e002400680130b4648fc0cd8323086a10cc0a38756802b009c00a83cf085a01ca00ac027001a007c01083a7085a00542814021800600140068142803f00140048397003e04cc33b401f800a009c0048591074e1744216852d0db20b3438a4019800a19dca4a83790bdd004e02480030002001438e87bc801b0494004c001001a00243d3805e80171da44fc400980021e9c0008009001a1464059400980021eac002803f0372051c2af80a9088e004c00487e30fd221dc439845b0786130c3728019017e28a400580868033000c04b813f0512173405d83e10aee))) (q (ReplayFast.packedGroup 3 0xc8c002800300120e5c3b080f2801700240928009002e004c0068017078a06f4004832304ae002a00bc017001a046c0de803100060014004812d0285005e006811b00e60f349bc85cd00ca1804002811b2922282c00b85b88017000c00080070c82002a006c01511120082003c003001a001c00780ae800f001c013856300320cdc01740198ac600bc0138007001a00242198035098612c400982cd2da500560008003001a008a003c0030032009c00e80150dae00340048329005200b43868025003604541478e5b000e035c00f4025895a158c0418085048a009401980fb13a20572019c3ed0e6a05042e6402d800a) (q (ReplayFast.packedGroup 2 0x4940068805272e537c0328e65009a1452000c031000a005400984ad0016177c0078589001a0004001802b01d210940984003800600140048399002a0494134826b0286075c0a440018006000400481250016001c020810b00221e9c077400f80060024092800f006e02ba009c00d00120494009400d8012) (ReplayFast.packedGroup 1 0x24005800d024a003c00a80130bbe015c2eb8003000248dc04e85cc8007001400980150012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37502 : (runProg 6 (evenMask 217) (s37502,get4 s37502 0) p37502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h63 h64 h72 h76 h78 h80 h84 h88 h102 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z6714,(R u1 Z3 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4526,(R Z7308 u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1821,Z5310,Z1821,Z1821⟩,⟨(R u113 Z2615 113),(R (R Z5793 u102 102) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3719,Z6852,(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1223 u20 20),Z4659,(R Z7633 u88 88),(R Z1223 u20 20)⟩,⟨Z2031,(R Z5512 u102 102),Z2031,Z2031⟩,⟨(R u63 Z2801 63),Z5998,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4148 u78 78),(R Z6973 u88 88),(R u65 Z441 65)⟩,⟨Z1409,(R Z5120 u78 78),Z7806,Z1409⟩,⟨(R Z2238 u108 108),(R Z5608 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2985,Z6164,Z2985,Z2985⟩⟩,⟨⟨(R Z746 u16 16),Z4349,(R Z7110 u88 88),(R Z746 u16 16)⟩,⟨(R Z1552 u78 78),Z5216,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2421 109),Z5696,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6458 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,Z6738,(R u65 Z31 65)⟩,⟨Z1111,(R Z4558 u103 103),Z7353,Z1111⟩,⟨Z1837,Z5440,Z1837,Z1837⟩,⟨(R u84 Z2664 84),(R Z5817 u103 103),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z255,Z3797,Z6890,Z255⟩,⟨Z1316,Z4704,(R Z7661 u88 88),Z1316⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z5535,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u64 Z2845 64),Z6046,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4175 u78 78),Z6995,(R (R Z511 u76 76) u78 78)⟩,⟨Z1443,(R (R Z5139 u78 78) u102 102),Z1443,Z1443⟩,⟨(R u44 Z2263 44),(R Z5629 u103 103),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3009,Z6214,Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4392 u103 103),Z7150,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5241,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),(R Z5718 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6500,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,Z6769,(R u65 Z65 65)⟩,⟨(R Z1144 u88 88),Z4584,Z7493,(R Z1144 u88 88)⟩,⟨(R Z1869 u108 108),(R Z5464 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2726 113),Z5844,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3855,Z6911,(R u8 Z307 8)⟩,⟨Z1347,(R Z5069 u78 78),Z7699,Z1347⟩,⟨(R u44 Z2151 44),(R Z5557 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2869,Z6078,Z2869,Z2869⟩⟩,⟨⟨(R Z559 u76 76),Z4211,Z7028,(R Z559 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5158 u78 78) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5653,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3051 u127 127),Z6284,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z927,Z4443,Z7224,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5264,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z5739,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3319,Z6556,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R Z6825 u88 88),(R u1 Z102 1)⟩,⟨Z1193,(R Z4615 u102 102),Z7534,Z1193⟩,⟨Z1950,(R Z5485 u103 103),Z1950,Z1950⟩,⟨Z2764,Z5960,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z359 8),Z3886,(R Z6947 u88 88),(R u8 Z359 8)⟩,⟨Z1381,(R Z5102 u78 78),Z7742,Z1381⟩,⟨Z2189,Z5581,Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z6120,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4248,Z7064,(R (R u12 Z586 12) u16 16)⟩,⟨Z1500,(R Z5176 u78 78),Z1500,Z1500⟩,⟨(R u45 Z2339 45),(R Z5673 u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3067,Z6412,Z3067,Z3067⟩⟩,⟨⟨Z980,Z4487,Z7255,Z980⟩,⟨Z1765,(R Z5283 u102 102),Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R Z5765 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3437,Z6620,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z6720,(R u65 Z19 65)⟩,⟨Z1065,Z4531,Z7314,Z1065⟩,⟨Z1825,Z5424,Z1825,Z1825⟩,⟨Z2628,(R Z5798 u102 102),Z2628,Z2628⟩⟩,⟨⟨Z194,Z3735,Z6858,Z194⟩,⟨(R u29 Z1266 29),Z4664,(R Z7638 u88 88),(R u29 Z1266 29)⟩,⟨(R u8 Z2037 8),Z5519,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2817,Z6012,Z2817,Z2817⟩⟩,⟨⟨Z459,(R (R Z4155 u78 78) u102 102),(R Z6978 u88 88),Z459⟩,⟨Z1413,(R Z5124 u78 78),Z7833,Z1413⟩,⟨(R u44 Z2243 44),Z5614,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2989,Z6184,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z756 80),Z4356,(R Z7116 u88 88),(R u80 Z756 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5225,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u80 Z2470 80),Z5702,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3169 64),(R Z6470 u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,Z6744,(R u1 Z36 1)⟩,⟨Z1119,Z4563,Z7362,Z1119⟩,⟨Z1848,Z5448,Z1848,Z1848⟩,⟨(R u84 Z2669 84),(R Z5824 u103 103),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u8 Z262 8),Z3813,Z6895,(R u8 Z262 8)⟩,⟨Z1323,Z4716,(R Z7673 u88 88),Z1323⟩,⟨(R u45 Z2084 45),(R Z5542 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2849 64),(R Z6053 u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4180 u78 78),Z7003,(R u12 Z516 12)⟩,⟨(R u84 Z1450 84),(R Z5144 u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2303 45),Z5634,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3028,Z6244,Z3028,Z3028⟩⟩,⟨⟨Z883,Z4408,Z7175,Z883⟩,⟨(R u64 Z1624 64),Z5248,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2516 113),(R Z5723 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6516,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,Z6777,(R u65 Z69 65)⟩,⟨Z1148,(R Z4595 u102 102),(R Z7504 u88 88),Z1148⟩,⟨(R u45 Z1885 45),Z5470,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2744,Z5850,Z2744,Z2744⟩⟩,⟨⟨Z320,Z3868,Z6915,Z320⟩,⟨Z1354,(R Z5089 u78 78),Z7707,Z1354⟩,⟨Z2171,(R Z5562 u103 103),Z2171,Z2171⟩,⟨(R (R Z2890 u88 88) u128 128),Z6084,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4218 u102 102),(R Z7041 u88 88),(R Z563 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z5162 u78 78) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z5659,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u44 Z3055 44),(R Z6354 u88 88),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z957 u20 20),Z4450,(R Z7230 u88 88),(R Z957 u20 20)⟩,⟨Z1730,(R Z5269 u103 103),Z1730,Z1730⟩,⟨(R u113 Z2549 113),Z5745,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3327,Z6578,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,Z6831,(R u65 Z116 65)⟩,⟨(R Z1197 u88 88),(R Z4627 u103 103),Z7543,(R Z1197 u88 88)⟩,⟨Z1989,Z5492,Z1989,Z1989⟩,⟨Z2775,Z5974,Z2775,Z2775⟩⟩,⟨⟨(R u8 Z366 8),(R Z4123 u78 78),Z6951,(R u8 Z366 8)⟩,⟨Z1385,(R (R Z5106 u78 78) u102 102),Z7746,Z1385⟩,⟨(R u44 Z2199 44),Z5588,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2959,Z6128,Z2959,Z2959⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4322,Z7084,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5183 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z5677 u102 102),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6428,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u84 Z1019 84),Z4500,Z7263,(R u84 Z1019 84)⟩,⟨Z1789,(R Z5289 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z5772,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3455,Z6660,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,Z6725,(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z4539,(R Z7332 u88 88),(R u93 Z1082 93)⟩,⟨(R u44 Z1829 44),Z5428,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2652 u20 20),(R Z5804 u102 102),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z6870,(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),Z4683,(R Z7644 u88 88),(R u93 Z1287 93)⟩,⟨(R u8 Z2045 8),(R Z5524 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2836 u103 103),Z6020,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4163 u78 78),Z6983,(R u12 Z475 12)⟩,⟨(R u12 Z1419 12),(R (R Z5129 u78 78) u102 102),Z7846,(R u12 Z1419 12)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5619 u102 102),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2994,Z6190,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z813 80),Z4364,Z7129,(R u80 Z813 80)⟩,⟨(R u29 Z1567 29),Z5229,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2492 49),(R Z5709 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3205 u128 128),(R Z6478 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3568,Z6754,(R u1 Z41 1)⟩,⟨Z1128,Z4574,Z7373,Z1128⟩,⟨Z1856,Z5454,Z1856,Z1856⟩,⟨(R u84 Z2673 84),(R Z5829 u103 103),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3830,Z6901,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1329,(R Z5059 u78 78),(R Z7679 u88 88),Z1329⟩,⟨(R u109 Z2116 109),Z5547,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2854 64),Z6060,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z528,Z4194,Z7010,Z528⟩,⟨(R Z1462 u76 76),(R (R Z5149 u78 78) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2314 109),Z5640,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3035,Z6252,Z3035,Z3035⟩⟩,⟨⟨Z908,Z4422,Z7182,Z908⟩,⟨(R (R Z1654 u88 88) u128 128),Z5252,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2521 113),(R Z5729 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z6534,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z6810,Z88⟩,⟨Z1155,(R Z4604 u102 102),(R Z7510 u88 88),Z1155⟩,⟨Z1936,(R Z5475 u102 102),Z1936,Z1936⟩,⟨Z2751,Z5860,Z2751,Z2751⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3877,Z6921,(R (R Z348 u72 72) u103 103)⟩,⟨Z1358,(R (R Z5093 u78 78) u102 102),Z7721,Z1358⟩,⟨Z2181,Z5569,Z2181,Z2181⟩,⟨(R u49 Z2895 49),Z6092,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4227,Z7049,(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1492 93),(R (R Z5167 u78 78) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),(R Z5664 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3059 64),Z6370,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z962,Z4462,Z7240,Z962⟩,⟨Z1737,Z5273,Z1737,Z1737⟩,⟨(R u113 Z2553 113),(R (R Z5753 u102 102) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3337,Z6586,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,Z6842,(R u65 Z126 65)⟩,⟨Z1203,(R Z4639 u103 103),(R Z7567 u88 88),Z1203⟩,⟨Z1996,Z5497,Z1996,Z1996⟩,⟨(R Z2783 u102 102),(R Z5982 u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4134 u78 78),Z6957,(R (R u8 Z375 8) u16 16)⟩,⟨Z1394,(R Z5110 u78 78),Z7771,Z1394⟩,⟨Z2230,Z5598,Z2230,Z2230⟩,⟨Z2970,Z6136,Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4332,Z7089,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5188 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2393 45),(R Z5683 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3087,Z6436,Z3087,Z3087⟩⟩,⟨⟨(R u84 Z1029 84),Z4508,Z7270,(R u84 Z1029 84)⟩,⟨(R Z1812 u103 103),Z5294,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),Z5780,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3462,Z6676,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3533,Z6731,(R u65 Z27 65)⟩,⟨Z1096,Z4547,(R Z7341 u88 88),Z1096⟩,⟨(R u44 Z1833 44),(R Z5434 u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2660,(R Z5809 u102 102),Z2660,Z2660⟩⟩,⟨⟨Z244,Z3774,Z6885,Z244⟩,⟨Z1307,Z4696,(R Z7655 u88 88),Z1307⟩,⟨(R u8 Z2050 8),Z5529,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2840,Z6033,Z2840,Z2840⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4170 u78 78),Z6989,(R (R Z507 u76 76) u78 78)⟩,⟨(R u12 Z1432 12),(R Z5134 u78 78),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z5625 u103 103),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2998,Z6200,Z2998,Z2998⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4380,Z7143,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1581 93),Z5237,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z5713,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3209,(R Z6484 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z6760,(R u1 Z45 1)⟩,⟨Z1140,Z4579,Z7395,Z1140⟩,⟨(R Z1865 u108 108),Z5458,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2708 113),(R Z5835 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3848,Z6906,(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1336,(R (R Z5065 u78 78) u103 103),Z7691,Z1336⟩,⟨Z2133,(R Z5553 u102 102),Z2133,Z2133⟩,⟨Z2859,Z6068,Z2859,Z2859⟩⟩,⟨⟨Z554,Z4202,Z7014,Z554⟩,⟨(R u29 Z1473 29),(R Z5153 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z5645,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3047 u127 127),Z6272,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u84 Z923 84),Z4432,Z7207,(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5258,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z5734,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 Z3279 64),Z6548,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R Z6820 u88 88),(R u1 Z92 1)⟩,⟨Z1167,(R Z4610 u102 102),Z7523,Z1167⟩,⟨Z1945,(R Z5479 u102 102),Z1945,Z1945⟩,⟨Z2755,Z5869,Z2755,Z2755⟩⟩,⟨⟨(R Z352 u103 103),Z3881,Z6927,(R Z352 u103 103)⟩,⟨Z1369,(R Z5097 u78 78),Z7736,Z1369⟩,⟨(R Z2185 u108 108),Z5575,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2927 113),Z6106,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4242,Z7058,(R u12 Z579 12)⟩,⟨(R u93 Z1496 93),(R Z5172 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),Z5668,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3063 64),Z6386,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u84 Z970 84),Z4474,Z7248,(R u84 Z970 84)⟩,⟨(R Z1760 u102 102),(R Z5278 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2557 113),(R Z5758 u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3393,Z6608,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,Z6846,(R u65 Z130 65)⟩,⟨(R u8 Z1211 8),(R Z4644 u103 103),Z7588,(R u8 Z1211 8)⟩,⟨Z2001,Z5503,Z2001,Z2001⟩,⟨Z2787,Z5990,Z2787,Z2787⟩⟩,⟨⟨Z406,(R Z4142 u78 78),Z6965,Z406⟩,⟨Z1405,(R Z5116 u78 78),Z7785,Z1405⟩,⟨Z2234,Z5602,Z2234,Z2234⟩,⟨Z2978,Z6150,Z2978,Z2978⟩⟩,⟨⟨(R Z695 u16 16),(R Z4340 u103 103),(R Z7095 u88 88),(R Z695 u16 16)⟩,⟨(R u93 Z1530 93),Z5212,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2397 45),Z5690,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6450 u88 88),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R Z4518 u102 102),Z7284,(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1817 u103 103),Z5300,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),Z5786,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3467,Z6692,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,Z6715,(R u1 Z6 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4527,Z7309,(R (R u84 Z1041 84) u88 88)⟩,⟨Z1822,Z5421,Z1822,Z1822⟩,⟨(R u113 Z2616 113),(R (R Z5794 u102 102) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3726,Z6853,(R u84 Z177 84)⟩,⟨Z1254,Z4660,(R Z7634 u88 88),Z1254⟩,⟨Z2032,(R Z5513 u103 103),Z2032,Z2032⟩,⟨Z2803,Z6006,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z446 65),(R Z4150 u78 78),(R Z6974 u88 88),(R u65 Z446 65)⟩,⟨Z1410,(R Z5121 u78 78),Z7808,Z1410⟩,⟨(R Z2239 u108 108),Z5610,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2986,Z6170,Z2986,Z2986⟩⟩,⟨⟨(R Z747 u16 16),Z4350,(R Z7112 u88 88),(R Z747 u16 16)⟩,⟨Z1553,Z5218,Z1553,Z1553⟩,⟨Z2435,Z5698,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6460 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,Z6739,(R u65 Z32 65)⟩,⟨Z1114,(R Z4559 u103 103),Z7354,Z1114⟩,⟨(R u44 Z1838 44),Z5441,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2665,(R Z5819 u103 103),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z258 8),Z3799,Z6891,(R u8 Z258 8)⟩,⟨Z1317,Z4710,(R Z7662 u88 88),Z1317⟩,⟨(R (R Z2081 u72 72) u103 103),Z5536,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2846,Z6048,Z2846,Z2846⟩⟩,⟨⟨Z512,(R Z4176 u78 78),Z6996,Z512⟩,⟨(R u84 Z1444 84),(R (R Z5140 u78 78) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2297 45),(R Z5630 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3015,Z6218,Z3015,Z3015⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4394,Z7159,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5243,Z1606,Z1606⟩,⟨(R u113 Z2513 113),(R Z5719 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z6504,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z6770,(R u65 Z66 65)⟩,⟨(R Z1145 u88 88),(R (R Z4591 u102 102) u103 103),(R Z7501 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1870 u108 108),(R Z5465 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,Z5845,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z308 8),Z3857,Z6912,(R u8 Z308 8)⟩,⟨Z1348,(R Z5070 u78 78),Z7701,Z1348⟩,⟨Z2156,(R Z5559 u103 103),Z2156,Z2156⟩,⟨Z2872,Z6080,Z2872,Z2872⟩⟩,⟨⟨(R Z560 u76 76),Z4214,Z7029,(R Z560 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5159 u78 78) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R Z5654 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,Z6288,Z3052,Z3052⟩⟩,⟨⟨Z934,Z4446,(R Z7227 u88 88),Z934⟩,⟨Z1712,Z5265,Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z5740,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3320,Z6560,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R Z6826 u88 88),(R u1 Z103 1)⟩,⟨Z1194,(R Z4616 u102 102),Z7540,Z1194⟩,⟨Z1980,(R Z5486 u103 103),Z1980,Z1980⟩,⟨Z2769,Z5962,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z360 8),Z3888,Z6948,(R u8 Z360 8)⟩,⟨Z1382,(R Z5103 u78 78),Z7743,Z1382⟩,⟨(R u44 Z2196 44),Z5582,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2942,(R Z6122 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z618,Z4314,Z7066,Z618⟩,⟨(R u29 Z1501 29),(R Z5179 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R Z5674 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u44 Z3068 44),Z6414,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z988,Z4491,Z7257,Z988⟩,⟨Z1770,(R Z5285 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2577 49),(R Z5766 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3451,Z6624,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,Z6721,(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z4534,(R Z7320 u88 88),(R u93 Z1070 93)⟩,⟨(R u44 Z1826 44),Z5425,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2649,(R Z5799 u102 102),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z195 1),Z3738,Z6859,(R u1 Z195 1)⟩,⟨(R u29 Z1267 29),Z4666,(R Z7640 u88 88),(R u29 Z1267 29)⟩,⟨(R u8 Z2039 8),Z5521,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2820,Z6014,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4156 u78 78) u102 102),(R Z6979 u88 88),(R u12 Z471 12)⟩,⟨Z1414,(R Z5125 u78 78),Z7835,Z1414⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5615,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2991,(R Z6186 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z758 80),Z4358,Z7120,(R u80 Z758 80)⟩,⟨(R u29 Z1564 29),(R Z5226 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2476 80),Z5703,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3171 64),(R Z6472 u88 88),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,Z6748,(R u1 Z37 1)⟩,⟨Z1120,Z4564,Z7364,Z1120⟩,⟨Z1850,Z5449,Z1850,Z1850⟩,⟨(R u84 Z2670 84),(R Z5825 u103 103),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u8 Z263 8),Z3816,Z6896,(R u8 Z263 8)⟩,⟨Z1324,Z4722,(R Z7674 u88 88),Z1324⟩,⟨(R u45 Z2089 45),(R Z5543 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2850,(R Z6054 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u12 Z518 12),(R Z4182 u78 78),Z7004,(R u12 Z518 12)⟩,⟨Z1452,(R Z5145 u78 78),Z1452,Z1452⟩,⟨(R u45 Z2306 45),Z5635,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3029,(R Z6246 u88 88),Z3029,Z3029⟩⟩,⟨⟨(R Z905 u20 20),Z4410,(R Z7176 u88 88),(R Z905 u20 20)⟩,⟨(R Z1627 u16 16),(R Z5249 u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2517 113),(R Z5725 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z6520,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R Z6794 u88 88),(R u65 Z70 65)⟩,⟨Z1149,(R Z4599 u102 102),(R Z7506 u88 88),Z1149⟩,⟨(R u109 Z1917 109),Z5471,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2748,Z5855,Z2748,Z2748⟩⟩,⟨⟨Z340,Z3874,Z6918,Z340⟩,⟨Z1355,(R Z5090 u78 78),Z7708,Z1355⟩,⟨Z2172,(R Z5563 u103 103),Z2172,Z2172⟩,⟨(R (R Z2891 u88 88) u128 128),Z6086,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z564,(R Z4219 u102 102),Z7042,Z564⟩,⟨(R u93 Z1489 93),(R (R Z5163 u78 78) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z5660,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3056,(R Z6356 u88 88),Z3056,Z3056⟩⟩,⟨⟨(R Z958 u20 20),Z4451,(R Z7234 u88 88),(R Z958 u20 20)⟩,⟨Z1733,Z5270,Z1733,Z1733⟩,⟨(R u113 Z2550 113),Z5747,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3328,Z6580,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,Z6835,(R u65 Z117 65)⟩,⟨(R Z1198 u88 88),(R Z4631 u103 103),Z7544,(R Z1198 u88 88)⟩,⟨Z1990,Z5494,Z1990,Z1990⟩,⟨Z2778,Z5978,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z369 8),(R Z4130 u78 78),Z6953,(R u8 Z369 8)⟩,⟨Z1388,(R (R Z5107 u78 78) u103 103),Z7757,Z1388⟩,⟨Z2209,Z5591,Z2209,Z2209⟩,⟨Z2962,Z6130,Z2962,Z2962⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4326,Z7085,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1506 29),(R Z5184 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,(R Z5678 u102 102),Z2382,Z2382⟩,⟨(R u44 Z3072 44),Z6430,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u84 Z1023 84),Z4502,Z7266,(R u84 Z1023 84)⟩,⟨Z1791,(R Z5290 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2588 49),Z5775,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3456,Z6664,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,Z6726,(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z4542,(R Z7333 u88 88),(R u93 Z1083 93)⟩,⟨Z1830,Z5429,Z1830,Z1830⟩,⟨(R Z2653 u20 20),(R Z5805 u102 102),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,Z6872,(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z4686,(R Z7646 u88 88),(R u93 Z1292 93)⟩,⟨(R u8 Z2046 8),Z5526,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6022,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z478,(R Z4166 u78 78),Z6984,Z478⟩,⟨(R u12 Z1423 12),(R (R Z5130 u78 78) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u44 Z2253 44),(R Z5620 u102 102),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2995,Z6192,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4370,Z7131,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5231,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2505 49),Z5710,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3206 u128 128),(R Z6480 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,Z6755,(R u1 Z42 1)⟩,⟨Z1131,Z4575,Z7375,Z1131⟩,⟨Z1857,(R Z5455 u102 102),Z1857,Z1857⟩,⟨(R u84 Z2674 84),(R Z5830 u103 103),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3839,Z6903,(R (R Z296 u72 72) u102 102)⟩,⟨Z1330,(R Z5062 u78 78),(R Z7680 u88 88),Z1330⟩,⟨(R u109 Z2121 109),Z5548,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2855 64),Z6062,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z531,Z4195,Z7011,Z531⟩,⟨(R u29 Z1468 29),(R Z5150 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z5641,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3041,Z6256,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z920 84),Z4426,Z7202,(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5254,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R Z5730 u103 103),Z2522,Z2522⟩,⟨(R u64 Z3275 64),Z6536,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,Z6812,(R u1 Z89 1)⟩,⟨Z1158,(R Z4606 u102 102),Z7513,Z1158⟩,⟨Z1937,(R Z5476 u102 102),Z1937,Z1937⟩,⟨Z2752,Z5863,Z2752,Z2752⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3878,Z6922,(R (R Z349 u72 72) u103 103)⟩,⟨Z1359,(R (R Z5094 u78 78) u103 103),Z7725,Z1359⟩,⟨Z2182,Z5570,Z2182,Z2182⟩,⟨(R u49 Z2901 49),Z6094,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u12 Z573 12),Z4231,Z7054,(R u12 Z573 12)⟩,⟨(R u93 Z1493 93),(R (R Z5168 u78 78) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z5665,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u44 Z3060 44),Z6372,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u84 Z967 84),Z4463,Z7243,(R u84 Z967 84)⟩,⟨Z1753,Z5274,Z1753,Z1753⟩,⟨(R u113 Z2554 113),(R Z5754 u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3339,Z6588,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,Z6843,(R u65 Z127 65)⟩,⟨(R u8 Z1204 8),(R Z4640 u103 103),(R Z7569 u88 88),(R u8 Z1204 8)⟩,⟨Z1998,Z5499,Z1998,Z1998⟩,⟨(R Z2784 u102 102),(R Z5984 u88 88),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4136 u78 78),(R Z6959 u88 88),(R (R u8 Z377 8) u16 16)⟩,⟨Z1395,(R Z5111 u78 78),Z7772,Z1395⟩,⟨Z2231,(R Z5599 u102 102),Z2231,Z2231⟩,⟨Z2973,Z6138,Z2973,Z2973⟩⟩,⟨⟨(R Z692 u16 16),(R Z4334 u102 102),Z7091,(R Z692 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5190 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5684 u103 103),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3093,Z6440,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1030 84),Z4514,Z7279,(R u84 Z1030 84)⟩,⟨(R Z1813 u103 103),Z5295,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),Z5781,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3463,Z6678,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,Z6732,(R u65 Z28 65)⟩,⟨Z1101,Z4548,Z7344,Z1101⟩,⟨Z1834,Z5436,Z1834,Z1834⟩,⟨(R u84 Z2661 84),(R Z5811 u102 102),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z247,Z3793,Z6887,Z247⟩,⟨Z1309,Z4698,(R Z7656 u88 88),Z1309⟩,⟨Z2073,Z5530,Z2073,Z2073⟩,⟨Z2841,Z6034,Z2841,Z2841⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4171 u78 78),Z6990,(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1435 u20 20),(R Z5135 u78 78),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5626 u103 103),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2999,Z6202,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4384,Z7146,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),(R Z5238 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z5714,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z6486 u88 88),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3577,Z6762,(R u65 Z62 65)⟩,⟨Z1141,Z4580,(R Z7489 u88 88),Z1141⟩,⟨(R Z1866 u108 108),Z5460,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2713 113),Z5839,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z3850,Z6907,Z300⟩,⟨Z1337,(R Z5066 u78 78),Z7692,Z1337⟩,⟨Z2136,(R Z5554 u102 102),Z2136,Z2136⟩,⟨(R u64 Z2860 64),Z6070,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z555,Z4203,Z7022,Z555⟩,⟨(R u29 Z1474 29),(R Z5154 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z5647,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3048 u127 127),Z6274,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4434 u102 102),Z7212,(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5259 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z5735,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u64 Z3290 64),Z6550,(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R Z6821 u88 88),(R u1 Z99 1)⟩,⟨Z1169,(R Z4611 u102 102),Z7525,Z1169⟩,⟨Z1946,(R Z5482 u103 103),Z1946,Z1946⟩,⟨Z2756,Z5954,Z2756,Z2756⟩⟩,⟨⟨(R u8 Z354 8),Z3882,Z6928,(R u8 Z354 8)⟩,⟨Z1370,(R Z5098 u78 78),Z7737,Z1370⟩,⟨(R Z2186 u108 108),Z5577,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2928 113),Z6108,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4243,Z7059,(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1497 93),(R Z5173 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z5669,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u44 Z3064 44) 64),(R Z6402 u88 88),(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4478 u102 102),Z7249,(R u84 Z971 84)⟩,⟨(R Z1761 u102 102),(R Z5279 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2558 113),(R Z5759 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3395,Z6610,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z6848,Z141⟩,⟨(R u8 Z1215 8),Z4651,Z7589,(R u8 Z1215 8)⟩,⟨Z2002,Z5504,Z2002,Z2002⟩,⟨(R u63 Z2795 63),Z5992,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4143 u78 78),Z6966,(R u1 Z415 1)⟩,⟨Z1406,(R Z5117 u78 78),Z7789,Z1406⟩,⟨Z2235,Z5604,Z2235,Z2235⟩,⟨Z2979,Z6154,Z2979,Z2979⟩⟩,⟨⟨Z696,Z4342,(R Z7107 u88 88),Z696⟩,⟨(R u93 Z1531 93),(R Z5213 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5691,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R Z3102 u108 108),(R Z6452 u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z4519 u102 102),Z7285,(R (R u84 Z1037 84) u88 88)⟩,⟨Z1818,Z5301,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R (R Z5789 u102 102) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3488,Z6696,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3496,Z6718,(R u1 Z11 1)⟩,⟨Z1042,Z4528,Z7311,Z1042⟩,⟨(R u44 Z1823 44),(R Z5422 u102 102),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2617 113),(R Z5796 u102 102),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3729,Z6854,(R u84 Z183 84)⟩,⟨(R u29 Z1255 29),Z4662,(R Z7635 u88 88),(R u29 Z1255 29)⟩,⟨Z2033,Z5516,Z2033,Z2033⟩,⟨(R u63 Z2804 63),Z6008,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4151 u78 78),(R Z6976 u88 88),(R u65 Z447 65)⟩,⟨Z1411,(R Z5122 u78 78),Z7810,Z1411⟩,⟨(R Z2240 u108 108),Z5611,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2987,Z6172,Z2987,Z2987⟩⟩,⟨⟨(R Z748 u16 16),Z4351,(R Z7113 u88 88),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),Z5219,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z5699,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6462 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,Z6740,(R u65 Z34 65)⟩,⟨Z1116,(R Z4560 u103 103),Z7356,Z1116⟩,⟨Z1845,Z5444,Z1845,Z1845⟩,⟨(R u84 Z2667 84),(R Z5820 u103 103),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u8 Z260 8),Z3800,Z6892,(R u8 Z260 8)⟩,⟨Z1321,Z4712,(R Z7663 u88 88),Z1321⟩,⟨(R (R Z2082 u72 72) u102 102),Z5538,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2847,Z6050,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z513 12),(R Z4178 u78 78),Z6999,(R u12 Z513 12)⟩,⟨Z1446,(R Z5141 u78 78),Z1446,Z1446⟩,⟨(R u45 Z2299 45),Z5632,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u63 Z3018 63),Z6228,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4399,Z7163,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1615 64),Z5244,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u113 Z2514 113),(R Z5721 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z6512,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z6771,(R u65 Z67 65)⟩,⟨Z1146,(R (R Z4592 u102 102) u103 103),(R Z7502 u88 88),Z1146⟩,⟨Z1871,Z5466,Z1871,Z1871⟩,⟨Z2734,Z5847,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z309 8),Z3861,Z6913,(R u8 Z309 8)⟩,⟨Z1349,(R Z5071 u78 78),Z7703,Z1349⟩,⟨Z2161,(R Z5560 u103 103),Z2161,Z2161⟩,⟨Z2878,Z6081,Z2878,Z2878⟩⟩,⟨⟨(R Z561 u76 76),Z4215,Z7037,(R Z561 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z5160 u78 78) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R Z5655 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3053 64),Z6350,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z936,Z4447,(R Z7228 u88 88),Z936⟩,⟨Z1723,Z5266,Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z5741,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,Z6564,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R Z6827 u88 88),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),(R Z4623 u103 103),Z7541,(R Z1195 u88 88)⟩,⟨Z1983,Z5490,Z1983,Z1983⟩,⟨Z2771,Z5966,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z363 8),Z3935,Z6949,(R u8 Z363 8)⟩,⟨Z1383,(R Z5104 u78 78),Z7744,Z1383⟩,⟨(R u44 Z2197 44),Z5584,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2946,(R Z6124 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4316,Z7082,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5180 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),(R Z5675 u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6416,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u84 Z1017 84),Z4494,Z7259,(R u84 Z1017 84)⟩,⟨Z1786,(R Z5286 u103 103),Z1786,Z1786⟩,⟨(R u49 Z2578 49),Z5770,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3452,Z6654,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z6722,(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z4537,Z7321,(R u93 Z1076 93)⟩,⟨(R u44 Z1827 44),Z5426,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2650 u20 20),(R Z5800 u102 102),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z218,Z3741,Z6860,Z218⟩,⟨(R u93 Z1281 93),Z4667,(R Z7641 u88 88),(R u93 Z1281 93)⟩,⟨(R u8 Z2040 8),Z5522,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6016,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4159 u78 78) u103 103),(R Z6980 u88 88),(R u12 Z472 12)⟩,⟨(R u12 Z1416 12),(R Z5127 u78 78),Z7840,(R u12 Z1416 12)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z5617 u102 102) u103 103),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2992,(R Z6188 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z759 80),Z4360,Z7124,(R u80 Z759 80)⟩,⟨(R u29 Z1565 29),(R Z5227 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5705,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3183 u61 61),(R Z6474 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R Z6752 u88 88),(R u1 Z38 1)⟩,⟨Z1121,Z4567,Z7368,Z1121⟩,⟨Z1851,Z5450,Z1851,Z1851⟩,⟨Z2671,(R Z5826 u103 103),Z2671,Z2671⟩⟩,⟨⟨Z267,Z3823,Z6897,Z267⟩,⟨Z1327,Z4724,(R Z7675 u88 88),Z1327⟩,⟨(R u109 Z2110 109),Z5544,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2851 64),(R Z6056 u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4183 u78 78),Z7005,(R u12 Z519 12)⟩,⟨(R u84 Z1454 84),(R Z5146 u78 78),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5636,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3033,(R Z6248 u88 88),Z3033,Z3033⟩⟩,⟨⟨(R Z906 u20 20),Z4414,Z7177,(R Z906 u20 20)⟩,⟨(R u80 Z1638 80),(R Z5250 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2518 113),(R Z5726 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6524,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z6798,(R u65 Z71 65)⟩,⟨Z1151,(R Z4602 u102 102),(R Z7508 u88 88),Z1151⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5473 u102 102) u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2749,Z5857,Z2749,Z2749⟩⟩,⟨⟨Z343,Z3875,Z6919,Z343⟩,⟨Z1356,(R Z5091 u78 78),Z7709,Z1356⟩,⟨Z2179,(R Z5564 u103 103),Z2179,Z2179⟩,⟨(R (R Z2892 u88 88) u128 128),Z6088,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4223 u103 103),Z7045,(R u12 Z567 12)⟩,⟨(R u93 Z1490 93),(R (R Z5165 u78 78) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z5661,Z2329,Z2329⟩,⟨(R u64 Z3057 64),Z6362,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4454,Z7238,(R Z959 u20 20)⟩,⟨Z1735,Z5271,Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z5748,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3333,Z6582,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,Z6839,(R u65 Z118 65)⟩,⟨(R Z1199 u88 88),(R Z4635 u103 103),Z7553,(R Z1199 u88 88)⟩,⟨Z1994,Z5495,Z1994,Z1994⟩,⟨(R Z2781 u102 102),Z5980,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4131 u78 78),Z6954,(R u8 Z372 8)⟩,⟨Z1391,(R Z5108 u78 78),Z7761,Z1391⟩,⟨Z2215,Z5593,Z2215,Z2215⟩,⟨Z2965,Z6132,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4327,Z7086,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5185 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2384 45),(R Z5681 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3080,Z6432,Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1024 84),Z4504,Z7268,(R u84 Z1024 84)⟩,⟨Z1799,Z5292,Z1799,Z1799⟩,⟨(R u49 Z2589 49),Z5776,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3458,Z6668,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,Z6727,(R u65 Z25 65)⟩,⟨Z1091,Z4544,(R Z7334 u88 88),Z1091⟩,⟨Z1831,Z5432,Z1831,Z1831⟩,⟨(R Z2654 u20 20),(R Z5807 u102 102),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z6876,(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z4687,(R Z7652 u88 88),(R u93 Z1293 93)⟩,⟨(R u8 Z2048 8),Z5527,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6024,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z495,(R Z4167 u78 78),Z6986,Z495⟩,⟨(R u12 Z1425 12),(R Z5132 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z5621 u102 102),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2996,Z6196,Z2996,Z2996⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4374,Z7137,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5232,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2506 113),Z5711,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3207 u128 128),(R Z6481 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,Z6756,(R u1 Z43 1)⟩,⟨Z1138,Z4576,Z7386,Z1138⟩,⟨Z1860,(R Z5456 u103 103),Z1860,Z1860⟩,⟨Z2675,(R Z5832 u103 103),Z2675,Z2675⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3843,Z6904,(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1332,(R Z5063 u78 78),Z7688,Z1332⟩,⟨(R u109 Z2122 109),Z5549,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2857 64),Z6064,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z550,Z4196,Z7012,Z550⟩,⟨(R u29 Z1469 29),(R Z5151 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z5643,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,Z6260,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z921 84),Z4427,(R Z7203 u88 88),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5255,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z5732,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 Z3277 64),Z6538,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,(R Z6818 u88 88),(R u1 Z90 1)⟩,⟨Z1160,(R Z4607 u102 102),Z7514,Z1160⟩,⟨Z1940,(R Z5477 u102 102),Z1940,Z1940⟩,⟨Z2753,Z5864,Z2753,Z2753⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3879,Z6924,(R (R Z350 u72 72) u103 103)⟩,⟨Z1360,(R Z5095 u78 78),Z7733,Z1360⟩,⟨(R Z2183 u108 108),Z5573,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2916 u61 61),Z6096,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4234,(R Z7056 u88 88),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1494 93),(R (R Z5169 u78 78) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z5666,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3061,Z6382,Z3061,Z3061⟩⟩,⟨⟨(R u84 Z968 84),Z4464,Z7244,(R u84 Z968 84)⟩,⟨Z1754,Z5275,Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R Z5755 u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3361,Z6592,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3679,Z6844,(R u65 Z128 65)⟩,⟨Z1205,(R Z4642 u103 103),(R Z7570 u88 88),Z1205⟩,⟨Z1999,Z5500,Z1999,Z1999⟩,⟨(R Z2785 u102 102),Z5986,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4138 u78 78),Z6961,(R (R u8 Z378 8) u16 16)⟩,⟨Z1396,(R Z5112 u78 78),Z7773,Z1396⟩,⟨Z2232,(R Z5600 u103 103),Z2232,Z2232⟩,⟨Z2975,Z6146,Z2975,Z2975⟩⟩,⟨⟨(R Z693 u16 16),(R Z4336 u102 102),Z7092,(R Z693 u16 16)⟩,⟨(R u93 Z1527 93),Z5208,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R Z5685 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6444,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z1031 84),Z4515,Z7280,(R u84 Z1031 84)⟩,⟨(R Z1814 u103 103),Z5296,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),Z5783,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3464,Z6680,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3538,(R Z6736 u88 88),(R u65 Z29 65)⟩,⟨Z1107,(R Z4555 u102 102),Z7345,Z1107⟩,⟨(R u44 Z1835 44),Z5437,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2662,(R Z5812 u102 102),Z2662,Z2662⟩⟩,⟨⟨(R u8 Z250 8),Z3794,Z6888,(R u8 Z250 8)⟩,⟨Z1311,Z4700,(R Z7657 u88 88),Z1311⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5532,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u64 Z2842 64),Z6036,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4172 u78 78),Z6992,(R Z509 u76 76)⟩,⟨Z1440,(R Z5136 u78 78),Z1440,Z1440⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z5627 u103 103),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u63 Z3005 63),Z6210,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4386 u102 102),Z7147,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5239 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z5715,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6488 u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,(R Z6767 u88 88),(R u65 Z63 65)⟩,⟨(R Z1142 u88 88),Z4582,Z7490,(R Z1142 u88 88)⟩,⟨Z1867,Z5461,Z1867,Z1867⟩,⟨(R u113 Z2714 113),Z5840,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3852,Z6908,(R u8 Z303 8)⟩,⟨Z1345,(R Z5067 u78 78),Z7695,Z1345⟩,⟨(R u44 Z2138 44),(R Z5555 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2863,Z6072,Z2863,Z2863⟩⟩,⟨⟨Z556,Z4206,Z7024,Z556⟩,⟨(R u29 Z1477 29),(R Z5155 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z5648,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3049,Z6276,Z3049,Z3049⟩⟩,⟨⟨(R u84 Z925 84),(R Z4439 u103 103),Z7216,(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5260 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z5736,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3317,Z6552,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R Z6823 u88 88),(R u1 Z100 1)⟩,⟨Z1172,(R Z4612 u102 102),Z7531,Z1172⟩,⟨Z1947,(R Z5483 u103 103),Z1947,Z1947⟩,⟨Z2757,Z5956,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z356 8),Z3884,Z6930,(R u8 Z356 8)⟩,⟨Z1374,(R Z5099 u78 78),Z7738,Z1374⟩,⟨Z2187,Z5578,Z2187,Z2187⟩,⟨(R u113 Z2933 113),Z6114,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4246,Z7060,(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1498 93),(R Z5174 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z5670,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3065 64),(R Z6404 u88 88),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u84 Z972 84),(R Z4479 u102 102),Z7251,(R u84 Z972 84)⟩,⟨Z1762,(R Z5281 u102 102),Z1762,Z1762⟩,⟨Z2574,(R Z5761 u103 103),Z2574,Z2574⟩,⟨Z3397,Z6612,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3688,Z6850,(R u12 (R u8 Z146 8) 12)⟩,⟨(R u8 Z1217 8),Z4654,Z7597,(R u8 Z1217 8)⟩,⟨Z2003,Z5506,Z2003,Z2003⟩,⟨(R u63 Z2796 63),Z5994,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4146 u78 78),(R Z6971 u88 88),(R u65 Z434 65)⟩,⟨Z1407,(R (R Z5118 u78 78) u102 102),Z7803,Z1407⟩,⟨(R Z2236 u108 108),Z5605,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2983,Z6156,Z2983,Z2983⟩⟩,⟨⟨Z724,Z4343,(R Z7108 u88 88),Z724⟩,⟨(R u93 Z1533 93),(R Z5214 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z5694,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6454 u88 88),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R Z4522 u103 103),Z7290,(R (R u84 Z1038 84) u88 88)⟩,⟨Z1819,Z5307,Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R (R Z5790 u102 102) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3489,Z6704,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z6719 u88 88),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z4530,Z7312,(R u29 Z1044 29)⟩,⟨Z1824,(R Z5423 u103 103),Z1824,Z1824⟩,⟨Z2626,(R Z5797 u102 102),Z2626,Z2626⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3733,Z6857,(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1260 29),Z4663,(R Z7637 u88 88),(R u29 Z1260 29)⟩,⟨(R u8 Z2034 8),Z5518,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u63 Z2807 63),Z6010,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z455,(R Z4152 u78 78),(R Z6977 u88 88),Z455⟩,⟨Z1412,(R Z5123 u78 78),Z7813,Z1412⟩,⟨Z2241,Z5612,Z2241,Z2241⟩,⟨Z2988,Z6182,Z2988,Z2988⟩⟩,⟨⟨(R u80 Z755 80),Z4354,(R Z7114 u88 88),(R u80 Z755 80)⟩,⟨(R u29 Z1556 29),Z5220,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5700,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3158,(R Z6464 u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3546,Z6742,Z35⟩,⟨Z1118,Z4562,Z7360,Z1118⟩,⟨Z1847,(R Z5445 u102 102),Z1847,Z1847⟩,⟨Z2668,(R Z5821 u103 103),Z2668,Z2668⟩⟩,⟨⟨(R u8 Z261 8),Z3811,Z6893,(R u8 Z261 8)⟩,⟨Z1322,Z4714,(R Z7664 u88 88),Z1322⟩,⟨Z2083,Z5540,Z2083,Z2083⟩,⟨(R u64 Z2848 64),Z6052,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4179 u78 78),Z7001,(R u12 Z515 12)⟩,⟨(R u84 Z1448 84),(R Z5142 u78 78),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2301 45),Z5633,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3023,Z6238,Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4402,Z7165,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1621 64),Z5245,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2515 113),(R Z5722 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z6514,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,Z6773,(R u65 Z68 65)⟩,⟨(R Z1147 u88 88),(R Z4594 u102 102),(R Z7503 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1873 45),Z5469,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2742,Z5848,Z2742,Z2742⟩⟩,⟨⟨(R u8 Z310 8),Z3866,Z6914,(R u8 Z310 8)⟩,⟨Z1353,(R Z5088 u78 78),Z7706,Z1353⟩,⟨Z2170,(R Z5561 u103 103),Z2170,Z2170⟩,⟨(R (R Z2888 u88 88) u128 128),Z6082,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4216,Z7039,(R Z562 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5161 u78 78) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z5657,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3054,(R Z6353 u88 88),Z3054,Z3054⟩⟩,⟨⟨Z953,Z4449,(R Z7229 u88 88),Z953⟩,⟨Z1729,(R Z5268 u102 102),Z1729,Z1729⟩,⟨(R u49 Z2532 49),Z5744,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,Z6572,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,Z6830,(R u65 Z115 65)⟩,⟨(R Z1196 u88 88),(R Z4626 u103 103),Z7542,(R Z1196 u88 88)⟩,⟨Z1984,Z5491,Z1984,Z1984⟩,⟨Z2773,Z5968,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z365 8),(R Z4122 u78 78),Z6950,(R u8 Z365 8)⟩,⟨Z1384,(R Z5105 u78 78),Z7745,Z1384⟩,⟨(R u44 Z2198 44),Z5587,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2958,Z6126,Z2958,Z2958⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,(R Z7083 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R Z5181 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2361 109),(R Z5676 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3070 64),Z6420,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u84 Z1018 84),Z4498,Z7262,(R u84 Z1018 84)⟩,⟨Z1788,(R Z5288 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2579 49),Z5771,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3454,Z6656,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,Z6723,(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z4538,Z7324,(R u93 Z1077 93)⟩,⟨Z1828,Z5427,Z1828,Z1828⟩,⟨(R Z2651 u20 20),(R Z5803 u102 102),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z6861,(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z4682,(R Z7643 u88 88),(R u93 Z1286 93)⟩,⟨(R u8 Z2043 8),(R Z5523 u102 102),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2835 u127 127),Z6018,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u12 Z473 12),(R Z4162 u78 78),Z6982,(R u12 Z473 12)⟩,⟨Z1417,(R Z5128 u78 78),Z7844,Z1417⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z5618 u102 102),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2993,Z6189,Z2993,Z2993⟩⟩,⟨⟨Z776,Z4362,Z7128,Z776⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5228,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2490 49),(R Z5708 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3202,(R Z6476 u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,Z6753,(R u1 Z39 1)⟩,⟨Z1127,Z4568,Z7371,Z1127⟩,⟨Z1854,Z5452,Z1854,Z1854⟩,⟨(R u84 Z2672 84),(R Z5828 u103 103),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3829,Z6898,(R (R Z294 u72 72) u78 78)⟩,⟨Z1328,(R Z5058 u78 78),(R Z7678 u88 88),Z1328⟩,⟨(R u109 Z2115 109),Z5545,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2853,Z6058,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z522 12),(R Z4184 u78 78),Z7006,(R u12 Z522 12)⟩,⟨(R u84 Z1457 84),(R (R Z5148 u78 78) u102 102),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2313 109),Z5639,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3034,Z6250,Z3034,Z3034⟩⟩,⟨⟨(R Z907 u20 20),Z4416,Z7180,(R Z907 u20 20)⟩,⟨(R u80 Z1644 80),Z5251,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2519 113),(R Z5728 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z6528,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3614,(R Z6806 u88 88),Z87⟩,⟨Z1154,(R Z4603 u102 102),(R Z7509 u88 88),Z1154⟩,⟨Z1931,(R Z5474 u102 102),Z1931,Z1931⟩,⟨Z2750,Z5858,Z2750,Z2750⟩⟩,⟨⟨(R Z347 u72 72),Z3876,(R Z6920 u88 88),(R Z347 u72 72)⟩,⟨Z1357,(R Z5092 u78 78),Z7710,Z1357⟩,⟨Z2180,Z5567,Z2180,Z2180⟩,⟨Z2893,Z6090,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z568 12),Z4226,Z7047,(R u12 Z568 12)⟩,⟨(R u93 Z1491 93),(R (R Z5166 u78 78) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R Z5663 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6366,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4458,Z7239,(R Z960 u20 20)⟩,⟨Z1736,Z5272,Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z5750,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3335,Z6584,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3671,Z6840,(R u65 Z125 65)⟩,⟨Z1200,(R Z4638 u103 103),Z7559,Z1200⟩,⟨Z1995,Z5496,Z1995,Z1995⟩,⟨Z2782,(R Z5981 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4132 u78 78),Z6956,(R (R u8 Z374 8) u16 16)⟩,⟨Z1392,(R Z5109 u78 78),Z7770,Z1392⟩,⟨Z2229,Z5595,Z2229,Z2229⟩,⟨Z2967,Z6134,Z2967,Z2967⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4330,Z7087,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5187 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5682 u103 103),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3082,Z6434,Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1025 84),Z4506,Z7269,(R u84 Z1025 84)⟩,⟨Z1811,Z5293,Z1811,Z1811⟩,⟨(R u49 Z2590 49),Z5777,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3460,Z6674,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,Z6729,(R u65 Z26 65)⟩,⟨Z1095,Z4546,(R Z7338 u88 88),Z1095⟩,⟨(R u44 Z1832 44),Z5433,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2659,(R Z5808 u102 102),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z239 65),Z3773,Z6884,(R u65 Z239 65)⟩,⟨Z1304,Z4694,(R Z7654 u88 88),Z1304⟩,⟨(R u8 Z2049 8),Z5528,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6030,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4169 u78 78),Z6987,(R (R Z506 u76 76) u78 78)⟩,⟨(R u12 Z1429 12),(R Z5133 u78 78),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5623 u102 102),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2997,Z6198,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4378,Z7139,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1580 93),Z5233,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z5712,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3208 u128 128),(R Z6482 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,Z6758,(R u1 Z44 1)⟩,⟨Z1139,Z4578,Z7390,Z1139⟩,⟨Z1863,Z5457,Z1863,Z1863⟩,⟨(R u49 Z2682 49),(R Z5833 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3847,(R Z6905 u88 88),(R (R Z298 u78 78) u102 102)⟩,⟨Z1333,(R (R Z5064 u78 78) u102 102),Z7689,Z1333⟩,⟨(R u109 Z2128 109),(R (R Z5551 u102 102) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2858 64),Z6066,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z551,Z4198,Z7013,Z551⟩,⟨(R u29 Z1470 29),(R Z5152 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z5644,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3046 u127 127),Z6264,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u84 Z922 84),Z4430,Z7204,(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5256,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z5733,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 Z3278 64),Z6546,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R Z6819 u88 88),(R u1 Z91 1)⟩,⟨Z1161,(R Z4608 u102 102),Z7522,Z1161⟩,⟨Z1943,(R Z5478 u102 102),Z1943,Z1943⟩,⟨Z2754,Z5866,Z2754,Z2754⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3880,Z6926,(R (R Z351 u72 72) u103 103)⟩,⟨Z1368,(R Z5096 u78 78),Z7735,Z1368⟩,⟨(R Z2184 u108 108),Z5574,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2921 113),Z6102,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4239,Z7057,(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1495 93),(R (R Z5170 u78 78) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z5667,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u44 Z3062 44),Z6384,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u84 Z969 84),Z4470,Z7245,(R u84 Z969 84)⟩,⟨(R Z1759 u102 102),(R (R Z5277 u102 102) u103 103),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2556 113),(R Z5757 u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3392,Z6596,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,Z6845,(R u65 Z129 65)⟩,⟨(R u8 Z1209 8),(R Z4643 u103 103),(R Z7576 u88 88),(R u8 Z1209 8)⟩,⟨Z2000,Z5501,Z2000,Z2000⟩,⟨(R Z2786 u102 102),Z5988,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4139 u78 78),Z6962,(R (R u8 Z379 8) u16 16)⟩,⟨Z1402,(R Z5113 u78 78),Z7774,Z1402⟩,⟨Z2233,Z5601,Z2233,Z2233⟩,⟨Z2976,Z6148,Z2976,Z2976⟩⟩,⟨⟨(R Z694 u16 16),(R Z4338 u103 103),Z7093,(R Z694 u16 16)⟩,⟨(R u93 Z1528 93),Z5211,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5689,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R Z3100 u128 128),(R Z6449 u88 88),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u84 Z1035 84),Z4516,Z7281,(R u84 Z1035 84)⟩,⟨Z1815,Z5299,Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z5784,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3465,Z6682,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3540,Z6737,(R u65 Z30 65)⟩,⟨Z1108,(R Z4556 u102 102),Z7351,Z1108⟩,⟨(R u44 Z1836 44),Z5438,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u84 Z2663 84),(R Z5814 u102 102),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u8 Z251 8),Z3795,(R Z6889 u88 88),(R u8 Z251 8)⟩,⟨Z1315,Z4702,(R Z7658 u88 88),Z1315⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5534 u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z2844,Z6038,Z2844,Z2844⟩⟩,⟨⟨(R Z510 u78 78),(R Z4174 u78 78),Z6993,(R Z510 u78 78)⟩,⟨(R u84 Z1441 84),(R Z5138 u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z5628 u103 103),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u63 Z3006 63),Z6212,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4388 u102 102),Z7148,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z5240,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),(R (R Z5717 u102 102) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6496,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,Z6768,(R u65 Z64 65)⟩,⟨(R Z1143 u88 88),Z4583,Z7492,(R Z1143 u88 88)⟩,⟨(R Z1868 u108 108),Z5462,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2719 113),Z5843,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3854,Z6909,(R u8 Z304 8)⟩,⟨Z1346,(R Z5068 u78 78),Z7697,Z1346⟩,⟨(R u44 Z2150 44),(R Z5556 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2867,Z6077,Z2867,Z2867⟩⟩,⟨⟨Z557,Z4210,Z7025,Z557⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5157 u78 78) u102 102) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2321 109),Z5650,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3050 u127 127),Z6280,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z926,Z4442,Z7219,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5261,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z5738,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3318,Z6554,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R Z6824 u88 88),(R u1 Z101 1)⟩,⟨Z1190,(R Z4614 u102 102),Z7533,Z1190⟩,⟨Z1948,(R Z5484 u103 103),Z1948,Z1948⟩,⟨Z2762,Z5958,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z357 8),Z3885,Z6946,(R u8 Z357 8)⟩,⟨Z1380,(R Z5100 u78 78),Z7739,Z1380⟩,⟨(R Z2188 u108 108),Z5579,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2934 113),Z6118,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4247,Z7062,(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1499 93),(R Z5175 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),(R (R Z5672 u102 102) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u44 Z3066 44),Z6408,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z979,Z4486,Z7254,Z979⟩,⟨(R Z1763 u102 102),(R Z5282 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2575,(R Z5764 u103 103),Z2575,Z2575⟩,⟨Z3434,Z6616,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3707,Z6851,(R u12 (R u8 Z152 8) 12)⟩,⟨(R u8 Z1221 8),Z4656,Z7625,(R u8 Z1221 8)⟩,⟨Z2030,Z5511,Z2030,Z2030⟩,⟨Z2797,Z5996,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z440 65),(R Z4147 u78 78),(R Z6972 u88 88),(R u65 Z440 65)⟩,⟨Z1408,(R (R Z5119 u78 78) u103 103),Z7804,Z1408⟩,⟨(R Z2237 u108 108),Z5606,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2984,Z6160,Z2984,Z2984⟩⟩,⟨⟨(R Z745 u16 16),Z4347,(R Z7109 u88 88),(R Z745 u16 16)⟩,⟨(R u93 Z1535 93),Z5215,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z5695,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z6456 u88 88),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4523 u103 103),Z7307,(R u84 Z1039 84)⟩,⟨(R u44 Z1820 44),Z5308,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2614 113),(R (R Z5791 u102 102) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,Z6713,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37502 ok37502)
