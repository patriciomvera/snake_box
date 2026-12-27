import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s35424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 118758396592166) (lf 57349)) (node (lf 8191210140077751713934) (lf 7084234350616960499728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 9298113870836938735660) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 891802896575283236) (lf 843877) (lf 843877))) (node (node (lf 13745036271623) (lf 3285391) (lf 8707691955289546227748) (lf 13745036271623)) (node (lf 101716168335497) (lf 6641539518842936737816) (lf 101716168335497) (lf 101716168335497)) (node (lf 1908933) (lf 963875879145553984) (lf 1908933) (lf 1908933)) (node (lf 7449976939) (lf 972885282054144068) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 1134996726496591896) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189333009) (lf 756691604051656734) (lf 26941189333009) (lf 26941189333009)) (node (lf 48933972254741) (lf 1130531058946473992) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980596) (lf 675614714117668872) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10256777027746147745798) (lf 864790095440904244) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974287270038) (lf 9297933724652820332584) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1008925627905638552) (lf 85222083657748) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3482023) (lf 108861181181966) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3342661) (lf 118759604551736) (lf 1335443)) (node (lf 95119098552453) (lf 6346436645261274316816) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 9298023799943902789678) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 1130511269750145062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001325701) (lf 3359103) (lf 1153052357631524902) (lf 92919001325701)) (node (lf 15772000427) (lf 7822194189957278826520) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 1135019264605536332) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 1044943975603830854) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854089) (lf 1134996726899245086) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466515) (lf 7084333437505344225310) (lf 1466515) (lf 1466515)) (node (lf 9002984002601856041108) (lf 10403020812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913337) (lf 972852292208689160) (lf 7986913337) (lf 7986913337))) (node (node (lf 14429708439) (lf 1008911880586788928) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 105564391079976) (lf 12416622761) (lf 12416622761)) (node (lf 2056403) (lf 1130538756333289492) (lf 2056403) (lf 2056403)) (node (lf 3490065) (lf 9932505108) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 135253218738246) (lf 11074084997)) (node (lf 11745435815) (lf 6641611572038928285712) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 9298167915131978907694) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 138001057775664) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 878300893047848976) (lf 9002983986652628320312) (lf 1155085)) (node (lf 130304812884133) (lf 7527136356769936703512) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556295) (lf 9298122900026426048596) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 1130534362850115672) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 7822284265248361283614) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415255) (lf 1130533258238197772) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436585126035516) (lf 101164465455116) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10330573028832560971784) (lf 13690830915) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548459) (lf 7895990184446622285868) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 11007123492) (lf 15101305037) (lf 15101305037)) (node (lf 3359007) (lf 1153056754470141972) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3490145) (lf 135256305746036) (lf 4764852231)) (node (lf 31338833174537) (lf 8265006115321614434320) (lf 31338833174537) (lf 31338833174537)) (node (lf 47834057990151) (lf 1135006070466002996) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 882806692436803640) (lf 6912794663) (lf 6912794663))) (node (node (lf 774698310208405636) (lf 774708756306296856) (lf 9076843038133824847960) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 1134990677303214104) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 16845438984) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 1130537662727225452) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 11544059948) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 8265096195010743402526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401625) (lf 882790748645785614) (lf 5973401625) (lf 5973401625)) (node (lf 17249042624) (lf 8560117989505461846028) (lf 17249042624) (lf 17249042624))) (node (node (lf 1269899) (lf 14362894422) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 8265006130714777223212) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 15838961772) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 7969885235038023893014) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 135251071254566) (lf 1106053)) (node (lf 352291) (lf 83572547584016) (lf 352291) (lf 352291)) (node (lf 516143) (lf 123156845821996) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 1044925283906158628) (lf 1990885) (lf 1990885))) (node (node (lf 9740061023700435124228) (lf 3375481) (lf 8781713118765142343716) (lf 9740061023700435124228)) (node (lf 128105521160357) (lf 8264852997332330070040) (lf 128105521160357) (lf 128105521160357)) (node (lf 15637979273) (lf 7896161332227578953792) (lf 15637979273) (lf 15637979273)) (node (lf 15906726091) (lf 1062957274601717828) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938927759) (lf 878297595452440606) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416605713) (lf 92369580261406) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974708232082422267924) (lf 1130534357481406472) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1135041811574325428) (lf 101164197019656) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118207768879251) (lf 963869287243235380) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 7895990182247599030312) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 882790749048438804) (lf 778323) (lf 778323)) (node (lf 3178761) (lf 130851414065166) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3293511) (lf 135252279214136) (lf 872488965)) (node (lf 125905692565637) (lf 7822176171160722800656) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197728441) (lf 954858784151945262) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 1130522264866586662) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268844169) (lf 3473791) (lf 1044943972181000240) (lf 10268844169)) (node (lf 8633859947400709554314) (lf 9297933715856727310360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 117661435084876) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 1071965573368102982) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1225005488064806924) (lf 878297596123529256) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 64325255864371) (lf 8264925058224903012382) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254343) (lf 1130494775330652172) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852597337) (lf 8707691939896383438856) (lf 7852597337) (lf 7852597337))) (node (node (lf 13745439023113) (lf 12885450816) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416524441) (lf 1008898681950814248) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956932425629850) (lf 738675561106538518) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211543) (lf 129752305074196) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 134154915053656) (lf 13221601413)) (node (lf 127004935774343) (lf 7822203192758487072784) (lf 127004935774343) (lf 127004935774343)) (node (lf 1613893) (lf 7822284277342989189172) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 138001997414448) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020038157) (lf 918841536031588368) (lf 9076843020541638803512) (lf 3020038157)) (node (lf 1062952877763674276) (lf 8265006119719660945432) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 52232104501263) (lf 123159664394326) (lf 52232104501263) (lf 52232104501263)) (node (lf 131407344877742) (lf 140754334449752) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 810742495423397932) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 9298023791147809767454) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571270) (lf 1130537656284774412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224653501) (lf 127552744914956) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 119309428007063) (lf 116559171977294) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564843) (lf 7084360466799689891884) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 1269808) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 101165136543766) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 6789149506826970382372) (lf 9597689991)) (node (lf 26940786647049) (lf 7822338300747308433424) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503909063) (lf 8265105214304626065460) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 1130522266074546232) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 878300893584719896) (lf 9076897081329353392216) (lf 918828891447050372)) (node (lf 131403384971407) (lf 9298113859841822457880) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 1130494775062216712) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 1130538762373087342) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136283269) (lf 810743601377476654) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819308711) (lf 117658348077086) (lf 12819308711) (lf 12819308711)) (node (lf 6510288921) (lf 1062934733740933134) (lf 6510288921) (lf 6510288921)) (node (lf 141304157438144) (lf 7969885229540465754124) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 156136825651212) (lf 15033720928) (lf 156136825651212) (lf 156136825651212)) (node (lf 499765) (lf 7822338316140471222316) (lf 499765) (lf 499765)) (node (lf 1585320401457348696) (lf 16375832692) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359023) (lf 101166076067876) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 13288128560) (lf 1597573)) (node (lf 1400995) (lf 6420178585559972954128) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 7896017207143898185774) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 1130537657895387172) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432583) (lf 3187075) (lf 1071947978161651750) (lf 84122371432583)) (node (lf 1044936279962468516) (lf 8264898033328603856920) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638143113) (lf 8265105220901695832128) (lf 15638143113) (lf 15638143113)) (node (lf 9224444023324234301610) (lf 1098986071620747332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 711647915559436422) (lf 918823944785068062) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11215841098488869093392) (lf 7084324430306089467934) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134704738771141) (lf 1130538755527983112) (lf 134704738771141) (lf 134704738771141)) (node (lf 974935) (lf 130851011411976) (lf 974935) (lf 974935))) (node (node (lf 10268893319) (lf 12080021539) (lf 10268893319) (lf 10268893319)) (node (lf 31339638497305) (lf 7822230227550390878248) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810635) (lf 972862741596012564) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 1153012773601722382) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 134153572876356) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 6420241635954756255760) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140750441922748) (lf 7896161322331974303790) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 1071947981182058534) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 112163272884259) (lf 140753461166128) (lf 1006739467)) (node (lf 26941055082509) (lf 8264925054926368129048) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980293) (lf 14227767374) (lf 13758980293) (lf 13758980293)) (node (lf 1135037413930401964) (lf 1107994370387132486) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731956877) (lf 918826693899681832) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864357) (lf 810734799580200990) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 882790748511567884) (lf 65426781003799) (lf 65426781003799)) (node (lf 1693418338862694456) (lf 81373255860236) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48929945346057) (lf 1135014321366990912) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288604825) (lf 117659019165736) (lf 106115288604825) (lf 106115288604825)) (node (lf 794717) (lf 882790749182656534) (lf 794717) (lf 794717)) (node (lf 3424537) (lf 972858889278455828) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 134155988795496) (lf 7231862348606289805445)) (node (lf 1384489) (lf 7527082309176361648144) (lf 1384489) (lf 1384489)) (node (lf 11953940561512599404548) (lf 9298023803242437673012) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449944167) (lf 138004279394352) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017446539126980612) (lf 10939924496) (lf 1153055657374416952) (lf 81000834017446539126980612)) (node (lf 1062952877763625100) (lf 7896125281440327368728) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920488879339913230) (lf 698134917183275016) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990771) (lf 1130534363923857512) (lf 1990771) (lf 1990771))) (node (node (lf 5704458261) (lf 918828887084204067) (lf 5704458261) (lf 5704458261)) (node (lf 134702859460773) (lf 8265060166213724373022) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061472918) (lf 698139315632504846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9335178535360133824700) (lf 135249326424076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 828746454143238280) (lf 639043) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466523) (lf 7896017206044386557996) (lf 1466523) (lf 1466523)) (node (lf 794719) (lf 13154607172) (lf 794719) (lf 794719)) (node (lf 3227941) (lf 127553416003606) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 828752495148138532) (lf 10134610055)) (node (lf 57727112224777) (lf 9664315408) (lf 57727112224777) (lf 57727112224777)) (node (lf 13356277897) (lf 9298167918430513791028) (lf 13356277897) (lf 13356277897)) (node (lf 16577781959) (lf 1130534360702631992) (lf 16577781959) (lf 16577781959))) (node (node (lf 43431850270727) (lf 918841536568459288) (lf 43431850270727) (lf 43431850270727)) (node (lf 1071952929991475342) (lf 123155503644696) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929188018558074372242) (lf 1130504670667014152) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 140754334679156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822230218758660702340) (lf 918841538044854318) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16577405095) (lf 138549069316126) (lf 16577405095) (lf 16577405095)) (node (lf 119311441764505) (lf 1107970730014720014) (lf 119311441764505) (lf 119311441764505)) (node (lf 3219847) (lf 1153040261258608652) (lf 3219847) (lf 3219847))) (node (node (lf 1288081172555022350) (lf 1135030264486920288) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1024061) (lf 954857684640317484) (lf 1024061) (lf 1024061)) (node (lf 193520556818520) (lf 2097307) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178801) (lf 129753378816036) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 15972810800) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 711647911196475408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 864786791201767470) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 91269867372582) (lf 1925315) (lf 1925315))) (node (node (lf 10268778631) (lf 3416479) (lf 8560118003799113007142) (lf 10268778631)) (node (lf 1400875) (lf 6641602569237720039448) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 9298167925027583557696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792233005) (lf 140750642962500) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206178758790) (lf 954852741804097566) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11289920812058490978322) (lf 7895981169550786134046) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 134704470204565) (lf 698139315498287116) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 9002749773083725561864) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171532435) (lf 1135014320561684532) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543145) (lf 7527136365566029725736) (lf 4362543145) (lf 4362543145)) (node (lf 1827019) (lf 1130533258775068692) (lf 1827019) (lf 1827019)) (node (lf 3244303) (lf 1153052356020912142) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 127556637229126) (lf 4630683653)) (node (lf 10847144907794660253730) (lf 774698305979777040) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 565315) (lf 8265105211006091182126) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1130538757541249062) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 774708755769425936) (lf 8560181064089500958776) (lf 11476787339)) (node (lf 90671650296583557193433100) (lf 7527082313574408159256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15906480269) (lf 15033172046) (lf 15906480269) (lf 15906480269)) (node (lf 7449960527) (lf 1044953871208480856) (lf 7449960527) (lf 7449960527))) (node (node (lf 1204243) (lf 1008898686447255592) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 98966650126366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215052822) (lf 1130522263121756172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056435) (lf 82472767504396) (lf 2056435) (lf 2056435))) (node (node (lf 48932092846089) (lf 963882483530252364) (lf 48932092846089) (lf 48932092846089)) (node (lf 417835) (lf 138549740404776) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 1130531059885998102) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 9002839851673342902292) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 135255768875116) (lf 2617319431)) (node (lf 57727112241189) (lf 9297969740255699828752) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295801989) (lf 112162266251316) (lf 14295801989) (lf 14295801989)) (node (lf 7449927751) (lf 134150821412912) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743109) (lf 1135014318145765392) (lf 8781695123058330501190) (lf 95117487743109)) (node (lf 61026184060967) (lf 954846689524039704) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101173905) (lf 1130484879457419272) (lf 15101173905) (lf 15101173905)) (node (lf 16443662515) (lf 1130538761970434152) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704687637) (lf 963864884028997667) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424759972) (lf 963857187447881758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401685) (lf 747682759824424974) (lf 5973401685) (lf 5973401685)) (node (lf 210014103650366) (lf 7969741114352389636108) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 972878684850667656) (lf 14228676692) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056347) (lf 7527136367765052981292) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 14496784472) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 135249997512726) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 1098968476816900132) (lf 13355901063)) (node (lf 57728185999369) (lf 117657408552976) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638143175) (lf 8265060184905422045248) (lf 15638143175) (lf 15638143175)) (node (lf 1621353597059760168) (lf 140749837656120) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 25840603750411) (lf 1008895936929988632) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941189365801) (lf 6420223629252828135454) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135158341) (lf 1130512367248523272) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 78074452492296) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 17044108140563) (lf 11677319203) (lf 17044108140563) (lf 17044108140563)) (node (lf 16577454247) (lf 7822194198753371848744) (lf 16577454247) (lf 16577454247)) (node (lf 15101272277) (lf 16845537300) (lf 15101272277) (lf 15101272277)) (node (lf 3326211) (lf 91268994875406) (lf 3326211) (lf 3326211))) (node (node (lf 855771350710796430) (lf 6198790635077291409424) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058221) (lf 1135001672419491884) (lf 12685058221) (lf 12685058221)) (node (lf 15101305049) (lf 90170355744804) (lf 15101305049) (lf 15101305049)) (node (lf 3326257) (lf 17181212708) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 127554489745446) (lf 90117)) (node (lf 1335331) (lf 684626313432203280) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 8265105209906579554348) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 1130512369127571492) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 22541666230281) (lf 3309935) (lf 7969885242734605287460) (lf 22541666230281)) (node (lf 128105521160359) (lf 7526983234382605828120) (lf 128105521160359) (lf 128105521160359)) (node (lf 1613961) (lf 1008911876090347584) (lf 1613961) (lf 1613961)) (node (lf 7315742795) (lf 1130522266879852612) (lf 7315742795) (lf 7315742795))) (node (node (lf 96216999387275) (lf 1135014318682636312) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416622097) (lf 7822176178857304195102) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610133) (lf 1062934733338279944) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513849524) (lf 90169080578056) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10256777031044682629126) (lf 878307492533633076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986675349635222) (lf 6641611585233067819048) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 778333) (lf 137998641790996) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 118756785979406) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3162439) (lf 127555697705016) (lf 1597587)) (node (lf 125905692598437) (lf 6420223621556246741008) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047669808) (lf 7822338317239982850094) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 891803996086911014) (lf 1876069) (lf 1876069))) (node (node (lf 10268778629) (lf 3383707) (lf 1153055656166457382) (lf 10268778629)) (node (lf 11745452171) (lf 7895981166252251250712) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 8265096220299510841420) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 1130531063107223622) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26939175837705) (lf 774711505823563816) (lf 26939175837705) (lf 26939175837705)) (node (lf 1990835) (lf 7527055295275178770462) (lf 1990835) (lf 1990835)) (node (lf 9003002017000365523092) (lf 16845471756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986815065) (lf 1062924286098276360) (lf 7986815065) (lf 7986815065))) (node (node (lf 14429642887) (lf 1008913531800387648) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 9298023796645367906344) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 140754333892628) (lf 1728667) (lf 1728667)) (node (lf 3522833) (lf 101165002326036) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 17181491270) (lf 13221568645)) (node (lf 96218610196615) (lf 7084333429808762830864) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630403) (lf 138550143057966) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 107762541953072) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140957195) (lf 864780748316999696) (lf 9076770962947600744504) (lf 1140957195)) (node (lf 130303739076749) (lf 864774696573861912) (lf 130303739076749) (lf 130303739076749)) (node (lf 43435743043599) (lf 123159530176596) (lf 43435743043599) (lf 43435743043599)) (node (lf 13503516619794991923246) (lf 1098997066737025112) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161191059) (lf 878297596391964716) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 7896071241543333707806) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 1071941932861472780) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088509751603462204) (lf 107761535320076) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 84122774184073) (lf 13691805772) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548443) (lf 8264925065921484406828) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 16845668388) (lf 16980386013) (lf 16980386013)) (node (lf 3408159) (lf 90170020102166) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 17181868148) (lf 2617434119)) (node (lf 57728185999399) (lf 105562780467216) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027664488512300269574) (lf 8265096207105371308084) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040927463) (lf 1130511270958104632) (lf 16040927463) (lf 16040927463))) (node (node (lf 918813498284261508) (lf 878296495538143256) (lf 8781713147352444665944) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 7896161310237346398232) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839151123) (lf 738675560167014408) (lf 5839151123) (lf 5839151123)) (node (lf 8389566579) (lf 1099009161364930670) (lf 8389566579) (lf 8389566579))) (node (node (lf 99516071190661) (lf 13087637548) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416606375) (lf 116558836432926) (lf 12416606375) (lf 12416606375)) (node (lf 6510288981) (lf 891797947900542990) (lf 6510288981) (lf 6510288981)) (node (lf 141304157438144) (lf 8707691942095406694412) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 156134677839884) (lf 1135024764781297750) (lf 156134677839884) (lf 156134677839884)) (node (lf 532541) (lf 105564659515436) (lf 532541) (lf 532541)) (node (lf 15101321375) (lf 16846258284) (lf 15101321375) (lf 15101321375)) (node (lf 3375405) (lf 8560181045397803286550) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 17181229094) (lf 1138821)) (node (lf 417827) (lf 9297843639466133225488) (lf 417827) (lf 417827)) (node (lf 516127) (lf 9298167914032467279916) (lf 516127) (lf 516127)) (node (lf 1876163) (lf 1062939682415673380) (lf 1876163) (lf 1876163))) (node (node (lf 9740061028098481635332) (lf 3408249) (lf 1153055656032239652) (lf 9740061028098481635332)) (node (lf 128104447385737) (lf 86871619387416) (lf 128104447385737) (lf 128104447385737)) (node (lf 1908953) (lf 8265096213702441074752) (lf 1908953) (lf 1908953)) (node (lf 15906726059) (lf 1130533261996294212) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 810737553727979550) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416572945) (lf 9297915704756752678942) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400518164) (lf 1098963530357309448) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 118756383326216) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301511) (lf 963877534721294388) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542185) (lf 8264925063722461151272) (lf 35737953542185) (lf 35737953542185)) (node (lf 1558297154291384394) (lf 1130511268542185492) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3211529) (lf 134149948997646) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 17181376568) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 7895963147455695224848) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115624304824) (lf 963865983540903982) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258149) (lf 1044926383417786406) (lf 7047258149) (lf 7047258149))) (node (node (lf 11342585993) (lf 3506559) (lf 1062977062656868400) (lf 11342585993)) (node (lf 1417261) (lf 7084333434206809341976) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153092) (lf 123158993305676) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135037413930598604) (lf 1130534361642156102) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1225005488064806920) (lf 810740302842593320) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 29140480991253) (lf 95668115193886) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 85221546786828) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597305) (lf 1153049057083326472) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759301653) (lf 13087801408) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703145) (lf 11274928168) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 1130493676490096662) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 134150351650836) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 135254426697816) (lf 11074183301)) (node (lf 11745419399) (lf 95667175669776) (lf 11745419399) (lf 11745419399)) (node (lf 55531042086981) (lf 7896071253637961613364) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 118757658394672) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167521805) (lf 107212048023568) (lf 8781713129760258621496) (lf 5167521805)) (node (lf 1062944631225090188) (lf 105563317338136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197523471) (lf 9298167937122211463254) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040935598) (lf 1062977065811017832) (lf 16040935598) (lf 16040935598))) (node (node (lf 1677893651) (lf 878300894926897196) (lf 1677893651) (lf 1677893651)) (node (lf 101716973625493) (lf 918821190637289502) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 1107970729880502284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345131196) (lf 129751768203276) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101715094446217) (lf 117660831105102) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564827) (lf 7527082324569524437036) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 2056240) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 107762206408726) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 8560036937906308562980) (lf 10134560903)) (node (lf 57727649128485) (lf 112159850332176) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035945575395639430) (lf 117659824472116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 1044936279022436408) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891648401540) (lf 864780748853870616) (lf 9076897090125446414440) (lf 918828891648401540)) (node (lf 131403384938639) (lf 8265105198911463276568) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 85221278351368) (lf 16309215443) (lf 16309215443)) (node (lf 8389566517) (lf 140753461534830) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 864786796906020910) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819308695) (lf 9298122870339612098590) (lf 12819308695) (lf 12819308695)) (node (lf 12691792317210438565912) (lf 1071941932995690510) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3162371) (lf 8560262104693537964044) (lf 3162371) (lf 3162371))) (node (node (lf 1279072875734794252) (lf 15033172035) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389107765) (lf 7896125292435443646508) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 16846323828) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408175) (lf 108862657576996) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 14496235568) (lf 1138823)) (node (lf 1466531) (lf 6641539514444890226704) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 8264952088618760306734) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 1107975678689460260) (lf 1892547) (lf 1892547))) (node (node (lf 92918464454791) (lf 3219847) (lf 1098969576328527910) (lf 92918464454791)) (node (lf 1044928033423917192) (lf 92369177608216) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044953874094915720) (lf 117660629778496) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1941613) (lf 1130537660042870852) (lf 1941613) (lf 1941613))) (node (node (lf 783705509597364358) (lf 918841536971112478) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11215908654132681342992) (lf 7527046288075924013086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 140747891343368) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 135249057988616) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879239) (lf 12080930868) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639465) (lf 8264952085320225423400) (lf 3825639465) (lf 3825639465)) (node (lf 2056413) (lf 1130522263658627092) (lf 2056413) (lf 2056413)) (node (lf 3195149) (lf 891790796242944014) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 135253084520516) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 6641602564839673528336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441922744) (lf 8265096203806836424750) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564549) (lf 1098969578946330662) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033271307) (lf 878285499884830736) (lf 140753863868464) (lf 5033271307)) (node (lf 59926672416805) (lf 95667712540696) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 1008923970718318670) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 1130538759688732742) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731956873) (lf 918841537642201128) (lf 9731956873) (lf 9731956873)) (node (lf 64325255864341) (lf 7822230222052832739358) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 1130511268005314572) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338057388088) (lf 7231790286609372577804) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 31337759285257) (lf 112163272900684) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845361676440) (lf 9298122875837170237480) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241820749) (lf 1130511268676403222) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 1071938082557001748) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3440987) (lf 135255500439656) (lf 1105927)) (node (lf 26940786663461) (lf 810727102998806544) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940565910645915652) (lf 7822338320538517733428) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986815079) (lf 129752774836272) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743115) (lf 9664225296) (lf 8560181070686570725444) (lf 95117487743115)) (node (lf 1433647) (lf 8265060162915189489688) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 1130480481410842632) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986913395) (lf 1099005862830047336) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801155093) (lf 918828892922937388) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 112160789856286) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 698140415144149006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014640652382) (lf 17181016076) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 972861642219094152) (lf 1597518) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056371) (lf 8264952087519248678956) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 16845930564) (lf 6510338079) (lf 6510338079)) (node (lf 3260709) (lf 129752439291926) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 1044925280483147812) (lf 11208351879)) (node (lf 31339370061833) (lf 1134986279256702992) (lf 31339370061833) (lf 31339370061833)) (node (lf 1777863) (lf 138550545711156) (lf 1777863) (lf 1777863)) (node (lf 16577781927) (lf 1098979474550980664) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603766799) (lf 107212584894488) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664260750) (lf 9298167903037351002136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 882790748243132424) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 140753998405750) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087049461892) (lf 95668451000366) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16577405079) (lf 6420241649148895789096) (lf 16577405079) (lf 16577405079)) (node (lf 15101272279) (lf 698140415546802196) (lf 15101272279) (lf 15101272279)) (node (lf 3227907) (lf 9003056020057410568204) (lf 3227907) (lf 3227907))) (node (node (lf 1288081174635470870) (lf 16912769148) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953559221) (lf 963864884029276204) (lf 12953559221) (lf 12953559221)) (node (lf 193520556802136) (lf 2097403) (lf 193520556802136) (lf 193520556802136)) (node (lf 3211569) (lf 130852890460196) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 16375513136) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 7822131135164449013776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806208975238779568176) (lf 7896071250339426730030) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 137999849750566) (lf 1925283) (lf 1925283))) (node (node (lf 11342520455) (lf 3441021) (lf 7969885243834116915238) (lf 11342520455)) (node (lf 3154485291) (lf 7084324427007554584600) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 138551351017536) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 140754334285892) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1187857) (lf 1008913529518686238) (lf 1187857) (lf 1187857)) (node (lf 1482931) (lf 8264916051025648255006) (lf 1482931) (lf 1482931)) (node (lf 9003002018649834406084) (lf 1130484879725854732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805928259798) (lf 1153011673687425032) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14429642899) (lf 918839888039215168) (lf 14429642899) (lf 14429642899)) (node (lf 4362543129) (lf 864783492666884136) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 1071941933398343700) (lf 2056415) (lf 2056415)) (node (lf 3375377) (lf 82473304375316) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 129755660517446) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 7822194185559232315408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 117659421818926) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 140748629696550) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 878296495001272336) (lf 9002902921859335503928) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 8264952076524132401176) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 1135030259721961550) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960495) (lf 1130531064315183192) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 11275624488) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 9297969747952281223198) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 1044920335097200652) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056427) (lf 90169349013516) (lf 2056427) (lf 2056427))) (node (node (lf 10330573028832560988180) (lf 1008918477656555596) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1414164371881738282) (lf 6641611587432091074604) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 761933) (lf 1071941933532561430) (lf 761933) (lf 761933)) (node (lf 3473693) (lf 9002983966861419020308) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 17181802604) (lf 4764803079)) (node (lf 31339370061863) (lf 7527136352371890192400) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747289221) (lf 9298077846437966217268) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 138005084799024) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787525) (lf 734173610880778264) (lf 9003056051943247773766) (lf 112709673787525)) (node (lf 61026184060943) (lf 963853888912998424) (lf 61026184060943) (lf 61026184060943)) (node (lf 1843345) (lf 698140414741495816) (lf 1843345) (lf 1843345)) (node (lf 16577880275) (lf 140754334580840) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840614172431630340) (lf 963864889196724268) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 1008893184392675358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603545) (lf 1130494775464869902) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720439936224313406) (lf 972854491231944716) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 972878684850651272) (lf 1135023665269669972) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9224227824150015983770) (lf 864785691690139692) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778319) (lf 16846094424) (lf 778319) (lf 778319)) (node (lf 3211559) (lf 17181098006) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 140748494602276) (lf 13356032135)) (node (lf 101716168335525) (lf 123154966773776) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564253833) (lf 112163071557696) (lf 14564253833) (lf 14564253833)) (node (lf 15638257833) (lf 140754334187576) (lf 15638257833) (lf 15638257833))) (node (node (lf 25840603750407) (lf 1008913529116033048) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737416622125) (lf 6641584558137745408030) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 972862740790706184) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 81372987424776) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 17044108140551) (lf 11678277678) (lf 17044108140551) (lf 17044108140551)) (node (lf 16577257623) (lf 7895981175048344272936) (lf 16577257623) (lf 16577257623)) (node (lf 123709622493337) (lf 738675560972320788) (lf 123709622493337) (lf 123709622493337)) (node (lf 3350935) (lf 9529851918) (lf 3350935) (lf 3350935))) (node (node (lf 999886538786652302) (lf 6346364587667236257808) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091061) (lf 7896161321232462676012) (lf 16980091061) (lf 16980091061)) (node (lf 17248821469) (lf 828752501791981604) (lf 17248821469) (lf 17248821469)) (node (lf 3195187) (lf 11140464678) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 548871) (lf 3506491) (lf 129753513033766) (lf 548871)) (node (lf 303139) (lf 7822104113566684741648) (lf 303139) (lf 303139)) (node (lf 532543) (lf 117659287601196) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 972867689868099620) (lf 1892581) (lf 1892581))) (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 8560181053094384680996) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 711652309242986520) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638143173) (lf 12885540928) (lf 15638143173) (lf 15638143173)) (node (lf 7449960523) (lf 1044942876092203076) (lf 7449960523) (lf 7449960523))) (node (node (lf 87420906365063) (lf 756694358199435294) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605737) (lf 7895963155152276619294) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135043605) (lf 1130533257969762312) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 91268592222216) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 87421443301523) (lf 918841538447507508) (lf 87421443301523) (lf 87421443301523)) (node (lf 1107989974287171734) (lf 783718699374067752) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 761939) (lf 828747553519894548) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 127552879132686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 129754720993336) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 6641584550441164013584) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187618913452080) (lf 8265060175009817395246) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315726437) (lf 1130512369261789222) (lf 7315726437) (lf 7315726437))) (node (node (lf 11342520453) (lf 3408255) (lf 1044936275599491120) (lf 11342520453)) (node (lf 15772016811) (lf 8264916047727113371672) (lf 15772016811) (lf 15772016811)) (node (lf 42336231399437) (lf 116561923440716) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 1062958374113345606) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035244958226898321416) (lf 878296496611885096) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1482805) (lf 783713201815928862) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 738675560435449868) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986815033) (lf 1098953083654111240) (lf 7986815033) (lf 7986815033))) (node (node (lf 7895918115861830975622) (lf 12885426211) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526441) (lf 8265060171711282511912) (lf 12953526441) (lf 12953526441)) (node (lf 2056395) (lf 10403102742) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 107762072190996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 127557845188696) (lf 10000375941)) (node (lf 11342766215) (lf 7527055287578597376016) (lf 11342766215) (lf 11342766215)) (node (lf 1663171) (lf 7527136372163099492404) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 138001863180336) (lf 15906676901) (lf 15906676901))) (node (node (lf 3020005387) (lf 878307490117713936) (lf 8707908139066776682552) (lf 3020005387)) (node (lf 130304812884109) (lf 7822284261949826400280) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197556239) (lf 9298167936022699835476) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040935654) (lf 1130537661385048152) (lf 16040935654) (lf 16040935654))) (node (node (lf 14161207443) (lf 810742494416699427) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 8265006123018195828766) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068487) (lf 1130534357749841932) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719085) (lf 108861046964236) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715094462613) (lf 1135019267223158860) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056381) (lf 95669054717996) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 11141341222) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 91269531746326) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3539297) (lf 17181884534) (lf 4764917767)) (node (lf 57727112241161) (lf 9298023783451228373008) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736546106338197510) (lf 116560312827956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577798375) (lf 891813891691561016) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046280383705464964) (lf 783709901133471768) (lf 9003074076237361938520) (lf 7527046280383705464964)) (node (lf 96218744414351) (lf 8265096191712208519192) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 1130493675550572552) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415253) (lf 1130537662861443182) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117108257235077) (lf 1135001675037114412) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416606359) (lf 9298113863140357341214) (lf 12416606359) (lf 12416606359)) (node (lf 53332287332377) (lf 972862741193359374) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304157438144) (lf 9002839847275296391180) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 156136825323532) (lf 1135024766928781398) (lf 156136825323532) (lf 156136825323532)) (node (lf 8389140541) (lf 9298023798844391161900) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 15973179502) (lf 14967038111) (lf 14967038111)) (node (lf 3391789) (lf 91270471270436) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 12348489776) (lf 1204357)) (node (lf 1351843) (lf 6198817656675055681552) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 138550008840236) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 1071946881670430756) (lf 1876131) (lf 1876131))) (node (node (lf 9740061028098951421958) (lf 3424633) (lf 828753594659766310) (lf 9740061028098951421958)) (node (lf 128105521160329) (lf 6641584554839210524696) (lf 128105521160329) (lf 128105521160329)) (node (lf 1777801) (lf 116561118134336) (lf 1777801) (lf 1777801)) (node (lf 16040943819) (lf 1071964473856475204) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911367) (lf 864780749256523806) (lf 96217938911367) (lf 96217938911367)) (node (lf 91880723694654925561987088) (lf 6420241643651337650206) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 1130537656016338952) (lf 117112149942421) (lf 117112149942421)) (node (lf 974963) (lf 127552476479496) (lf 974963) (lf 974963))) (node (node (lf 10671562903) (lf 1008905283517022260) (lf 10671562903) (lf 10671562903)) (node (lf 35737953542169) (lf 95668786282536) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 891797948303196180) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 135249460641806) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 108864805060676) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 92368640737296) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231151800) (lf 1008901980485697582) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 1130531060959739942) (lf 7852630117) (lf 7852630117))) (node (node (lf 11342651529) (lf 3539327) (lf 140753058463792) (lf 11342651529)) (node (lf 26941055131661) (lf 7527055291976643887128) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249052438445024641036) (lf 138552156323916) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1135037413930598572) (lf 1098987171132375110) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1225005488064790536) (lf 864783498371137576) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 64324987412501) (lf 7084360459103108497438) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254295) (lf 828747552983023628) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852466233) (lf 8781713103371979554824) (lf 7852466233) (lf 7852466233))) (node (node (lf 48929945346069) (lf 1135012667535654947) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288703129) (lf 116559507521576) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321741) (lf 747682760361295894) (lf 6510321741) (lf 6510321741)) (node (lf 3375385) (lf 135249863294996) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 17181638744) (lf 13221666949)) (node (lf 15503581351) (lf 9297942718657935556624) (lf 15503581351) (lf 15503581351)) (node (lf 46734412128261) (lf 8265006135112823734324) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074085041038983332) (lf 138003205521456) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5167489029) (lf 954870333050617872) (lf 9003074058645175894072) (lf 5167489029)) (node (lf 1062952877763674252) (lf 9298023787849274884120) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322848423038629232654) (lf 138552827412566) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040902830) (lf 1130533264412213352) (lf 16040902830) (lf 16040902830))) (node (node (lf 5704425491) (lf 864785697394393132) (lf 5704425491) (lf 5704425491)) (node (lf 134702591025317) (lf 7822338308443889827870) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 1130538755796418572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345000124) (lf 130851279847436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119309428007061) (lf 123158389325902) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056383) (lf 810742496161595436) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 12349300792) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 108861718052886) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 9002758795676143108132) (lf 11208302727)) (node (lf 31338833158153) (lf 9298077826646756917264) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630405) (lf 9298122882434240004148) (lf 1630405) (lf 1630405)) (node (lf 16040911047) (lf 1130531062167699512) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 878307490654584856) (lf 9003083094431732973676) (lf 1171471)) (node (lf 855780147877691534) (lf 117657945423896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 137997836484616) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 140754334629998) (lf 7852433461) (lf 7852433461))) (node (node (lf 954846693886673028) (lf 878307492130979886) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16577454265) (lf 123155906297886) (lf 16577454265) (lf 16577454265)) (node (lf 123709622509781) (lf 1130534357884059662) (lf 123709622509781) (lf 123709622509781)) (node (lf 3187075) (lf 8707836057283482812428) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 15033983072) (lf 1302559) (lf 1302559)) (node (lf 499757) (lf 112161729380396) (lf 499757) (lf 499757)) (node (lf 1585320401457348696) (lf 16510050422) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457327) (lf 118758262374436) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 15570108464) (lf 1204359)) (node (lf 1351717) (lf 7084261372214724771856) (lf 1351717) (lf 1351717)) (node (lf 1564831) (lf 98967723868206) (lf 1564831) (lf 1564831)) (node (lf 1892515) (lf 1130538757407031332) (lf 1892515) (lf 1892515))) (node (node (lf 9731907719) (lf 3375485) (lf 140748628820006) (lf 9731907719)) (node (lf 1044936279962468488) (lf 9297915701458217795608) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663051) (lf 9298122889031309770816) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 1107993270875504708) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 783713206245908618) (lf 89620801503262) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1466419) (lf 774706002561171486) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 140754333794312) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798679) (lf 17180983304) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429659287) (lf 13087703092) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 98967321215016) (lf 3825639449) (lf 3825639449)) (node (lf 1810587) (lf 1044920335634071572) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 972855590743572494) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3539277) (lf 17181474884) (lf 4630618117)) (node (lf 1368103) (lf 7084324422609508073488) (lf 1368103) (lf 1368103)) (node (lf 140750441906360) (lf 116559910174766) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564517) (lf 1130537658029604902) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033287691) (lf 878288798419763216) (lf 7305793459875714990136) (lf 5033287691)) (node (lf 59926672416781) (lf 9297942723055982067736) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480325) (lf 14362001486) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413527748780) (lf 140750777180230) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9731940489) (lf 92369916117032) (lf 9731940489) (lf 9731940489)) (node (lf 64324987297813) (lf 7896017198347805163550) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 891797947766325260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693417238545760312) (lf 7969660049559096819724) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48929945329673) (lf 954875284275494988) (lf 48929945329673) (lf 48929945329673)) (node (lf 516157) (lf 123156577386536) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 891797948437413910) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 1098959680723877908) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3473755) (lf 17181769832) (lf 1006706695)) (node (lf 31338833174565) (lf 7822230214356251344912) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 7896125296833490157620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 138004547862576) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787531) (lf 13087408144) (lf 8560262136579375169606) (lf 112709673787531)) (node (lf 26941189349415) (lf 112160387203096) (lf 26941189349415) (lf 26941189349415)) (node (lf 1843405) (lf 698136016694919176) (lf 1843405) (lf 1843405)) (node (lf 16577896691) (lf 1130537662458789992) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556941829) (lf 918841537910636588) (lf 3556941829) (lf 3556941829)) (node (lf 134702322458773) (lf 9298077834343338311710) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 10403037198) (lf 1777753) (lf 1777753)) (node (lf 210014640652350) (lf 7969732107153134878732) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 972878684850667668) (lf 963886881576763476) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1400987) (lf 98967589650476) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 13288824902) (lf 6376054863) (lf 6376054863)) (node (lf 3309861) (lf 130851950936086) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 1062939679261065252) (lf 13355835527)) (node (lf 57728186064937) (lf 116557896908816) (lf 57728186064937) (lf 57728186064937)) (node (lf 1908935) (lf 918839882334961728) (lf 1908935) (lf 1908935)) (node (lf 15503777959) (lf 1130537659237564472) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789811215) (lf 954852741401444376) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176664227982) (lf 138548666662936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972369477) (lf 1130511267736879112) (lf 48933972369477) (lf 48933972369477)) (node (lf 134706483601589) (lf 140754334695542) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954862087250813060) (lf 107214061289518) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16577355943) (lf 6641602578033813061672) (lf 16577355943) (lf 16577355943)) (node (lf 123709622509721) (lf 1130485979774369812) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260675) (lf 675618012652552206) (lf 3260675) (lf 3260675))) (node (node (lf 1288081174635470862) (lf 16913031292) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953559213) (lf 1008900880974069804) (lf 12953559213) (lf 12953559213)) (node (lf 15101321433) (lf 747687708499165220) (lf 15101321433) (lf 15101321433)) (node (lf 3244337) (lf 134151425392676) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 16509747248) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 86871082516496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 8265006131814288850990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 1130504672680280102) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432581) (lf 3506557) (lf 8560181054193896308774) (lf 84122371432581)) (node (lf 11745468587) (lf 7527046284777389129752) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 954875276826361932) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 972886381565771846) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9346855575561) (lf 10603749406) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170899) (lf 94568603549726) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 698140415009931276) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913385) (lf 9002758780282980319240) (lf 7986913385) (lf 7986913385))) (node (node (lf 10671546503) (lf 954870336271843392) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 7896071247040891846696) (lf 3825541145) (lf 3825541145)) (node (lf 1826971) (lf 1098963531162615828) (lf 1826971) (lf 1826971)) (node (lf 3408145) (lf 675621311187435540) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 130855172161606) (lf 9463472261)) (node (lf 10847144904496058220550) (lf 94567664025616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 614467) (lf 9298122879135705120814) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 140754334040102) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 783715955024183312) (lf 8560262128882793775160) (lf 13624500363)) (node (lf 130303739125925) (lf 98966247473176) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 16912449614) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 1130533263338471512) (lf 7449927759) (lf 7449927759))) (node (node (lf 3422724115) (lf 13087604776) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593222676) (lf 7527136360068471586846) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881943) (lf 1130531059214909452) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072701) (lf 91268860657676) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252196339615170568) (lf 1008918479804039244) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564861) (lf 7527055302971760164908) (lf 1564861) (lf 1564861)) (node (lf 1024093) (lf 1098963531296833558) (lf 1024093) (lf 1024093)) (node (lf 3490077) (lf 1153049057888632852) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3408225) (lf 135255903092846) (lf 1543626759)) (node (lf 26940786663433) (lf 864770298527350800) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 1008905279020580916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 138005219033136) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552868493) (lf 878288798956634136) (lf 8781713137456840015942) (lf 112711552868493)) (node (lf 61026049777679) (lf 1008889885857792024) (lf 61026049777679) (lf 61026049777679)) (node (lf 15034056848) (lf 1130485978969063432) (lf 15034056848) (lf 15034056848)) (node (lf 16577880243) (lf 1071986464089030764) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190675) (lf 1008900885470511148) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 10603839518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 85221681004558) (lf 6510288983) (lf 6510288983)) (node (lf 141304224555201) (lf 1098955282677366796) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1302683) (lf 1008923977362178134) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 7822284272944942678060) (lf 1548349) (lf 1548349)) (node (lf 6375989279) (lf 15570526312) (lf 6375989279) (lf 6375989279)) (node (lf 3227943) (lf 972859988790083606) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305739405685070168100) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 138548129792016) (lf 92919941079177) (lf 92919941079177)) (node (lf 15637995657) (lf 9298077853035035983936) (lf 15637995657) (lf 15637995657)) (node (lf 15638241449) (lf 891820488761327684) (lf 15638241449) (lf 15638241449))) (node (node (lf 43433863667727) (lf 10939990040) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189365777) (lf 7084306415907579953182) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135158293) (lf 1130522262853320712) (lf 64327135158293) (lf 64327135158293)) (node (lf 134705544077493) (lf 666607514862911496) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47830836387863) (lf 13087653934) (lf 47830836387863) (lf 47830836387863)) (node (lf 855785096216887446) (lf 8264916056523206393896) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14564368537) (lf 747682760227078164) (lf 14564368537) (lf 14564368537)) (node (lf 3416479) (lf 101164599672846) (lf 3416479) (lf 3416479))) (node (node (lf 999903581552459926) (lf 6420151563962208682000) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980091053) (lf 8265096202707324796972) (lf 16980091053) (lf 16980091053)) (node (lf 17248821465) (lf 1130504672546062372) (lf 17248821465) (lf 17248821465)) (node (lf 3391797) (lf 101166210285606) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 130853024677926) (lf 77978150488493595035746308)) (node (lf 319523) (lf 7895891089861657165840) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 9298122878036193493036) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 1130522264732368932) (lf 1925349) (lf 1925349))) (node (node (lf 9739988966106397196292) (lf 3252619) (lf 8707908128071660404772) (lf 9739988966106397196292)) (node (lf 101716168319113) (lf 7895918115857467949080) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564237449) (lf 1135012667535769664) (lf 14564237449) (lf 14564237449)) (node (lf 16040960235) (lf 1130531062973005892) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 878296495940796446) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941055115281) (lf 8264898036627138740254) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632852) (lf 1071941932593037320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298262528114529304756) (lf 9127198728) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10268893331) (lf 954862087988478004) (lf 10268893331) (lf 10268893331)) (node (lf 1107989973884518550) (lf 7822203205952626606120) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 761931) (lf 1130504671472320532) (lf 761931) (lf 761931)) (node (lf 3383707) (lf 129751902421006) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3227975) (lf 134152767569976) (lf 1089541)) (node (lf 99517413499013) (lf 7084306408210998558736) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744825) (lf 112161863598126) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852597349) (lf 972868789379727398) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001391241) (lf 3441023) (lf 1062950674377408560) (lf 92919001391241)) (node (lf 15771984011) (lf 94568200896536) (lf 15771984011) (lf 15771984011)) (node (lf 59928551710733) (lf 8265105227498765598796) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 1130533262130511942) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1224988445433233416) (lf 783718705078321192) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638579221) (lf 7895990176750040891422) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 747682759690207244) (lf 1761367) (lf 1761367)) (node (lf 7986683961) (lf 140746615554056) (lf 7986683961) (lf 7986683961))) (node (node (lf 1253401) (lf 12886237248) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 112161460944936) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 16845553686) (lf 1663131) (lf 1663131)) (node (lf 3162391) (lf 118757188632596) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 130856380121176) (lf 11074117765)) (node (lf 15503532199) (lf 783705505234534416) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 864790089736650804) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 108862053597232) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167489035) (lf 918823943845543952) (lf 9003056044246666379320) (lf 5167489035)) (node (lf 846771849111306380) (lf 7896071238244798824472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61029271330887) (lf 138552693194836) (lf 61029271330887) (lf 61029271330887)) (node (lf 131407344877742) (lf 1130538760896692312) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 105563719991326) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 1098963530625744908) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719037) (lf 118756651761676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 101715094462601) (lf 1135019269370642508) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 9297942734051098345516) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 16845684774) (lf 16980353237) (lf 16980353237)) (node (lf 3473695) (lf 10066722838) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 747687701318516772) (lf 4765048839)) (node (lf 31339370061861) (lf 918813494055895056) (lf 31339370061861) (lf 31339370061861)) (node (lf 12027736550504384708614) (lf 9298113875234985246772) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 1130512370469748792) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891648401546) (lf 810737553325326360) (lf 1153052360986968152) (lf 918828891648401546)) (node (lf 131403384971431) (lf 116558433779736) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309199059) (lf 747682759421771784) (lf 16309199059) (lf 16309199059)) (node (lf 8389566565) (lf 1108016360619688046) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136316053) (lf 1135014320024813612) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577405107) (lf 8265105202209998159902) (lf 16577405107) (lf 16577405107)) (node (lf 5973385241) (lf 1044920335231418382) (lf 5973385241) (lf 5973385241)) (node (lf 17248813248) (lf 7969876222341210996748) (lf 17248813248) (lf 17248813248))) (node (node (lf 156136825651220) (lf 15033172003) (lf 156136825651220) (lf 156136825651220)) (node (lf 4094074925) (lf 918828887218683948) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 16846274670) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 11006246948) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 13153894448) (lf 1335429)) (node (lf 1368227) (lf 6346391609265000529936) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 7822230230848925761582) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1098968479434702884) (lf 1925351) (lf 1925351))) (node (node (lf 9740061028098951421956) (lf 3449251) (lf 1044926379994775590) (lf 9740061028098951421956)) (node (lf 828755251310133384) (lf 7084306412609045069848) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1908873) (lf 9298113881832055013440) (lf 1908873) (lf 1908873)) (node (lf 15772246187) (lf 1130534361507938372) (lf 15772246187) (lf 15772246187))) (node (node (lf 6420178585566483398790) (lf 878307491057238046) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11215908654132681343016) (lf 6641602572536254922782) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134704470319253) (lf 1107970729612066824) (lf 134704470319253) (lf 134704470319253)) (node (lf 974951) (lf 129751499767816) (lf 974951) (lf 974951))) (node (node (lf 118208171548823) (lf 1008913530995081268) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543157) (lf 7084360464600666636328) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1130512368053829652) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 17181032462) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3375437) (lf 130855037943876) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 9297915697060171284496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 11677581358) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 1062940781927301158) (lf 7315693637) (lf 7315693637))) (node (node (lf 6198790635083801870468) (lf 98966985793588) (lf 1108016358136594480) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 7895990173451506008088) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285601153036) (lf 963886874261880910) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1067481769849749676) (lf 1130537660177088582) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79724190736521) (lf 878307491728326696) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638464533) (lf 7527082316872943042590) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 1130504670935449612) (lf 47834326425623) (lf 47834326425623)) (node (lf 7047159865) (lf 78074720927756) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759301641) (lf 1135012670153392192) (lf 31337759301641) (lf 31337759301641)) (node (lf 101716973658265) (lf 9298113868637915480104) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389402717) (lf 85222217875478) (lf 8389402717) (lf 8389402717)) (node (lf 3408153) (lf 17181081620) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 130857453863016) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 7084360451406527102992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953868503918561476612) (lf 105565196386356) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892455) (lf 127553751547952) (lf 1892455) (lf 1892455))) (node (node (lf 5167751181) (lf 9663963152) (lf 9076897063737167347768) (lf 5167751181)) (node (lf 8707709974640019669132) (lf 918817892102406168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879339945998) (lf 138553498501216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131407344877742) (lf 1071984265065775208) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3556974613) (lf 878307491996762156) (lf 3556974613) (lf 3556974613)) (node (lf 134702591025301) (lf 7896125284738862252062) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 140747891376140) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513899808129212) (lf 134149814779916) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119309428007049) (lf 639011) (lf 119309428007049) (lf 119309428007049)) (node (lf 1466539) (lf 7822230229749414133804) (lf 1466539) (lf 1466539)) (node (lf 6510338127) (lf 16845832248) (lf 6510338127) (lf 6510338127)) (node (lf 3195173) (lf 118757322850326) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 1153012775078117412) (lf 13355786375)) (node (lf 57728185999397) (lf 954842291477528592) (lf 57728185999397) (lf 57728185999397)) (node (lf 14564253893) (lf 123157382692916) (lf 14564253893) (lf 14564253893)) (node (lf 16040911015) (lf 1071957876786708536) (lf 16040911015) (lf 16040911015))) (node (node (lf 43431850270731) (lf 918823944382414872) (lf 43431850270731) (lf 43431850270731)) (node (lf 1071961176664260774) (lf 9298122867041077215256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 828747552714588168) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 1130538762775740532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087250813074) (lf 918829992434565166) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416508055) (lf 9298167906335885885470) (lf 12416508055) (lf 12416508055)) (node (lf 14564384981) (lf 1098963530759962638) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 9002983962463372509196) (lf 3195139) (lf 3195139))) (node (node (lf 1288063580368977934) (lf 1135030262339436640) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8389107757) (lf 9298077842039919706156) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818524) (lf 16846340214) (lf 193520556818524) (lf 193520556818524)) (node (lf 3506479) (lf 127554355527716) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 15838576688) (lf 1335431)) (node (lf 29140078370853) (lf 7526983229984559317008) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 7527136368864564609070) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 140748495478820) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325703) (lf 3391869) (lf 7305739406784581795878) (lf 92919001325703)) (node (lf 1044936279962452104) (lf 6420241640352802766872) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5302231115) (lf 123158187999296) (lf 5302231115) (lf 5302231115)) (node (lf 68726792429645) (lf 1130538759554515012) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 783713206245908614) (lf 107212987547678) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3557187603) (lf 7822194193255813709854) (lf 3557187603) (lf 3557187603)) (node (lf 121510330671253) (lf 698136016963354636) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 8707601867903835865096) (lf 16577880279) (lf 16577880279))) (node (node (lf 10671546515) (lf 1135006073083625524) (lf 10671546515) (lf 10671546515)) (node (lf 35737953443865) (lf 9297969753449839362088) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827027) (lf 1130531059751780372) (lf 1827027) (lf 1827027)) (node (lf 3293453) (lf 140747018207246) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 118760544075846) (lf 2483200005)) (node (lf 10846892702916925472774) (lf 7527046280379342618640) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1597507) (lf 9298113871936450363438) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1107976778201088038) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 756694357259911184) (lf 7969885253729721565240) (lf 9597722763)) (node (lf 59926403915789) (lf 7084360455804573614104) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758931085) (lf 1135024762163740750) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 140754334302278) (lf 1957999) (lf 1957999))) (node (node (lf 79724123619464) (lf 963862690173468712) (lf 79724123619464) (lf 79724123619464)) (node (lf 93089501971846011145191444) (lf 8264952079822667284510) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 972862741059141644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072827) (lf 8707529812508821061644) (lf 2072827) (lf 2072827))) (node (node (lf 48932092846101) (lf 963882481382768716) (lf 48932092846101) (lf 48932092846101)) (node (lf 516147) (lf 9298167911833444024360) (lf 516147) (lf 516147)) (node (lf 761941) (lf 1044920335768289302) (lf 761941) (lf 761941)) (node (lf 3391773) (lf 7305739396888977145876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3490139) (lf 134156257230956) (lf 1543577607)) (node (lf 22542605918217) (lf 98965710602256) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295867589) (lf 8265060178308352278580) (lf 14295867589) (lf 14295867589)) (node (lf 7047274535) (lf 130852286480432) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 1134996725959720976) (lf 9002983994349209714758) (lf 112711552835723)) (node (lf 26941189316623) (lf 9298077831044803428376) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679505) (lf 698139315229851656) (lf 1679505) (lf 1679505)) (node (lf 16443662547) (lf 1108013062084804712) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704425477) (lf 107213927071788) (lf 5704425477) (lf 5704425477)) (node (lf 6936804533563976614036) (lf 954849988058923038) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 738675560569667598) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014640521278) (lf 9002749775282748817420) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7969822186296669536392) (lf 14228414548) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2056363) (lf 9297969755648862617644) (lf 2056363) (lf 2056363)) (node (lf 778327) (lf 16845946950) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 134150485868566) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 1071946878650023972) (lf 11208417415)) (node (lf 57727649128457) (lf 9298113855443775946768) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630345) (lf 7822338327135587500096) (lf 1630345) (lf 1630345)) (node (lf 1908841) (lf 1130538758749208632) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 954870333587488792) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959233624260750) (lf 6346436652957855711262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 891797947497889800) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461525) (lf 76974940848136) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 1008913530592428078) (lf 1237015) (lf 1237015)) (node (lf 16577355927) (lf 7527046293573482151976) (lf 16577355927) (lf 16577355927)) (node (lf 14564384921) (lf 10403086356) (lf 14564384921) (lf 14564384921)) (node (lf 3293443) (lf 90169483231246) (lf 3293443) (lf 3293443))) (node (node (lf 10551960982613777367054) (lf 5829855753602429288464) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16980123837) (lf 11543363628) (lf 16980123837) (lf 16980123837)) (node (lf 17248821471) (lf 1130494776941264932) (lf 17248821471) (lf 17248821471)) (node (lf 3309873) (lf 135250937036836) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 2097200) (lf 1597579)) (node (lf 99517413531813) (lf 9297870661063897497616) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 105564793733166) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 882796796832153638) (lf 1990819) (lf 1990819))) (node (node (lf 92918464454789) (lf 3539325) (lf 1153049059096592422) (lf 92918464454789)) (node (lf 11611234443) (lf 774702704026288152) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 13690847308) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 1130522267014070342) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175854093) (lf 13087522846) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308936883) (lf 9297933719155262193694) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 1130485979237498892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913369) (lf 1153012773199069192) (lf 7986913369) (lf 7986913369))) (node (node (lf 118208171532423) (lf 963875884313002048) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526453) (lf 8265006128515753967656) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 1130537656821645332) (lf 1728715) (lf 1728715)) (node (lf 3457297) (lf 90169885884436) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 134153707094086) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 9297933711458680799248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 680003) (lf 123156980039726) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 101165472088112) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 878297594512916496) (lf 8707836081472738623544) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 9297969744653746339864) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 117661971955796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 1071975468972752984) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422740499) (lf 1134999476013858856) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740197) (lf 864777995108745246) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1062934733606715404) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585662906428) (lf 9395634188) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10330573028832560988168) (lf 13690830883) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548467) (lf 7822203208151649861676) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 1130537656955863062) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 1153055654958497812) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 17181818990) (lf 2617368583)) (node (lf 57727649128487) (lf 7822284257551779889168) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 12080234548) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 17181925424) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835717) (lf 878294296514854936) (lf 9003056061838852423768) (lf 112711552835717)) (node (lf 91276186993368266130636814) (lf 10201186328) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1728595) (lf 10402988040) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1130534364192292972) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235091) (lf 1008913530458210348) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 1134993975838097438) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 828747553117241358) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249042656) (lf 7969822179145682452492) (lf 17249042656) (lf 17249042656))) (node (node (lf 1269907) (lf 14362001443) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 7896071249239915102252) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 16846225512) (lf 778271) (lf 778271)) (node (lf 3260711) (lf 7305739397988488773654) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3244399) (lf 8560118002699601379364) (lf 1122313)) (node (lf 128104447402149) (lf 6420178589958019465240) (lf 128104447402149) (lf 128104447402149)) (node (lf 1777861) (lf 954868679756595264) (lf 1777861) (lf 1777861)) (node (lf 128108541542568) (lf 1130512371275055172) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81605370723237347941498886) (lf 13087473688) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 35737416622121) (lf 7527028273677414498334) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327403610181) (lf 1044920334828765192) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980628) (lf 82472499068936) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 47830433718279) (lf 1135002774548742190) (lf 47830433718279) (lf 47830433718279)) (node (lf 1107989974287270054) (lf 94569274638376) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101272217) (lf 1130494775867523092) (lf 15101272217) (lf 15101272217)) (node (lf 3449251) (lf 107761669537806) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459918) (lf 6641512492847125954576) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 882795697320525860) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424565) (lf 108862791794726) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p35424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c11e47ab83021f7c1b0c8810f550d761b083bf06b949663ab9257a21607ca92ac18f0bca15325ebcbd718a20fbc5e44bd787ca0f7c1f08bd6a4a7494c7d181b52041494e0d981b91f4d49468318ff9066a3eba927c20d008e08aa926c4030ba6472a384c39d07322ada381c14102d51ad638486090e051ac635a86070d61492e24685fe8fcf22143f352498dd61bb464752478c9608ca922c37b06e60a42921c50d0b51490634386c6a47f02dc070523d8daa1c0291dc6d50c8e1c020ffc3c3077a178c0ff4f6f88260df27b2c14103493d867b78f5f1eca3d827b9c6050c0e1b1a439c80710e53dbe7b98f6f0e563daa7b9c72f0e5a3dca7b2c7291ec908661028033056e086291cc0b7021d039605b80e4a46f1cdc3b152358d521d7a919c40f23350a7e16482d1053e038a918c71b06f6152a917c3730a9548b620786c6a45702dc071522983c2038a913c0b702214896108829f0049480602d9200a447440c1d8816aa443103c215521f85a61b22874c0170c41433e330846588761192861d0cf0e561ca486150cfa19e1cbc874521d8cda1b1290dc43b00ce119a90cc31b07b5485e0e481a4a17b1c8438f90bca42b083c3378620a427016402d909ca42308f4907c6cd0f1148361e185a8a4170b4c365520981121f3e3e7920791261e2a3fac8870fe9481633c823b24071b3443651f791221fc2450d1f711420222900c43b08ca47fe04491fd904622864488788907f2284451883ea3f7005400d81109087223c42151f98c421ce436d85a8a3ef081c3ec823ca3eb198c33f51f3840a45fc10e4897880210723bec8970efa21742f6488d91361cc43bfc77f1119114621c84509e6700cc01d8f32a3e3224441151efa3de47c480182531fdd47c6135825f1fc947be7f3901504b23fea8f6c2050431289e4fc839b144d47ae17686c88487090c36451e99bda37643918ddca3cf10e43148450a3cb1e543e851e3853a0f6a8f0c32f0c5600dc10d51df853a02e408751dd8df61d328edc14102d947660fe84170d95475e24b85ad095903ae0c785e50401039e073800b01d544a620a9128a397472c2f651d5880e03f40fa51b9880246e28e9c6f70de218828e8c7110ea5473e1f786990e8147362f791cb884247264308863102107f60ee81fc8ee317b428181e68e9f17243a741758e6e1d343a786d50c8218820b7c16f001a05d221ac20d008219241a68287046110ce21a83bd08651dbe00387710edd11ae03c846aa38f17bc8e2c7590f63442442d4547911e1ec2235c4430a8e19c423551b780b6048c8db9010a38718ac10c51b78246015c7e3812300b2014c2218ffb0cea46da8e0c3810a9a0c6c2728172a37f18ec33f51bd86460f6a8ddc31b06fd46e61f28420a36f11d4235901508e6151c8098723203946d6220820d009e00928d9c4e50b5135b66b68d6b0b5146c68d7886e903f216440f51af91261f3a8d6c1410faf012c1aa81708ef71dec3eb40bf83c202fa8d5c0bb022146a6336867505dd468611080248f0b1f2c2f7878510c91f068d087c0a34f1adc17951a58f021f1a891c85b0bdd20ee891883aa3471a1c36248378b9e16c426685ef106e4686451885aa33f057c0b28024a33b185c380519b853a0bca8ccc5c50a39465e221846aa32b110c33a846aa327206c3cac8870f2946461fb8430a31f228c41b47a591021e9243cc88710f1463636a86fea3171cdc3a7518991262062002c005000218bc34d845110f2221c40d4849914621228c3c7a110b91e063c0883a8fcb22643f25185a22e21728c1c849114622528c0c77f109545fe40f88590fa945f61fa9150909b2064449884ca2f71ffc44787b8a2f30a748a1517783ba078408851758dd60fac39f51738ffe223c44d51718cd61b128b7c29d05dd45b68b687290e5640828b6d0230e5a4112813d02720921cbc828516b8c22185c36251698c0a181c3625167a1ea22728b2c1e90e8203043499150a2c71d5c8b0d1091129457e452915da22e45228adc3f5085545261f49148a2b30ec42155157875a44028aac387079e0bda8a9c21104260f6a8a7d14f083d454614e82cca29f43ec3ac514d893a16a28a5c73707fa1aa43a851498b7a1bac39f5147a262107a3dbc80b0f4322643db47838f061e828a2c3f9053a087c8a184b90591450e10f83f9058d1ff644c87fca283111422385a8a27f15642708506a27b138429b513b88b6009289cc1e70e7e0524370851ea26f0c6c89ac29d07f20f6a899c5bd03cd44c688b880a8f0f1e1c4248536a25f0ea40ec512d8b7a1cfa895c16703b544a60ee818d03f9449e3e686cd91221f62365c6cb0c1e1b3208bc3030841045608a8013022d4496456841d10271e1440948678bb61d623b6c76d10ce180a891c885115144863ac82e111521fb644287eca23f177c3ac47e991461fa288ec1410049446e0ee81fea233139428f51179132225a88ac421222707d4888c809221f228c3e0510d83ea442e45587c990c61f22884c8a31141441e2159105877e0dfa881c3ab22030fcc21550ff87f20b2287ec42121f722844518808a1f310041f182fb0842032440890f783d243d63c187bc825303240f481290f6e22643ce44258b9e17ba211c425076a108a879c5b107c6079a878c5d3080607ca2f9c0ad03b517c62f985830be143be34883d50b51) (ReplayFast.packedGroup 6 0x1f4a96bc03b08a6086c27992d6a617195c132823aa613016413292bea2db0bac8b646dd882a0e02277c4ef0dba051a936c06524d94c1e1d3842a904f1034216406180c2149416d8826a60b0c6c1ab53038ce6093a980d18908a14bfe1528620a5fb1c4456d52fb8e8e1ad297cc51908b94bde30786aaa5eb15a42ae8aeca32718bc0588035056a03448c98450a5e745a48fa52f18cc64bbe31c867ea5db0d3c28d52eb881e10ba974c5bf0a394b9e43692d58d9a49e2503c5690aba281a965c6cd04794af63438858a54f05840a352978c66114a25dc23d0976119a93bc629112541fe16b823a8ee70ef41c340ff8ee603fa833c2d720cd41a620881f89f873f0c7f54a5d94a60e3c52e47998642051a131c26320fe41a412f90708ee71e643b95085a4de119a841c5e303f53fb6058876e9f873fb42958fc2a0fb4214841872f20f949d624e80bea4cb380470185a8a2ab104c8aa5261a46218a401c886f2312114a92ec05f05ae195c11d52318c5219e2908c4bb24f1481615691dd864e1dd28e8d16b259d470e20a90738bc6446a835c6632345419e07f925d0475098e131907304b641aa131c26304ea419a8b6c66f049d43be3d28006a17b06b494b47718b621dc2813c6732461228e12e92a691030164440489984c24842094c3ed0251224e32b92049123189496a488f83ba4b2a442c65924e921ae39d90ee90d345b4813486380aa4af2430c05924ed216622092648a7b019c29e48578876498242ac71d2179214610291c2909f1cdc8ee48158bae474210ec2050439086e102821a889f10e422744558872115211fc207047d08de103823688cf10ec233423b840e08ea11cc2070471118e21d84628f9720543e547bf902a1efa3d1c8150f45200e4318802908b218c430480790c621123d9c8630f651de640387788ff3201c3fc4791900e1e4224cc85909311dde42c877690532164414479790b21e5a419c88510651e7e442879e8fff223c3ff47fb91321fea3bac8990ee920c644c8830900b228c402431991260c623c9c8930f251dae448876a8c0721ac301482d90d2180a2c5c8550b152016427858a9007215c2c547fb90a2162a24cc82d09310eee40283ba8eeb200c1dd43198ff60c62003c775000d1dce3b980068ed71dac00347778eee001a3bcc779000d49ae3a2864124d514960308524a4f3019c93c5247841a491a10cc6310431433e03390ce9e6700dc79940eb83ba03aa3a7c7370e9d47562ee91d4a3c309bc8f0515b881e456a0a3c1df028d1b7e39c86de85530844154424f841e093a250c445094108ce106823284630834118422d841a08b2117c20d045d1176220845c8d231cec348474d8e6e1d323a5c7370e9513c622384f08457083411541fb83ba07ea100c1dd040107e60ee81f88ea31cdc3a8512d87e244b28a5c5c922954b961e783c906fd4b8e0128613049d0d0e272854885a30d0c1ed42cb85960f0416852e18292075296fc03924c54b760b5801b01c1481612f9204a5b71a1c35552d9882644da3dec7bd0776218c40252d7864a05c296ac2750cf14b4e1b183daa5a3187c30a871aa59f19ac38d5205840e0b649025203a40619e28e3c5d1238d4b36057800b02254b2e20a81f8a5931dbc412484191322102931c4390c52498a963c7b7083549b621d926ca48701ec8ca4143828616a228bc5172485114e21c8452847b081c11e52c5840e195c11e52c387f60f6a93ac2070a4a0b7493a52c1823a0222941c64125054afe01581b5011549b6295846690a7081c936484b8b16212c4478852a57b195c93b52bb80ea465a95cc629256f194433c52b5824602223ecc8910fb21f7a944c6d50c8e4a22959c6730e351a2634485a8a5631a1c3a286aa90e71e444398678a55f21cc3c852ad9032022a2a2c13b035a06022a1c5450a85221e2e2851e90ef224c43b487f910e21fa955c2b50c5e12a494947ab80b606a409d87aaa55347dc18847ab8a661eac93c4801914620041dd52a7840e048416b808d241e08da93bc20704ba49da952c639011d149632c84cb08c91486290858f0a4949c60339270a5470fd416352a18c7647d294fc66100ce10ec2b092790976119a413c0ff0f32209a94ec63b2537199433f51f7a3ee1f6294cc40d06fa0efc21552978072140409d845303024a5640b87a791221e9a938d271097649f2949c6810d354a461a7816ea51f184c30a8024a51b0d941ed453d8876498493c84bb8a7a20a2259c4bb096616a22a1c5430b514a2e02d927086eb0dd41bc83daa51314641a787048cbf081c02c865e811f1a1c357408d811a00040475287887200bc22952858cc61b22941c6d50e8a1bfa940c7a10f85481e15283da9033481c40c527f805e154293ec2070cbf197c11e527b8daa1c6a93cc2070cc208f2908c207035e4844046527785ae08ea93ac8290a7a08ea939c04523b549c621d865d0a52119a411c823035e22443c4808aa4df4624412453d90b21f8229dc53d0a7616a2936c2d9047549ae35686170dfd154621c863309fe114a2a7c54f0b2e1542934c57124cf13942a652658daa191c31052638a02114a930c65d0a66119a3c7c08b070b21643c7438387060f1c1c2525f807a04bc07251e1840a47823efc2070fbd49763ee8799910e1e6292dc0090349220610382610476483c04547df8cae)) (q (ReplayFast.packedGroup 6 0x83ca5980250886182c69a822f0a4a09f433c8d1719a221c4017805b070a0224a5ac11b22ed52ce0f081df236a34c401380410096334468c92610cf214144388d47070a1924a5881b31a5a09eca5754b183c2077404693a90236044468b41f182fa07c2427c5c707f6213a9bec67500f64df2a57c34d045952b606781e8a95709041d48294a93b111c221854aa79f16b406781e9279e5272a54c6430c82146aa53c211041e0bb2a52c5b127d9067e0cc819f0049528e2e885b10ff55286272856f0a39527e15182f2a93b16b4257549b8de61be4310548f853603dca475499882a17940d081fca92f18443028704a92b16c4a3d5493882a06340fc41fb8bca063c0fd54918bca063c0fe548f85fa10243609120a91b10540ce81f8a91716c4a3d9489a30e17b2a43c5cf290b16c4a3d9483a30e17baa40c0f503ea1f042f847a38f462192a3fc1f528fb1f042f6547b87da03240f4547984820bc2a24c4e10ab6141a8b9c40b28910bd68b9833c848b0ea4122828e85e30bd41e482f0a85f1764a17547789c22012a3ac241070551ce2d9935aa8e3104ca37c24128db4b94177419383260762a35c63f046550363ab93df071e5032a34c7110a6d519e36082e0a8cb43ec3ab54518b865142a31c6ef067551862768146a2b3103c8ac545f87ee1d749d8545d87ee462aa2dc3f70eba10c2a2cc2ef23a20dfa88fc40b223d515e3af8432a8ab0f9c10b83930679502e0a4940aa8a7103c8ab53938eba1d348c5864127261abaa28c75d2315513e1a78700a89b1b6c27853dd87e64f72446c711111a44b2a25c73127be1d5aa24d10b03ed469e07691a6a88f191411647ef8f921fba9e9c5bf27a51b1e33586c6a88b08b432486450ea1510e1d68432a39f16e48e75441876e0cea257c497095d14de27085590a6d50fe1258f6ea87b1014a0fc5d7283d50ee370912ca8731c44a1bc4050ead225e1c58896a60f10349835435913e4f92a19c3a5085520fe27085590e22141c41f8756a8631764884942f8816507a8b1c5d908161c448b193e481a70364069542d843e0d5a069c0d3004950ae10f828ea8530c6c1ad54278e1605dc1c15425a2621d02255c4970955508e2748146a84304d416648478f7e211aa0fc7110ead507616386450461506e44d873ea8330fc42de86930e81505e10f9413282b1d141645413843e0d62a08c3f527b9503e272854aa81b1bb4398540b8dc20d6aa04c5e10aea17faa03c497099d50161f88740a807059c1ad540180e600929dfc609277d4ffe06e82cca7fb16d48ba51a5a34a133a9fdc5e322514f5e20b93d6a7f315742f853f7881644343ab53f58bb6125c41d53f381821a4c16653f18d821d629f7c1591f7d4fb60a781e6a7d7445c8ba53e997561b045c6483b8eb220ec26753e78b6a1ba439f53e58dd244b29f1d1610e7d4f8639893df8efe229a401c4e10eb6200c45553dd881e10c29edc40f05e54f4e2f093d2a7b34f3c25641eb82b207aa9ebc10920e54f562bd85bf0bfd4f4e2b685fea7a3042417953cf90661eea9e6c70b0ead4f2e324822ca793226c3bf8734a78f0fac8ba814f113a43d40f353c5894216a29e1c7a10f5d4f063208701277f185c35553bd881a44061cf9100a777012c11553b982ee1c2c1c053b784820bb29dac63f04594ece5fb80cf193d4ec620683a7085d1f1e3cf87c6a75f0164330808b23fa119a9d6c63726753d960e18f6493ef280c4fe80fd13ed4eae133933aa75301540908084a74f06cc99c87cf01194b5696a8788a23b01c488e53a58cc208ea961c7050dfe0c6c96153a3a676048c90453a18a2a1f5a9cfc02d024648249bb539d85d6068408c539b811646dc04653998c5619e2980d3010f154ab601781b9255a15429cbc02b257e206493152978a0a4a5a25dc5270975162e26787810b1545b6039916ca72b0c9410d53938c2e1c129c8c65700aa4b2c3c4538f80564c9a9c6c047045d4e2e4048420a7131f841c28088a70f09a431a8335010a4e163e7821aa6af012c9ab52d78c6e4b5a9c1c5e522354e0631f91f4a6ff18ec14191f4a6fb192c0279318a6f7012c324835504614de62fe813709b94dde315933aa6eb192c027845ca6e710348ab53719016107a9b7c655005a4db63159362a6d700bc04553698c2e181c38253678c561944991933aa58300a402a92c0a6cb05041a58170a6c721cc04447d38fa6086a9b0c1b901194d76314935ca6bf18dc22891ed09460aac072535d88a611442d984e126b712bc9acc8330b154c6e13f931a90a7196c4295357851218fc9aac34b04614d4e32d8860a69f0cc49a753518c6e11429a4c65b005204749a4534f8c6a086a9a6c49b0d214d2e18d83808fa71f4c0ad531f8a024c7a9a4c2dd268f02249a2d20f04754d0e33a824ea68300a408e933f80aa14948fe8086a67b1e9c3e6533b80660ac48f6533980720cbc10d533780c608f299ac64904614cce18d841307014cc62c6854ca65f0fe48a8532d82ce44620c4c189028d4cae2079102a64746bc991532990421dec10d53278a02114a992d189264721bc33c532184d64c7e31b91ed263b45fc229531b8cd218fc98cc24f04624b6411753178c9608c298ac2fb13f54c4e325822ea59304ec058803125914c4603581c7015d4b2621d92c924d94c3e020822aa61b46bc10d47d38f4a) (q (ReplayFast.packedGroup 6 0x3b4169811b01a20c4c5f380b308060f8c2ee81f50f861e843fd84fb03cd027e1ea83cb0c7a0bcc09981e103ba0f541e5863d02220bca002c3d5079618f417982d311920f0c16681e103ba00146b48027013e21dc6688043008234c4a5c8d250c5e0c448f68bbda35e1fca43bc2b506221fcc43b91af255608645bbcb77009e010c6714b7799e601046ff409f8b4e16546a18d07056a010c25f8e8d09522ddc04f8a36800b0f541e5863d05de0b4c4648027000a52e45de863123da1f443fa831107aa0f2ca5a82f2800b0f541e5863d05de0bcc46483c3059a169c0ef859503c207748da84bf000a35a608d8110800b012c0f081df236a0b4c01380051ad207840ef91b501121e2c3c4878d231247c43fa8311056a34c468c862f271e34dca5b848b1a7535a66a18e8d056a12a41208b76800b07840ef91b5000a02343c5878d23121fd402d8311056a34c468c8d350c5e4e3c2398d36800b015c02d81e103be46d40ee81a71ad200140d28e0b1c5f0dbc6c681b31cc9382e02b800506de382c29f81b303723642002c6811a3a00146d84e0b8d0234b47308005856a12a40024d6980ae366c6dd81b306de39ba5dec02729723494706812306221fcc3fb8877070a4aac6ff804d1af64e6c3eec1b3035237ec1b78da88c7b1f7431e8dc09293174ca3f487f8246009c2d3859d0b2a168c044939b00b606e493284791c0918f643f87dd0c7a0944a65826904d6093c3348cfe8c7b18f43ee8de5297208643e887f51a7e07840ee81191aa918f643f83c307aa0b3446487dd1bca52e42ca859d0b4e168c43580271a4a3344318826923da1f343668bbd0c7a349c02c88528c7b1a046928631004e09a48f691af10de1f34102800f00220f0c1e892b71a7619a41418d2d0c7a34c421c89490eda1b44310863b1a8e0d641988bd49293196423a8d348c7b34b46928205001e00441e183d1009a18f468c83570c420cbc368894917761afc3b64bbd87860f5416681e103ba53545b9487f9a4216542d388c9008612fc1e183d5059a1f746f294b903c2077443f8bbd04321f4443c87f5255634fca628d609a7f0b6c08f8310977b010c0f081dd1bfe12a45de8b7705b6027c0878d5690ff010c43f8e0b1bfd21fe128804304d6094c6b484a91d0a21fc70f47dd8fba379243fc669049d1f762ca85a703c2077c8da84bf1192012c02083c307aa0b34340887f1a7e34c46688d190c5e1f74693824f0c9e19a469d827729651f7612e87dc9a7f0ad469f8e0b895235a65de86c117cd34fe15a8cf31a7e387c12786691d0a09dc5bf4d3f85b209745b9487f809601040f081df236a009c128887f056a25c46798d89024634fc70f82d90cb6016418891f7047534fe12881e103be46d413d827f1cc23a140d9865111224abc9cd4971895218bc492d2ab10f6241e40f845090ff0944340804b008207840ef91b51a62334468c862f0fba349c13f8d3b0ca252ca3eec1e103ba0b6432d805904761f6c3ee918910fe4e3c3618d370232345c26584731a6923261e183d5059a077c1e581e1299e24941068215236a53444648025120e25c415a94bb1a86349c1778d0385b225f24b8c4430b2a169c25f83d5079634fc76e8e891d4a340c1778e2f05b2033c4b84d038cb200d4128827d04fe340c765812300b6254e04492af2461241e6f083c307aa0b342ca85a703c2077c49291b5097e083401288c9042a533c1e594bb05de241a492d4cf07860f5416681df079607844a994d329722494177820f12c60092492d4b903be07840ee894329ae241c76e8e0b05b20b6c0198e2f1ad2083c08780250236184ca61824f1d9609444924907928607840ee811903be0784a60820f004a110448354d7928607840ee8d4329ab0b6c08c8d16a9735354a5c8d3ea9a7254ca6783c307aa0b342d381df079616540f084bf0882009410782ef1ca653044a194d529a634faa6ac2b1056a382aa60d4c105b60b5c71854c18b4e16742ca85a31ab20b646b64e5383c2077408c4953a99e0f0c1ea82cd0b4e077c1e5859503c207747298d2b1cae37e44a982b7097e1104012820f05de38644a182dd023235724a9cdf9056e077c0f089530952390c2208025041e3864241848119d60a4c12b8922919334ac72983c307aa0b342d381df0b2a078410691b529a2009425f8e4304a2110c254862f006a391c4aa80c911921144055882119d61e44a6054d39a4e345c69282d70566250aa68c1df03c253429a3c1e103ba04648bb82d302364d1aa68c22f041a182c01254cf83be0784a668025297b184ca5e54cd8c2a186c36249578806107a4a9c1df03c2254c4aa8024920f07744ab8955120e03f46b084a91a2d532ea65825304d2339aa65cdf504ba338aa64d4c904d6097c6fa54c99c12094c71554c7826645daa62c133021d52f630c86c4924b11047448637056200d42218ea5124a0a14a5e8d02a98722ec2218ea504d6214449287d501560e1468194c180b60222a5fc26b26474c8c42854bd80b64e8aa5dc60b08861104a5d82b512c552ee0ef8d311a6a3494317822f04a209ec13e827f1a5a334469d802f00b6195433c886f10e246241c28453011613cc0d381b302da34624a1c1df03c2250c4a08024a9730acc69254b7841e077c0f094b704a209dc6688041004a182c11754b783c2077c8da8d310ca2) (ReplayFast.packedGroup 6 0x362402588c8953b013438143139b9209dc2aa800507aa077c1e181e10e5e1ca43918be7236a0b1c54e83131a8e39cc707939f00b20dc47194a9d84ee352c709939f26ce016402a8ee71c6e1fe46b8431383c2077c8da844104ee0c4c9418d4f1c2e4e7c9b3805915390c4e0f081df236a09dc28c8e0b1cf2353c70b8e8900520c4c9bb4e0b8e8a382a744c1b1036a0dcc6b94e0b8c8611040ef81e10d5a1ac430d913a97cf16542d18e611d223a645f38e9490ff15546e4800508921cbc39487231c1609dc43f4e0b8b2a168c6778d0b1a26343c5f3c64125061b543a2944f0a3921fe0028dc90e5e2f9c705918910de21fc918497192e219bc3358e3692e33b9c3398e3090ff3724002872f17ce382c8c4886f257200bc3918729089215542ca85a30c9e195432b89710a3621fc2ce85a31d62388c36a902692e3001443f897097cf00bc39187290c521e2c1c2918910e2114c95c85591d12193c32a8657005e18a422984f312e2110c5f34e89870a21c495c802f0c521e2c8c4845309e63a943c491f11c763a244b84ea59dce3bac9418ee29d1319b43438443070a21c495c87890d9a1e2c8c4862917ce016490f823a9c77016c233487f8aaa16742d181e1232e21fc71b854d1dce352c9ce92c11ae121fe23591a31a8621fc6dd4e0b84ee00bc31492df08a615442798dcd1c76048c9cd8089034e382c02c8e33252235f2705ce0b1c7734646a3834f02de069c0e2808b00ae3472705d39b034e06c4705836f02de0d3c6de4e0b86de35ca6b4c1df009605b25f3c02f24fe114422984a309e62dde5bb91a31dc52dde3208a9d1dce4ac47794a9d8c821b549418eeb1c7628de343921492e33ac475a92831d59254612c8df89193077c2ca85a302da4bb40b5487f83624e6a29fc1df03ba14fc0d2487d8c5218ac721804f1bf121ee11382c690ef016402b8e1906de36ba435c25104f209c471f93551bf11e5e02d826d0f2d1fde13087978372022a368c1df03c24a3a186c2dd1c3107260ef83cb07a207740d281c906fd08161898218800b37240028de0810b015c0d48084800b0f0c1ea82cd1192001466f8205008637442ca85a7008612fc15a8796840b009c6688043008200fc69894b91a4a3464102848f1a75081613588510faa207c931848d1a6d001669080051192009c1e183d5059a048c18686d100b608143f98d671ca60bac715825d0cc24d1a3f9c05b0c4a09dc32a9362840b016c21d8123004e02c43f987f71d0a013c0268e091b2a081413482190f9a1f543b58385029602123fbc1230c791fce31282770caa21cc96046d1804e1b4409182b51d4209dc3fb878b0fb61fcc18882d310d601346c68e531ac649749d48e23035206cc6da887586de3992435c5a70b2a12fc3cb8e7c8fef18942d381df0b3a16542d181e1231246bc10c9265236a39f43c9c4a908a11b4615a85a70b2a07840ee866d08da11cc25f879310d6046417587971d0a387c13b86d08f27048c15a863d0f263a14169827706224b041c287f690d70ad46b0879789522fb23c9c12300aa18f4742879304ee0b5c985920f25811e4e02a8e851c3e3a043128277049e4e8c6ff827b0e5e3982368c0590cae4d1a189c7d5070a4e6a186c30d04d218c499d87d5070a0014464802703c2077423a93a32582016c02c8d630f26388a186c123056a232401383c307aa0b342d381df0b2a168c0f0830d0626094436891b5009618fc1128289097e1e5c43584a91cc2387c6c481b300b202143c486cd24fa3a5436a870509161472435c251179621ac6be8d891b0a0164317839526020212435c5950b4605640a78be9153a15f428e47978b2a169c25f83c30b461d44291879717962fbc5f486ef02b236723cbc4a91cc23a446c4833317a91b460138df500b209440918797090237fc317845110320222189c30d056a01fc1e183d5059a0c4ca658b7e86274e04002430d800a23241e183d5059a0c4c36893810cc6093c16982730712048c15a83c307a221fc3c692a10fea0d64186838f16e91b46002827f0da21fe60f081dd0f270bac08c46d18626048c15a88c9004e355c05886d10f161e4c0688797895212046ff46d180aa09cc013808886270c4c13f82831bf50c4e0028663062618fc33f463d8952464a189cdfb06e2384c245937f1c0a1c7c707409f87a2168c1b88be6800b2324007801107860f5416685a70b3a0f2c2ca83d10b4621ac31e82ef000a094404f826904ee09cc3cb83131c1a3b3c3688e6e8f2f0f442d18d251a7634b4368c63f0cd20dc46b443138b2a169c464859d0b4621ac1ea83cb0c7a0bbc0028251013e09a413b827310ee12fc1798027001e00441e182cd02461b446ee8313095211d473e4313856a16742d18a370626398473e836f06e2465423c854c86270ad40ee8b130c5e4aac43d887d0f2e207c3fc831308a91b4636889711d091b4632c843b056a1a043348b771bf6398431f862f255612a4310887512a21b443b64b778cd20f442d1836f06e22ddc31f8d698c422f9ea5786de96ef167422f85a30aa637fc6d48e13095214cc5f54877809e1204704409f800a232404f887708922ddc135848119fd21de04f8cd1056a0f0c1ea82cd11920f2c31e82f31bca009c2d3859503c2077425f8cf30c5e4aac254887b10fa2c4c3cb881f0ff2115408883138b6e)))) (q (q (ReplayFast.packedGroup 6 0x5304334824f050610aa483d19d0d59183e00284810f4e18e404f8dc907aa077c1e585950b46078435786190c36183c0128953120e122c33f851b05060a2417780511ca63a94a608be707560ec40b74be7800a1a4c5e28c1f185e309c52583e109b64f3c61f490792a612043d38dc917ce09444838ce297cf00144a981e103be18e435786190c36009401384810f4e027c6e483d5079633bc3d5804b05de122c23a8e531d4a353c689878b0f1246248f88dfb1a162f9c7404dfb9d5a3b8c2928d6e9a270224689805b1cc9353e046878b2312353c6988d0b1a8d353e6a78d0b1d1a39f49a08d609a9f3ab477193411add342e94b927f1b2133be00285950786254c0f081df0c721abc30c861b004a009c24087a71b920f442d1805106b2122c28d816f034e122c6778d251bfe3814707939b103249fa677cecb091611d46778d130f1646bc9a78e91275a351a4a9c1e103be001431c86af0c32186c01280270c1e1ac424087a7013e37241ea83cb03ba1d14245847512a6394c17787ab19b6338c67781110236344c6858e169a270224046805b03723a72685cd4f0f1646bc0e48e9899df338c6968e651cc237ec02d86372745338e13482731bf5336e141867e92a704dc245859d000a1ac43a285950bfe13723d3c09f1a0e334400286391b920f540ef83cb03c21e9c35686b10c32186c307802512a6336c67382ef0cb6394c66a80b1023e017c671906704a2096ca6594af19dd338e265847519ed336e6e4809f000a18e466887a70d621ab43078cf307aa0f2c66d8cff05e5336e2518035049e394c13f828319aa338c67780b1023e0ac431b93ab23ca03424a9cd0707aa0f2c4a98cff19aa0bcc16d8cda99ff135c8bb4cdb9a160f0c1e8824f04fe0a0c6718cef06b20ac41988bba92a733cc68586331a0e0f541e58ce705de0b647298cd5023e017c4a98ce719c6532c99d912710a5254e6858cf30b2a168c0258cd70a46141426b8a488f4f33cc683863907aa0f2c2ca85a30f4e1eac67382ef05b2254c14494af26ae342c66b85230a0a30d24a9c6390f56339c16c8d130e8a33bc1068cf30b2a168c685890712a6012c1128cd70a4614141998c0e92a7077c0f0897d0049241e1e183d1276a5344025835a8f5719a432947a79a0e18e43d387ab1ad2338c1588953120e344a4a9c59d0b460a0c1b8836f0916343c66d854d19f614b45bd490799de1d14685848b0e5a33ea3d5cce31a0e339ca6582d90cb64eb43e686cd04711e9e671864f0cd2199c67394cb19ee0b6403393ad224e08ea2a2c9070fa9027e4a9809e894b00b40148d24839309a49d6409f800a07241898dc91a7633fc014812319fe027c8d1864f0cda19bc9098e2b01121e249a386cd10c2359a04fc68704a2097413482731c563824735820f0cde1914a68809f002218820e4c005062637241ea81df0786078416391b5094a254c69d8e850052048c0e48eb90f56094412e82731d2a38ac7358ed722da0dbc6b38db700aa06c429680870f161e248c487a70aa21514769937b1b291eae34381c9024600a48b88eb90d0e3b5c3d5921d1d411eae02d91ff25150726091802908e63a8402d91a30c9e1b44335866f00963b5c7158d9504ba1eac0448db70f1207248f885271c753a5612e82731c560dc47354d6984a219fa4a9d06b00091296189800507860f541638cff08ea198c32284a519ce194e13f867e894b33dc33186450cfe122c67d825124e239cc68743139b92077c0f0831319be09dc4a991b50ca600a409184a51d2a35a402d8089070a21c4779513ba57214946b04ef39bca4ae46e84e95862611cc6ec4e379d7e4ae47404e2f80aa11cc6b24d69824600a40f081df236a09dc7548e7d257218a4437887123120e14229939b011213cc0d3805900ae35a47118e2f1b6912961898953094a337c6e48653024600a400282771c6e11cc8d1864f0cde388c02c93470112358c3c486cd10c538de4a981e103be46d433b8e368b173a042398e7c894b337c6e4831312a6194c091802903c2077c8da82770caa016c044878923e238ec29384a51d02077c0ee91d11d2a1c9442b8e61242e36c2252ccdf1b920c4c4a98653024609dc01486552402016c044878923e238ec2ea878b231218a422984510b66138425184a50b1637649bc8df08b171adc076858a8ca7194c69b4eb5a3fe38ea329cdc9000a44ec32949539b92337c13b83131d6a00a409191931de611cc4a98e04a327195402d8eb1011238141c28871246211fc6ff4eb59b9209dc69b84731d6a44ee08d91771d493bce13b86770b4e16742ca85a324ca4e7c9b3805900aa015c7548e231ac636d4775d16d06de0a5a76ece7d1d6237fa4a9c277273e4d9c02c80551d7e389c3fc8d648ca709dc4a9844303be07841068645236a009469880270096346432994b1010a069c29f8d1c8ca71e2c1c2918910e24a5c95c92311a8e350c32986570d0e352c69386d52429254e0ef81e11a6a3ad432a805b236a34c401789529d97048c6904eb59a4a34d4758c05b26dd3a9609081231a2d3a2603388929cf302c408f806189960182739c66b234521fe13593768627372400283d503be0f0c0f0887f062633446798643236a0b1c671826b26ce341c34387291a16344c3a286ac9c6f0014709c4931c1719b48d14be78aaa069c0dc81b51cc2) (ReplayFast.packedGroup 6 0x1e404f807f026e28b243bc65b10a608ec16e8d5c90d70f2c002807507aa01ec176805300f23784668846d10d6395c70c8d5d269234aa435c07910d635ac6b38d5924ee3582435c30d0f120e1436688710fb2218c9a98ece8fb338ac71892b91c3d1b2601480890fb21e22307c6270daa35ba186d2c11a41096e33686c880f33784128807904b6342c43b86d1000a01ec128807904b621dc3688005061a342c039807707aa16741e585a30c1e09dc7508db71ace35a4435837105e63b3c2a98ed705b635f26b4cea10996291c767460f80f2096c685825110ee1b44002807300ee391c6ae860f0996395c523c66f234521de43b8e4f04e237e243bc27704d2382212dc25b19bd21ae343807904a20f442d18d0b061a0dbc307827704d2382432286d1000a0064004921504620d341b886de8c1f01e418682511b5e391c727887704e219546fc84650c8a1b444158005013e34ac3c880090052021c43581a91b010c36186827904ee38fa186c60f1c9d01e603c82510c724a6a03ccd6904b609446d286d119be001403b807900e24bc46c88a47061a391c12e8e22948f357412e8d58861b001403883cb00ee0f54176809f0996291ca60830c948f04dc5234da99a2638626b4cd6907a20f2c33483868da3011c3684da584b633ac3348d698c7235a2675d4cb1c3237e412b8cea99f7190c702804d19f612d422e4cfb8a3233de3948e0e98531d9c3a64b83832a0752464c1c3015d1b4632282c3045d096e12d8dc500da1b441288dc9000a33ec67b425b8da2373412d8dc88da3094446481cf0da20dc45c191e892a312e491446d192a223241288d0f01461b4497749518132232612883d5079616542d188c912a201a4036806f00d60bb46d68daf1aa636d412f825305ae36dc6d492f126ae10d46dd84891ae636f429184cb1b6214146144951919209440ef81dd000a33ec4a88da5034a0dcc779495192a20dbc6d48daf04d636da67dc2c319f53bce2ce85a308fa12442a448c991923ae6004803d000936561e185950d621abc320874c9afb14cc6154951a992393c4a88e189193232409a809500092326241817704a216742ca85a3015e1234247847700a601a4036854b119214746be90670c8a08bc16190ef1d0a36547508ef31d7143be103865704be35746958e4b1c8e4b246c050678b46165428e859d02ee152c83390ef23263bcc70282591d71464e75082591c0143be6ff82591d09419e6ca82591af535f62d185950a3a16740bb854b1c4e388c70f8d7d1de714ac28081ad15c53b8e1698ee28fa718d419a87d29dc71b3411d4ecb81922502752c049096e48a274cc3d50786078407180e7008e0b2274ac04501c13a060ef81e1041e01ec0124e6b8c6e00ec90491ec9ca7095c0444e178bbe07d26fdc62504ca19e22a2cea91b7638c42a28ebe9bd316f4a024d919cae09747184d85a222107a6a7c07b268534962de87409a1f37246ee825f1b89342e6858e1904ee38aa685c25d04ca393a5dec87f177a0c42683c2d92552214a67fd0ef02b5334633692408a8b06c429593ae813f00146e48d21023e048c6aa806919bd0016002809f1b92348408f8cfe800b027c2418005015602946e483d503be0f0c0f08545004a08341638cd11171151604f8477091a120c00280ad015609446e483d5078622cc6908dd51bb2341c1638545019e22ea683c25104fa4a7c6e245459b8215146e84cffa98e3552002ccff013e37241ea83c3000a083410782c72992248c68382b1298e083c69383cb294e345c16b89269a0f083469280cf019224c426b88b6800b027c002803f004e341c6e48d0b1a4237446bb887f0faa207c931848d1bb1342e0208dc0800b341c04f8dc903be0784012893d04ea09ac00280af0c16343a002cd071b9207840ef8025127a09d404f800507aa0f0c2468d0b058e373421a8dd90e5237a2687cdc11b9a0e8c1184d0b8c32182c26b86ae9a0f377467fc48f013d151601a82b10c6e15148f64cfb8082534267bcdc104ce3732668ccd11a4133ce2d3859d0b2a168c69a82b124c9339e6fa82d71aad335e343928499ab37d4a64925d1c1133461588dc0970f0f541e58cfe970718e4494c6690cfd1e9e6c881b91b090c4e014938910a5027e189809f1bb9183e1398e6a813f027c6e4800507aa0f0c1e586390c1e0b1c3d38cd11a0e24a423a8cf70cfe09fc1778e791ca63352494cd0703c2077c8da83d5079619a433386650da2339c177804b05b2122c66b8d0f19ee33cc2ce85950b4633ec2a4851d0a0214a461847a7891637243d383d5013e0f2c17989290cd2199ca608d131a1609745c649299b921e9c75283d5013e0f2c17981e103be0f0c30782c7236a336c10685950b4611d4685824f298224a4012822700961474689825d00b22e0c0448b870f1205643668d9b26a63542689cd271c62388c73c8d5892535304494897504ba38c471184cb1ab1342e04f87a71b923a941ea83cb05e607840ef83c30c1e0b1c106822104fe0094a608137117d33fe1778e5299b700a40178d308f4f0f0c1ea860f058e001431c809f0f4d254e3348cda8f4f07841ea83cb03ba04643d582ee8c1f027c24087a712a6183a677c3c3079610aa4a9cdc907aa0f2c26b8cff05e63a944a98ce39496298c5f3c2fb1479254e6e48ea507aa0f2c17983c31496)) (q (ReplayFast.packedGroup 6 0x19bc15588510c1e0182337c07900b602243c486cd0f1646bc6f086870b2a168c0f080e905560b0c428860f19aa37fc107866f0882190c22e847f0d5633ec8e9851e8d9301e46f081e10972254409880e91ac60aac16180551c0202243e788508d8f378434386c909721b1a364c047008a002403c82ab01b21b248d788511b811b2636481df03ba1e2c4128089011604840d38dd50caa119c2939177034a35440d48d528d9307840ee805b00b201547118d6305d6043a363c047008a012403c80e702361b1c3c5808900b6016402b8e7d1b1a38047118db50c524e9c43a46c780f237848d786c71b1237fc315821b0d5e0cd43208e908d8f46246f0860f1b1a4a5c75686410d5d183e03c805b01120e144388860862701e46f081e11c8e016c189860f01121e2c8c491af0d8e1b240748049008a21f47218d8108a64a5c2798e5924d63652364c4a3097a479c72146c780f2378415582c310a237e2307c1e10d910c4e02d8de103c2046c1898027005e038c25e8e428627046c03c8de103c20c4c07180e1094612f415582c31c86479c6fc88210ef62142189c11b0caa030403c8049008e21f47218df90626039c15588510f9a1f548f8881f08ca119c22884970baa4d72189c4b91bc1000e03e8de10006046c1898e471cae016c4a880270caa030403c8de10092011c7218df90972039c15588510f9a1f548f8881f0c1d0c4e08d8de10b4e16742ca85a302420c4c3638d6d12a200248bb46c78caa01e46f086c7097248a407380270092011c1558dff0c564c8a363c65500b6030403c802f257221bc436918923e2183e2328467098e13049ae431380f2378475484b912a23a940738027008e39f41558e01257246c4428400380fa01e4189820f0c1e000c36f8ea90ca21b1c95c862910de21c48c4838508a6022404684f300ae069c6da836f1cca06cc9398d8c8d8f01e46f081df03c239f42208049004a1b1c029936c8dbf01e46f081e100b6195490080890f160e148d788710dbe1fd44308e8d0f1a12f44288863855603a2430c65524611fd632a8079009248c474646df80f2378426592b91d62018402480471db9018625c81e10dbe04c40714003841e01e46f081df03c2009c001802f005a1e3436380610dbe01cc01284411dba0c36161830c8d8f169c2ce85950b46078493286c71cf91e360f08e8d0d8e383236fc1e11ac21b1c6ab460f862601f403c8de103c2183c6be86c9804e1b22307c0730a7b04c48bb431380fa01e41ea83cb05de0c4c02c853d1c8e395c442860f1ab91b26017802d1c8637e4363c4bd058603a2307c1dd0262045229ec31300fa379402c80791bc207844298d070fc20aac1c28089004e0c32189c07d00f237840f08e231d6237d41618047061b12e4074407d80f2001404f805310d601f403980710a7a0c4c1868d271c4636b4014865501121e241c291f110e249b43ec847f1c4d0c3603c800500fa01cc29e886b062601c4029809f0cae183c66d8029005634ac69a8d1d061a350c68c8e891132189c69692891a8d183e002805300f2195c04f88a086270014029809f1c9e34ec71583131d9d14f603e8de10d0e0014038807310d6014c04f80790a7a183c69a8e230d9236d2307c079013e0014029886b00fa01cc0388de10d0e14f43078e730619183e03c802901121e2436691f10c1e36b4905930a8c1f01e442b92790d6e37844b891a28a7b3a8469d8e2b1b6e00a4330853d01123b5c3c48ee30d8d0c3668e8d270a7a352a03ec86b19e601f41868ea0862319bc920430d9ac6391c03c8d351bc24b043c486cd24ba388c00280530012027c5238d351ac601e475493491a260b6c6f0864500f24b043c683850fea21c418892b9055639f4117847f04f63a743978e6480fb33cc435800500a6027c03c807d0caa218403b830d00520224900878b0f120e148c491f110e21b7c6a9926d1aca183c6b5847f2275183e02980771aa6215c6b886551bc2191400c80790d0e485430786788dbf001403b8de109961b7c5238dba8dbf195402982351bc2215c93689710dbe218c8d18ebe90c708d44b88de108fe468c74646df846a25c46f08645001200641e885a30c52114422984a309e62ddc431827b04620d341b886df146e3b9a5bbc9711bc21cac5bb4863a34639ba186c65500f2345c68e830d0f161e248c491f108ca119c93684c3099234dc23f8cdb26ba34c2430c655000a014c03c8de107aa0f2c176886119b600a46958d171a4e218c44287e11a8620a4343847f08ce1b1c69b85291a9521860028053013e01e404487890d9a218493c8d5890c30014029809f00f202243c486cd07960f54176886124f23862430c07924ba1b2c689407d800a014c04f80791c9e34ec6b3802901121e24366807d1b6e01dc715866110c101f67278d671a760014435807f02ee01f473c8ecf0cde342e8d18de099e721ac0028053013e01e41ea83cb094a02243c591af19e6342c6d2c24b05d933ce7508e4719e621447004d0b800a342c03f82930492027c0298079094a02243c491f11b4a36f47588d909b7b49046f04da5800a01fc149824900ee027c0298079094a3784044878923e21e2c8d780171c9e382469d8d671b6e4eb49d18e7910ae3a1431a8ecf1dae4af47694d919aae14947064d7d9c8e35747278e570ca235a626592009a17) (q (ReplayFast.packedGroup 6 0x22162da815107e2079a43ec2411edd21de2eb84050e2251943ec487587c20c2420d486b8b6e51ea2a2c5bb0a89218e2e885ec8ff3216c2f647f58b9a1f762d885ec8fb30e6c21147ab83ea1f1c09547a7816200c467f478f8bb205f40f9478d8bda1b7e3d887568d8f104c9db466f831a10541be4653879e0efc10f82c88c1f0bbc17980b72801169e1f293e68b4716f40f4459d8d521d3a2a2c0cb03d108ce02382c3046514f63208a368a4b016498544a5a31246bc96b4485809a4be21e5c03b0c6e114a030c1df03c20182186c74501d317f43af40959a4204746aa408f866a086a029d2030475000e001805319bd01e61d8828e80a7014c75c8de1012a01e2029ceb91bc2014c03cc0e90009014e75c808f00f237842ce85a300de01b404d809900d201ac2a5805307960f5417681dd144627e45068a2b02fa36bc6d682d71aa504d631b803b0269090e06e86aa811f12340474135a52e0cd499440e9826a2542047c00319bd01de01d863723d9014e08d8951013d000e00184751bc2000c047830d090201dc6e480791cfa03a4002809f00a602243c486cd090a167403b85950b4e168c6f08003011e120473e80e91a6a3724186809f00f2001402980890f1646bc0e492650f121b3431c82431d5221dc3d58e2281d301e46f081e10972254409880e90236358c16180551c0200b4044878b23120784735853d26a112160398e2310a641ac7544077811e000c0ef8077005200ac2928cdb094a346424293571a6e34b4307817306aa1512307c0030a4a01dc014802b1a32336c2428d37094a4d5c69685190a8b1cb46a3452580ee00b46e08de1011e01dc01781e1058619bc074430d805a00bc0f0848119b60c346ff407780b6023c00180791bc2078403b8545090212e44a8813101d2046c15582c301121e248f88d911cd635842928e8c8a8b000c3318d0a8a7f006487440779bc2000c83580768487198c34383d5079647ac97886630d0e090c002407780b601e404f80890f1247c436680051b92378400186390a8a14fc33480770c1e180432c8d432746194c6c8460f80b602243c491f12402119c3078dbb0a56122c75f460f8996354c245852b1ac9151602d809f01121e248f886cd000a01cc038860f08ce15144298dad091614ac7134545800a01cc038845f09161512307c6590cc238c229fc45f1b5253049d2453d8946218a047cdc90012001402380450092009c001807907aa0f2c047853f0cd2183c29e82f3049e0a0c363805b0f1a1b7c0d9878f01161dec3c491f11b211e3e7468d6102424cfa36fc009000a01140138d9b0dbe354432c8d688f1b39bc6af858b8cb2162a3bdc08503661e3c3ea46c79cfa36347008d631cca18dc09093a68a7b002429e80048c1f000c29f86691a1514fe29f808f1bc2000c03c906b0012388c0138e31170e19646ac858b824235a229fc08f0012000c03c8de1046a016429f906b170e53042c587890d9a214c11d86611d51162e0048005008a009c044808b02421b7c0da8d648a7f122c001408f88ea000a042c637267101f60ac815113fd018610680470049000e6ee807d00fe37840018443010a009c017802d00563a042368060810b000c03e8de10a7e183c042877b0c1e378425c844308be01e474087f9009201140238d611c8636246ff80550242162c04481b50f164e1c8d7808f1d21021603e80030a7e183c22180790d8e3a040248045008e390c042811b024245dc6b046c780fa000c29f860f00f211b470f853d00b2390c6b081210112390ca6086c68c1f378425c80790012014c03d80752452046c23680891c3e4e446b0453f800601f403c8de107aa0f2c0f084490a7e183c004805300ea0bb425c8cd112a203a408d82ab058602247358df919ce1b1a307c53f000601f46f0860f0ef70f541e58cd10a7a0bb2307c53f0c521124001844300fa01e43078e1900b21dec0228d81272e11cc725477b9bc212e403c81df03c2254401280e9023608341558e6b1bf1183e29e94c10c1e015436386c982420222363c789070a1b34438930b0fb1183e6ac86c700b2224a29fc003088601f403d8e81008a14fc08d8dc90242183c8bb8d508c1f1dec08d84431d02011c03d862900f2048436386c90ca221bc4389261235e0e14280860f011645dc717477b88863a04023804500f61fe436f811b00f2378425c847301ce0aac3bd805502424e5c725477b9aae4c7c6b246df9b0204846a8453f80fa000c2218e81008e011433a862900f2378429f86df2572468c6cd46df80f2000c2218e8100fa011402386290a7e378436f878b231246bc25c929725be1dec03c8de108e63814761808f90a21904155808e8ef711242398e368dbf110c7408045008e18a429f807b0112023402a81b51c5e1fe4364d2b90d8f169c2ce85950b4614f46b6453f801221bc4389189235e0e142298089011a015c0d3860f1ae60dbc29f87a68c1f183c3ee40859bfe36243158e8d0ca219e44378871235e0e148f080851cc20dbc6d8460f82a6086a189c6570cf101866ff8d890c8a1b44161823306960a52001c07d1bc2000c343831300c2009c017802d0056183a337c4bd1ba1183e6f081e1097203a41618dff1af6190c22e847f0a3233dc70240619bc21b1c030811b12a1018636380791bc20784364805b01121e2c8d784b901d2) (ReplayFast.packedGroup 6 0x16541a687509e4f3c9c84a825720f54c861fc86f90d4a1d2a98fc5df08160c6c1bf92ff24b31c2c0bb9258a627032c0f2530b860230fa935c3f10a893b5e76b926b192d4c0e07b8c82a6031c4469652d787e244ca935c40d1dae4b5c64b52578816177c92b911e90f70fe4964887a9e57102c9354f1f9e3e3c9c12f8f2a90f721ec05752ff86360df2769c3f11da54be644f8742a5e307f4038911aa5db3fec7bd82dd20314b5e1fc92cd8ebe10c2964c03d015d4b1e6768cf104ea3402676cced1c8209e472852c18dfe0d6295ed1df24720b3295bc30117694ac61fc842b192d4abe8848754849f19cc039824ea55301a495480aea5570fc489987bf28694aa6005810e89e313c42d4529f8a061e9a781cf0304da09847f24f039e0a095478152978812507a948c75f085d4a3e3608cb8a51301a496652858eae22644524ec387e23b0a93ec07123bd49ae14e82ed22de03b435b926b1c2d49de208842aa4e701b498152718026038a935d10b223d49961cd900c9daf106476b513d8ab644f2931d0c1197549760bb83869daf3ae47188d731af6333c14e91430d260f9476b52479b2a2ea2914cdb716dd38060a48e00a43f0f8c210521787ca1cfa909d2371be5483658d8db717850a661f082988dbb1b746c8920096c32c6c4358b608dbb480436e8e311ae635ec14e86930d520f8c8a18cab018215142dd87bb106648262578cb8a4031d9c80f51ff8b6e079a8f5c5db0ead464e4358cc49d23087c16546dd9d220f8c20286dd18160c242108809101644243d0941f232621ac6658cc523d315c4771c3a317051b763b18e911be21b747718c408dbb0f8c20283030842202488791091b6e507c5b78ccb031e47a4385831b07461b728f4c7570bb632ea14cc35707b6085414c82b8a3cb393c43551e187f6505a8dcce4f0a8946d69408544a363032479f51a7a50236528d1c767205546761128356a32b08941ae51938292059c0f381e30b6e03245fe513b981221ac66151358df63622893ccbb1012443c6ca511582c60d5a877c3e3083543a61f185449d231cf474883af0ec635cc80f50c38b1e152a860c5db27e13b7615183da9d7f35a44564e919dba3afc1f284050636104c7488421061237fc120887d06fe19bc0bb870b1636177c92c4e9188262024405910f22121e847488ea10bbe3b9e45093b903e53a4640587a110124424209818d1dce3a4283fc58f0b3e12fa835c7a106123aa2833c21506b93d961098e089dbb3afc14e83e51dba1cf475c4ef3a23e469c70b4ed38b7a3b4a767cdcb1d9d3b9e1c085db27993b8e6f992d89dbb35cc6bd91430d263b5e2de80c11da71d048b385a29d9f372496c4ec3a22e1e841fc85bd1132168c3a083cf27e53afe39e8e311d731d9480f4eb18e760a841ed4db78bbe36da756c783025537761f28ddd08413aa640584209d4b176488a4ea19ab22c6a74ecd5917853a466ac8bf49d1b04547bd4e89862a2002742c40703e93a060ef831d226939f62de83f11ce6079a73cc57703b138ae0868e2a9ce7459c8964e6f8fce1eea735d11b016e36b2732c8990f85398637f835a9caf1bfc1ae4e4f8f6e1082725d1110841391e1cc839b1521390e00f81109c7f067c0fe4e3787362ac2718c303187d38be1e783c106b138ae08580249c4f40ac82a872520c9388e1cb900c9c3f0d641ad804b045d38664ae895f0c411ece3d988109c1f27a44f686209c1b17744e64e09863a0092702c80b0f423562700c6e106bd37fe185830916f91e0e3c188109bf70a8c17b4df9a2a64bfc1ed4df586060c245e14de1808e48fa6eec80b222e169a6e2c3091ab236f63db84229b770c7c1ed4db781e607d2651c5451945354e6a9835e9b6b0f6c8a982a10c4135f61fc8d7c9b5f36bc61680f5165136c62a28ba49b5f03cc07b8b5a9b5b07f488d807102251176024845c9b530c2c1818b8a9b37449c10d46db8db61882154c0b90551365607a85dd03e936461848c089b1b089c1654d8988ae15f42904d819be24b626bec2c9067f0cfc1ed4d7b87f20c0c6b98c3f043e352a6b9c30b176935c618191b89adb0e6c8154d6b85424d326b4c813083d359e89681490dc214826b2c5d903e9358e4058d618f4215126afc41507b5194e1fc821f0ca60d7a6aec2a30d8d35662de947a9aaf0c6c68e4d53879e0b3a6a8c31b0db9352e14e82c89a8f09a49d144b18b9212c26a1c6571bf534ee2e794808fef01643fb42058066081269bc26b273d34d601d932097cf195433c48a380b2228a047c635011d11961818be6848b016c2324097812e0912698c5db291d07c62ec81f08c7b047c31e4d2d8bbe4fda695c3e927d9349e014939a9a3b0fe4a094d1980724c9a02fc05f20fd0c661058318893310f424c4b7787da2dda450c5df1141168e1f885a29a2f00ec9a84d1380ce4e92685c649295d341e01c929699ff01ac7b2485784be4972032c06510ad33ee208907299ef430c38e87250e464302119c64504651216323848499e7013c9894ce787ee514266dc04f248d12c639b84b5096248348c54b878816443c8848b8699ab1044a484b878bbe22840f9870b02ee15325bbc5bb295928ae2dd92c7295927fe2f1857b0bfd27e62dd841f0f6e52b24b8c5b112a30fa42b485ed230e5292450c40b0ead22661f885bd0f42445c0f3940b2259))))) (q (q (q (ReplayFast.packedGroup 6 0x35643da9109053235b464185db1342268c750831b082e0a7c8d8824110fa0dfc0cb870b0ea61adca3c82ef264e38aa4aecea1053e2a942de82991ada0a7c5fa85db26f22f8420283e512ba257c18d84171bfe090443e837f032e1c2ca1b9285114a0f043d091170d8e079c8968e2b02921b848ca4dff97c237fc7118b7c9d430c6c9bc82991ada0a7c0c6887d1d4135b66b693bd19321b745798b6f053e302c18483e108060e6c893841aa7034d0c0208356a3632b248d88b9e9adb0a7c9de8d6d26ff0e84750cdff1d7135b69de829f1ada3a8458d8b45263f0c2475c4ea18532104c98f4d6da77a0a64209831b053e37fc9bf8b1b168a3a841f78d6ca6ff4e04773937ea363020c6ff91b0a7032f841f2840308423b9c404531f84824c7a91fce05185946c6783811b247e46c29bfc7b51ab14de614c937787e648829a8c699195536466c88c969bff37fc9a88be0a6df1adc07682f0a6db151c3e253678ade13949aec45723314d4e32086aca6a30c1c5cf53498422083c177510da23e102c2ef910ca68f0444a53534386ae3a7411753418c8a1ab2903c73b240d4cee272856f0b8a115c28d419d833a065c0125327844a38ba6ddc7391b7546761e782a301c201148ce53039ce62eda914cbb5060e302214cc299073e48a28d9c5c523654be60048112a4531d9c14f82992452407a91fd2c9007a004c07052298ca60eac3f1520d87c210820f7d10f0fd207bc16f817723cb08d41be51318f8a43be2a381ba9beb37d460549bd8dc20524a2449bb937626f401250679d3a4e341ab4ee78bbe102c7734f7d98160bf46204ee7a21e44247734e9d86ae19241ad4e91882a0dfa6facd311975357e18d8d5e8fc737d43f18c1c9c3f0d643228e1e8eb722ac3ad4e6f881636523e3c7c702491f9e01f816c8fc70c0c17e8be085331f8c1fd8299053e30fc6d787e69b9b22ac3e4878e90f7442445047ef83424bfa3f1c299053e21ec71b87ef1bea373414f8c0b05361f8c3f49271197521ee2de87ef1b9a43e43f78dcd053e37d420083e3185a21ec4044dcd853e37d41f18c411d3a35b63d0880b185b10142104b619b2a30b23f7c29f064a1fbc64c8c1d17c20fc406491311ab11fbe14f8c3f1b5e0fcc14c87e7a41a032414d831b0fdd1f8e1f687b50fc6078c3f382b88fdf0fb41ac835b042a05243f74add873a020c0e047ef9cde078a3f3c14920cd0b8603480ae85770a6c1f688010eea1ed43e18d5924510a6617086fb07f61cdc3f7829f064a046c6b68e9101920bf48f28add16c2100418d82bb21de37347a08f7d0fce202c91f84150fca011414c42bb96c203241f692f9057621aa97cc39b15c92d8606483ed1592322c15d8ca295bb35b417e80f301ee320c5b0949915ba21dc6594b6195122d843db87d8a3cb03241f686fb064a1b74645886b22634c0c15d4e91853e35b45f08bfd0dba0f8c6fa8401154a10843db8ca29adb30745e18c3307c637d420291e495a744c421047e79e823df491c8009247d0b863f792f90dc20a7c9938e9115a603241f68325057635645798c990ec635b215dc40905360bf43da87bb0fd21e7c3f382e105be049415d82b90d7e016412b8631005a086c96587cc95a70a7c37087ef1d224c9c07b8ad2a32735648c9532797c2302c5e183e31bea10042109323a26244b297cc29f0dba32645f08d590f6a1fa45f08c1d05fa0a6c93bcc8324e3102407b9466a277054495541bf873a06fa569ce73197521ee88490c117e91fbe1f992770fde21ec37d829f08122db456987b5227521ee90686fb186621ac3da910f1652102c43d520d853e30223f7c3f324ee1fba732d0f5115536be17e8c088fdf0fcc3709271081236bc18d840d1cca0bf414d8e7316de4c7c6db82350fdd39ce7398d589ccb0a7c6058e65241939be73782b8a4e31b8414f8e90a41310448ab508f84de423a76bc7bf25f13a466208e731d39093e12783808fdf1fbc16f4e378192302a718c5a10b2614726bec7b51af71024569d10f1b6d21ee6d78e168ca7194c17e830116f9194e5c5830717850a7e76b93bd1aae3b5c329829f0d2621ec1fc829d043e0b1c06093231af6452c9938ad30f7620cc65585bb2411194e76b93bd1aae4c8c76b8e311af6452c993865310f5355e3b3884e8ca72b4c3d0880b08460e246ab429f823621ec6bd8ed72296087c1fc8653053e3a426bdced70e6e38dc6be8d7a9c6f3b5c6bd86a9277a325c7188e369af73b5c1fc887b043e352c9388d7aa6731edc20f4d7ba64635ec71bced70df64c9c1f18ad30f42202c2118421080238da991d3bd192d0a7e022829ea4e316749de87669c8f1d9c8c54da9a7860702651c5b71c8d2b4e1f18ad30b6e328a43dcda91dae1cdc43d8d7d8d26000c96c4d739ae6325a43dcda9053a21ec76b84131af936a69de8767277a36a480f4ecfa59200f4938483b8bb620ea569c3e31946079c2a2815115a53a362db83e31c8f05440f3487ba77a3b5c39b811b1d1a4c8c993887b25b23b3c6e68cdf04e6391c5cf487b853a21ec034806d05d94c9e9de86dd192d4c8e2098e8ca5630644a1f4e8da77a36a474692b1201a1b747234341879e0d041644e8da77a36a48068e8d20f7391c5cf839d15913a369de8da9082a046c36e8c1d168a03cc7464da99b522e7c1808c1c9afb1cdc1fc8d7d0592) (ReplayFast.packedGroup 6 0x1fae1ef8d30822f30fc3f582b90532102460e8db7221e20246128117189a0c0c90f411787d236dc3e488ab221e20248608117190530961fe8c12983b30745b64c13881a50ca3f5cc1d053230946098c411652452420587ea984b30942048299166e36dc3e488ab18b930962048c2516de36dc3e488ab24c530962048c2526f236da612c40905324e7c44a910918491fae3f58894984b43045ad4c1d9efa1d9c7be82b90532322c1fe859d18f2304c60e8c2507d2358c6984c799efa0ae463c8c8aa3730c0c80f4c7988120ff42ce829918f2313462b91338606329e1f191b898f310241fe859d07d231e418184211012202c88487a10a8a4a5ca4c8ca698f30fa41fe859d18f215143da9109252e52646484c8b9efa0a646458c13183a310464cc3e3275d322e645830308120a641f184211012442464c9297293231a264ccc8b08120c0c1f184211016202488490c1222e452465d4c8b8532313464c83e9229216f49c78895113a322c88490f5252e15148998d2b192231e40a48ac909ca15c42e2851f0a3a48ec92a539d8f424c5a9c7d31722ce4ff2981c3f126054dfe1c693391a5531768608c5ca60722944568d69866635a2947c20d041e0a427becf7d17693b760ac8edca4ef4a3c61f527182de05447d1523f807a038a7bec2b9082238de1fa94329b5f0c841c0432d912a1ed41f49133065a44b26c8c41107ea10c26b6c5bd278d34c620292dc986720245fad109283d0ae615c87670572364480f41f181ea07c25e1c38f16890aee0a781e285732ed415d8bc305712f861fb842a97870fdc5d4c40f28652d862dd84ae90eb12bc5d442b9857230223f5d10f16c11f8e20683a508590ae615c8daf187d0ae614c8c6f057230fa329c6670c410ae614d865308120ae43e18db716d9194e14c86530fc61fac5e98bc317c20fa42008bf510ea4edc20d48759012442420090c08fd7194c3f58b8b183a0a64609838f10e92ac61df838090eb101414c8c1301920fb443a8809101644243d0886b03c630cc0a4814f156234c41d4818d015a075a698c4050ae2507c61c47eb8fd60a6469847eb8ca61f8c20487eb05360ae440583ed1ad91fae32987e30536102415c87eb24ed35b61c7841a8573032415c4aa5882a4e0a329c65318111f962e387048ca70a6406487e517262e2c329829b08120ae43f592708fcb0aec1fb841128650ae61f687a10fca0ae43ba42bba6062a9491f82bb1ada302a15dce3705764c2c5b742bb98160a646388b6f18823df4203829b07da36dc15d87c30f421f9415cc1e306560ae298fc24122a94c2e2098241074a4c2c3e488ab1142447c38586b728d94c2e1d2840b0bbe37fc0f980ed02ee464e8c986c6a47f2a9491f8b1b05322f4c1f8930b08064eaa985caa5247e2c6c14c8bd326062f8420683a526164e6c9ce530ba47e2f0c5528b1b05322f4c8ae87c323aa2fd291fcaa51ab24dfc9c75193879e21f2552caa5247e38dc8c98c0aa1df43bc3dc51939932101418483ed053231c49068809101644243d0941f232651ec0f18ccb0b06053c2f281a1286e4c7c579523f954a0a641f8930b189a2f4c184923ea76f0e3c5f0530b87e24c2c9d7c4052757457440592dd871e107a883c04525b90cce1f883329beb0c8443e4aa5a6062a9414c8c7107d238dc20883a51bea3104120910727561c2c5798cbb029e176c0f187b522124eba552d303154a0e9420882991ab21ed488492851a62304c12091070e164edc62e4d319a6231729dbc5db275f1d4c35b82ef078210aa883c2410822441a552c3a505322f4c2de83e922ea227487a9133154a05240c680ad03a14eae0c69298920f19044835303a6062df2127d493031a093c3375271a4e22ea2923c40b248d4e8e32293a2a74f0c841ed53a5853a454416480470c7e08c29d1c04104614e7e8a48b36a73b22548a4539ba21e442477383cf1de54e4614e9165114a1f0c779538f85322f4c59b8d5908161ed48878d9518b94e363df889f22e94e268a49387a2c2507a9bfc7bf113e45229bcd15d0f850cce3d0911722660ccc896532782b2518a98fc70b24d12a962de8aa4a6072edc14c8b930dd64c0a98bc3e90b6e05640f3530ba50a2f828b2c3f10b7a1e8488b91649de7102c7794aa59a56356455252b7807e05aa942c6eb1ce549963748e72a42b181438051b18f42079a8d1c04f262d44563dc87ff066d419e31d87009dbb45ec19d4ed7801a00540574ea18b7a0fc476b85a29d2b0b34164895d808e4cd236ec4770a950a7e95b930b17150a6614f8299073e46c214cd3bd0ece25741fd82990636046c14f873708263a547a9829f277a419c36e91a307362bc236ec11b053e0a644ae873707f60c6c2098e95222a456443e8ea10dba06440c389a31342419c0128d211db9445608d829f0532257439b83fb0636104c74a93bd053e48a436e90671e7d3a5690080e1222a078474a5201808e01141ab51b19b2248028cec4170855419e0648be090f721ec4044e959dba3a548335195a97a4852893c2f305de01cc9135115a33a03840f083da9d43089488a4e238bbe102c0f94e1787f61bec2e387509bff102c70b4d6da63e32624aecd6d12ba0a7c9bf4d6d873e25724afc5c5097e167c291495d92ba4de464c86dd15e60a7c605830924c925769bc895d263e4de44ae8e730dc2)) (q (ReplayFast.packedGroup 6 0xf8ca7551c58ba247142f654358ad250d2a79c01b02d953c61f681e8a9df399487954d787da535aa76c187028d4b8e10792e2a9d74ce40f4418982ba0622a24c0f32891459e8b391ce8f1f100c3c74e8581e63a12a74c6750c41539e2e99482a96721742f753eda7da52cc77c81231e5d117625e845ca9cb0f8c8e654e3a90222aa36fc6df0bdd53862e89436a9bf2e041848a2ea9bb0f1c1de8358a9b7174420291cca89f0834a2754d985fe4492963c405238d33b69638ceca9af0fc45f242a98552357a953c4e9254d4056783901504ca3fea6afc1dd1abd27e61f689f8a58f4b1c13982771cd9530e1f181e8a89f08441644c238b5a16ac6114af7a89e2bdc18594c2a9ab0f946164af795ee2832a69c693000506262768188a9a3065497f54cf8c7618fc1ac54cba2224832a64d0fb286d201e403881086830fe41a04a2b87da0c1451554c792460c24496478d8ba21e32278c31d07a60c7c27854b787c6255a923c17728f925061d78167248d22f610694b69173250445e82fb117125061848303128153165bb8b1081b7036c01252a7863a4a9a0c4c31d0311305e60b85451485530e5078305289d53060b38169015d52ee40c87f69b6b0fe46da54b98f4207a2a5bc20f051d52d63d08b7688bb190c22e54b38242047c77b4ae38ad22b8aa3ec5d328fa07ca889c40322252b8e2ae856315c50cfe1a2833ea9630ebc68e54af831e15dc2a554ad80e201cc97f4af786122bdaa53c2551fcd523e17e8c1a9c13454c70483daa00f0b6c16b9006a90321142f7547f8c22181437f52c1841a084c96054678ac62d92569c3e515a6485a508ca1128ce0c0c1858af89423284450a82ff1419519e590830115f94b0630f860d258151962d383e5228d518e2e9840328a317bc3e081f4a89f2bf458883071429344e12f8d12a87f15a4a1f5449880e2522a1fc563158950d62ae8aa29fbb174c201947e9cc33a747304fb19fba3c840d48fb0a82f21142f84b7386120c0c1858b72a8270f841f28a3e9d5b3ab42114ef3a212443c14e84131de51ede5bb87b7241944962029125283d349630e860b0e091d2e1f887a1222e168c69280c10e9536c63768db0a81715840be91310f1d50162728b86a80345843a053f78d6a1f94859436387b60d8c176517fa2fe02129f9c525241e4c229dcc6490e011f969dc87e518e14ee637593b88ef700bc3bd47cf81161f3c8f6410f9786043c31053f180e206927c9c52b1f254fb679f8f07023a3dea97cc00b25f14f7e36c8704a79f010405746dba2821b6c2d4410f8a7e007c08753cd815a0a3a9c8c3af044a028414753798bb603dc9bc41eb87d216dc0f552298b8e146a6fac1871be945769ef87329c7f0e9c2194d738bca38fa08bc299022e31ba14fc3f5081e4e4208bd229022e167408d84dc822f045c14f8d73192e4574667509584ca425214fd229022e407ca08829e9b6f10246db539b88264e6a9e3cbb5042e30229e1d3cb288e493c66d93bb12bd4ee63748c62a453045c914901ea76f0b7484a411784a2045a19dc3df06754ebe1f28740a3f319c48fc53ab8d6a418a9cfc29b07ce1dd29bcc6c1280d1d0e1f587429b9b102c6e6941ea4b3104c120840b0bbe21f492c837ea6a345a496d5347999e4d44604459d87fa1672981c38d1b7a34aa8dad1b51b29498e00e8017268d491e2be85f2a43f0ff41ed466f84820ea433751e587d24eaa8aed15d10160e3c211514f82b23eaa88ac5c508ae12fa7bec2c70d0e3b7632286aa9b630fa476e93169787007400b810e85bf0ee418a91e505bd2d6e22d80508c0f181c38047e58dda33123a5c69305950cde1f4814f222a34aa15cc04502d5045e15c8117053a0a643a58b9307d21f9419b8b0710ea36c43da910f248d0cde14c8b9307d20ae414e8337173e21d46d88b458f6e34c219bc29917260fa415c829d10ea36c41fe930715220e540a7833690eb0ff43548e9522950cde39b841707fa0a740ee83db062a0fa43dd87b910661ffc19d83370dc208548a582c9058e2e9434980c10b7621d23f2c74b176e0a645c983e90fca4ebc5cf47e58572307408b474b822e0ae43f2874b053231e46b186b7166e2d141f484051786107c40491090eb2176c5ad432386460dfa6b1c24108263caa63cc241082645ba4f8c405229d1d2e15c874b07fa0efc08b84170fca0a7414c89e918f208846b1827b22de0bb435b810b13e206741c3949923a131e608b82b913d21d2c1df84171916042c63c82cb1efa45bc34394bd0d8a198c3358293070e02940ce4f7d8482045a6b1c417048221f41bf916f03424742645c29d0d8d31e608b82b90e960efc08589e9082e046c120916f297a52648e88387033a037c26e49e9882e185430d86c526911d2e15c8117053a1d2c1638221041a1f943b38c788e97077408b841705720a744f4873707b6454c3f282990ece1d2c34f8233082e090463c916f007a1b14331829293d31f943b18117057227a420b824122de45a463c822101be4b6c6a54c79853a31e420b829d04821b1c190916f297a38aa641d01f1f1e048478a4c79882e07746f983da93e327344c789a313e2176c20293030eb1317600d800d01c51f9608b87e505712ea688791091de51f961fa8ba88e97352c3a5918b04461b643f24c258bae176c6594c1d8ebe504208bc1171769) (q (ReplayFast.packedGroup 6 0x1b3412d84bb01d2228c1288e4d1a1a1c7468883730fbe3372189c25b097603a4451865704a2393468686270cf103a625d8e4d114648c4366886d097623740748d430fc20e1402c80290e761cdca9883130e3a35246818ee08627228c91886cd10da094418980590976237407488931a861f841c2802917ce551433583a11c6a08cc6a255458e761cdc82c8d4d1a070b0c9a04be78e761b1432f8ee881d3393407448dd914612ec72688dd01d303a472d48dd8976228c91887e1070a1b3443683131c9a01640148d431146094446e88a309760944681862717cd23765f386271a9208cc7704313a4621b3443687e1070a1f6c8c488a30cae12ec12887390e6e0c4caa288dd0c96110439d85a507b2166c2c9820d0cf2189c7578ec523f21c8c77755459c9a54c402c953b005e114c9b592b91a86159c7608e9f1c163af2a9dce930e523a0a962c629250d0c4e91886cd10da228c32b84bb04a2393418986790c4e11bc75743138976393491886cd10da228ca9882510625393639c873711b903a639b87291c9a03a472f52319146094402c92c49a07192c39d8737069a087c7708d49097a1aca46ec34d2771228e25d82891bbd197e39c871b0a4e484225dc4bb04b60a5225dc67b041a18fc32984bb2a7e48c439d87391ce218846818e7f005e3894724817704a21ce432f870b0e3615040d081951d3e06e445188dd22e722842ef91728cbf3894759865f0fc20e143fb848b1d3d340ea9d8d0304a2551477a8e3caa8b1c449084d0387ae0f3472e8e39297a0bbc6818ee8aa77094439c83c5079a1cdc38d85272422360c71e5211a422486a25dd53b04b60834680863f09760f341e9866506fd12ee3298cf919d25514688866100ce094439c84bb0e3555161e683d30e160dfa329c73b0e72110c32955438e7616941ec859b0b263a5c73f844323f15506397872b1d8954d60dc81b31b2551fe32587390e6e54d270dc7370e3a386c73a851128fd54fe77a8e7aaa7b1cdc0748e1aaa77096c33b8294aa6f1c843938ed51d7654d628886feaa673aec8c4927ea4630f4c1e6837c9deb0f14720c3cd0e6e360e215876090c339ec3928ef4851754e4a9a8e6884b70a2c12d88611b063a8a430c25b0516094443086cd04fa49e47164d83851609f412d8e5104a221843668e2d08f63b4432d82d90471096e143827d079a0f4c1be827d04b611dca9f425b84a22184366825b047a09f46e3425b84b611ac13e8e4084b709f4143825b1b0654ec03387251d6539066eb80671b8d360e73380671c3911ee39d921c84b709f412888610d9a096c11c8dc684b7094413e828710c2360c39d82d308f638e416c825b1dd111ee143847b1c371c943918e689b071b3470d8e410e5e393423d92791c912186143828b0e6e205c4308e511c821cac72d86490e4a39743978e4d090e39148c6862909e6114c28a80391b052186145827d04a20a1c43688611bbd3b7e302871a9ce31cec39c820d0882192c31048618e7616941ec859b0b26083443084431a26192c8fc95369a271cec6898e63257248747384d1388861cec2d2873907b2166c2c9820d1a2647e4310866d1dbe45c63928e969dbf4ae43928ee89c6b3b7c95c8e8a9a2719143248d130cae1cac71a4d1391221cac77048618e7654cca9e953f0d960b4caa0886122e254ea430c861246239fa430c7391a261f84414921b0a4e218439292cf1d2d5506a9f92311cc554fe32a86571c4954f639d8739041a110432586210cd654daa9dc7251c7154dea9b95398e5e1c8c73b5537aa6e121c7345537890e54d63928ec6aa6754cc7338eab25721cbc73f84871d3d54cea998e7110c23a3c243872f1d8154ce32a92b90cf2189424195311cc63a2c3978e83061a3a6aa98c6290c4e3a4aa97c4d526e9541e1fb9506aa5b0acc8f6552b94fa1a6453540538cae014aa94c5df08124754360875b8f921d6aa93c15121de328aa81c4050b5e540aa92c5630b56218aa91c4030ba64732a90c3f522c9547e07a9462aa3b202c40887a1222e21143b8c77122594ad62f1841103f947de017862f08a547ce31b91f28f9f0acc13487ce92bb0d344ae430fa3ee0c3a014c02904ba4ad2729c02d1ca5546e02c825d0111486e330921a924b12a401a8924aa333fa47fe82571e11087601d821c9c9f393c87955178b8a12faa71d4e3286d4f1e9e38c6eaa2b16fc28d45918b3e164428d55138bc2503aa88c27304da41d236fc5d10dbd543e2e2851aa3e747cc22a550d81ba0b2aa44d48903c9542e2b485f09ae710446b955099fce3fbc12e863912523f92a83c75d0e9944662df856d2231354e1fc821f1aa552a62de85e9230a44b2344d4a90d561cec3445505a5ae4a0694081f2a8af0eb4a2b550387ca218c3c6885d10ca445c40992170e42107aa01c31b0746500aa80c3f5260d53fe2f38766a69b0e3c89246f78d3a4d32351c6a30dee1d4296ec3df25b953f62f394fb8ece1672a7cc5cd0aba17b2a7bc3e903cd07de20581f6a9af10243c653138b764c4a89ac16722691e5e0168796a94b0f8ca6b4df5875237d2612c5d11849430620490c093ff16fc4ff408f806e023a4a9c63b12a54e4e1f494a487ab0f54001869307860b329afc5c327254d2601d935e8c1f4d24307483f8bae20fa85ec43921795036202940ca9eb11649538024a9d7) (ReplayFast.packedGroup 6 0x12ec71086270c9211cca9d44bb85b214921a5c59b0b4219d403d836f06e2465c239854c800319b401a862500ca2494368834b19a625746868001231221bc95c84bb0e3a0dc468840019032154438e80011a22224c1b88ce8903311cc67e434b8c4a2494349806504ee4ae44379189069625746f5872908e6376a1a5c06507ae0f141668d0b1a92341c68d834b27751b4601a8625124a19b433b806519da4ae4437886d10e24624366838510321b446698d2f005e22448f38d1f17ce0b4c16c8d4f1a512f9e01a8693041a1494694862706f611cc3248d331a721c7c6a448198cee33b495c886f231219b4328803500ca164c2d091f724c233649bd8bad08e6146a368c67719da4ae443791890cda0194368847319fa4b7c27f8cd926f63432368c065257200bc35b866d10e20e1436883d7079a20646a7867500f6449ca4c919690331adc1eb83cd05de4fa23c9c6271afd1b461eb83cd023604c4a8d808905e601546a78d5a8cdb05c46eb403582e200d475387370cbe13543af8eb684b72064a8d403580ca1cec39c820d088603a412d8e871d9a1b443228d3d0c4e188472880351c5a193c3368ed105b21694329c4771a01169612e812300b24d14a8d425b8e764874106825b0b4a189c32284771a0916966e584bb84be371a12dc25b02e2083474586450ca6550a12dc4430e7616941ec859b0b26083412d87931c6a4ae4322862723f2344c7748e4d09751e4e221873b0b4a0f642cd8593041a395432291f91cba353472f87231b15096e43791890c5211cc23b87930c8a197c12d84a3005e11423c9c0651d7a4b7c3948d448cbf1cec39b8edc846700d43c941718466155466e8d9704661554a9d82330aaa16842c9851b1b2e2f9c22f80650cbe124c02081710e52195439b8d9f25be205c8f88ef10ebe49b426d93111b7d197e32f8d969a071ca46814d059a0a09dc72a465f8cbe08cc681c72f1ce905c60328d99069605c43228d272775197e39482338cbe340c6cb82330e5639a2119cd971a06197c1198da09b47130440242338cbe08ca6d0c72b1cf5365e5f38dde9a2b016c01581b30115340e6ba8861914637ca32fcdb31c9a197c4518ef08cbf21846f78db317ce228c32f8d1506e236cc72695310caa228c681886f23123682681c48d1a0534567438d971a0e205c36691f11a2a193c339866b1c5a3b440338da3219d345639c871b0a4e0dc490d8e2c8cbf2f9c0328d990c0a0dc42468d151a0238b432f825d1ca1345668a8e3d04ca197a681cd030cf136ce4308be708be019439c859b0b423aec7418ec70caa39347628db31b263664302922f0e3536ce22f87390b42166c8138e2900ce341c40b86cd23e2433c90d852723a23b046d1c6c1047d05c6020834b03963b5c0b84d759d8a33763248cdc90c335d44308da31b171c744518d8a9b4735346ba486197ce218476d4d039a2a099471e48618e16340c72688609b433bc474d8d071b45366602593549b1739347624d7597ce3aec4518eda9a9b1c2ca9e88609a073b6c38e8ef097cf122c681863f1aea33745f38e831d8a35346c993570e4239a26a6c65d00b6341c40b91f10e22119a5f3cd750e3e340c6ba848b0e1618fc66e8727251620948c48e931cea2f9c9ab85011b3d2f9e01791f7089e35342518be69aeb122c6818d7508be1ce42cd85a11c8a3a5c33290271b1638826bac63f00ca4a6c6ba4d8b84ba197a6bac48b0b42164c31f8cdd0a36340c0328e5d1d8e3bbc27f867f0cd22eb412e8e389a9b3b8475e871f20b1337603287390e6e4dec66e4d459b324dec7704d339d2e41642548d4c9a07123c6814d2787ae0f14a104d038c7e01946818d0d0cfe122c3328cfd0e3e3442681c63f00ca1ce439b937b0916337671886fe97cf1cec39b86aa91bb3adc451c5fd0e6e1d7a329c7250e3a398c7268e9289771c7477240e9841a18fc329406580ca03a413d827f041a189c32484ba9123015c0d7936a8977377c25d8dea90475504367ce750e5239a2032c0651bad189e39d8739088653a212dc73b0e6e4d0435582c30946334c01a91e680cb019412d80e904f63bd468a4233878a0f342fe842b246d0196074827f00ca1cec119864f0cb23b4412086ce846703a413f827b00ca39b402d8251046619243258ed51d0e1c84396802f1db23aec31385270a8238ec4118db8846703a413f827b00ca39b402d845f04a21ce42cd85a104663a1c01788911daa1c8476c86270a4e38ec41587910116409c2a081af1b71224601780e904fe09ec73682510e761ce439b93b90dfe087c1aa84f31b2e06cc045878b231247dc2278ecd09461aca119c0e904fe09ec73687390e6e39c433995371db1019607480651ce219cc119872b0e5e1c94763947f1ddd08ce07480651ce219cc13d8e1b1ced0196074827b2a7e228c074827b00ca08cc77a8ef08467016c07482510e721cdc324823306aa22449b5878b23121bfc27992c4912306cc0d78d7506f61c946d042338e721cdc9dc406591463a4c03281a7037206cc0d78e831b1636cc28a91ac80cb228c7498e450caa016c128823300ca38ea119c82b10521e44438808b1a4e22440158d331d16362c1aa823280cb03a40328db306f645c2032c5270e7201949598e96914703a413d84ba8c4f1ce495944bb8e5654fa189c04b26c903a66e3831310da)))) (q (q (ReplayFast.packedGroup 6 0x22824e6d07920da097478c49cb8bca52ba4dcc0a903b526d622084471367171c28e49a386360e7c1ad498f86360e7c206837c92ef461c2f84955936a0544478493d88124712499d407231e1ed245fcf032a3122d645a88cb23aa22fa48dc15129111ec63d885e891f70e64a6c4095a2ee025466f48d58bc215222fcc5f90f9f02cc4fa45f989b6111422387370b8623544e985f9123e07743e745f98032007c0f680f5022235542fc48c98a063f3a458c5e10a95228e208938291230064721485f8c6254b240dc2b11d41206615980768f9f178c2d44795882e52423bac03b23e51db6220844724511c4e84291e68da3105c88d45f98c32184c36284db088600642228447003e17e42d4904320be178c26581111f1d17e622284470bee17ec2d44595871e255a27fc31b07f250b227dd16716ed133e1d194d088c3082410587748297442486040b38166052c30c86130c161874707443789f620120a5c5f9086e052c4ec44378c3a1cf40a5860b0dfe1b4427f86e92091052e0a58579103105fe20b81fc829702cc01180190022007c0a5858d0b2616542e289bb0da205fc45280b30b7a1864309860b0c3a10dc4bb8461099e23ec44a889d225243d448d8b771de6386221bd0c11399052e059814b0f9e10dc452857d0ade23ec4ee8d6d0e22263ca1b93bd13451a5618d839f113111862de86190c26182c30e84cf113a43d45bb8d2b08c1133e30c86130c1618748e7917508c3386496c898e886f110422388908297052c059856f0af210da0a5c0b31032052c21bc69513b9052e2e5814b1c1a246a0a5c1a1293902ce2de80d1029602cc368844110ba1e8488b88a325ae168c8968de902920304370869312be27620a5c6d1029621740bfc7a1222e168c2548de8829716f4068c5f10bde172c2e985cd0b9e110c2238917139615a43b640c38ad223fa059c5bd0e2622c436885bd086e110442d885d10be463c42487a1222e228c2a392d70b4644b46f489b5007208cc37086330d26232440b881b0aaa15f42b788790f2a45d437188f1137226140a585cd018626cc23080d1016202cc94984ce81874b5c0a585a30182052445884371ab2030c4aa876b1aa646dc0bf81bf1265244e06593d88edb52bc47947138bde172c3b646d18e261b4439e875e8edb110c22385f10bde4fe42b485d3137223c4a5789128e271b4422085f70bf6374c6e891408d2b17544e6453987e610c2230c0c50d2a1dac3b6817f08c21c4c29c4925880a107a46ec55d13a923263d091171ace4b5a448c8910a35228e3d0911725ae141489648198882111c2df881911231474439c6e1029239f240cc441088e54523e7c441088e1e8488b92d7225a052437085228bf317f46f885fd0bea17e46f991408f271a4c0608ed289ff13fc2808e7c8da3110481a425b8c52096c94346cf8c621f3a22ac0390c6e099c8bf845486d30da4969468b8d0e1a2c179468197220544546466380ae00b40d7826d0115197e8098f0b02423e0a329c6fb2805189e3208745247915460648a24846718bc11945038a063f3429690408a0714ac2948fd8897712ec7d284ff1f5512ee281850120610196318806482e310cc21583f70ebd04e62e1950680cb0acc13391ec8003019400091a302e24dec1a6813908da12042418e71078a0f3439b85511b0612ea2a8cd871cda33c473395390ce63874984826525a912ee3978eda827312ec26a806502e24dec09c8d930002468c1a68e691ce2193c241848108da33f475d8e9f0cbe54d4015827900b63af4045862510e512ee09c87370aa105c609c80650002192c2c987370b4205c46cc851f2a5e12ec2a8c75f1d9112ee0328001027205c43258d990b26168428f952f0902377c39b87290ebe3bc20b8c139000212040b886cf1cd905c60008481027212ec09c817089771cac6818ec488f7344467e852919f105c60b88ed4869706e46ed42079daa39b40b8c72d1d7504e623f800081d30fc48a38de880f71c9c76c40358ad2540a000c171000200d403d86531d4501ee074848f19f100d6000803502e2019403d8e7f1d4610e4317863f02724d5c7268d8f1d5e341c40b867f0c9e198c33286691d563acc71286810da6081c3b6413982e2399c46e8e9f027219943938eb2827305c4733863f00ca1cec39c820d0c4224f40b882731c9101ee074800108f63b44743802f006a18bc221806507ae0f341068e51124a34f4023834b0976353c33a807b0c4e0bcc30791970c9204c491381390a4e066c2398ed503da36e475d805703064a5493f44bb9cda39447688e2d0cb60b64440847303723aea1a5c001097603a4728847b1da23a1c726834b1daa38b402c88530fb611cca9944bb81d2394403f8ced04ba0d2c716400182e2000425d8e7f08f63a3a25dc00109761542336c06b1191154639d866d08ee487468444bb897605c403f867711ba124a25dc0010976393423d8ee51dda228c3948ec080a7099402c8052897711cc22180010e761ce410684bb0c9e18843248d031cd21cac6ba44bb8cee01fc67680350c4a4c9433b807f19da00d4312873b0cf221c41c284bb243a3b0225dc02f24fe4b7c25d87f70aa237aa000c0011b951546032820d0c924dec3c944bb80ca398c7348e7525be4dec6c340018cda11dc3368651006a1894106800119ea09dc33c886d0d9a) (q (ReplayFast.packedGroup 6 0x204c1f385948bf3430488591d48bd70e3c3e7453387464cca068c389273502ce1cc80198616108a008c5eb112217e44f680b31a1217bc42d910929c2219440980110e4e1102008c5f90022006406840118bf227b40598d090bde216c88480110aee17e44f6889101663424a1c89e0888714cc81b40c386124832059c0c3112202cc1f185b108860044431885b10ca4424409860b0f9e53846988415031a0e24385934b1331182e44884430b62182c431885d0f4243cc0a480110afa26d230ec5b1088f218c42d91092871110e2aa860b03ba22441f180b30aba110c39b85c70eda26d48a086fb029217944c58b4521e5110e0088443088e272c4f24613882a06341d1934a8c1717e400894990c161054894818d0b1a27b444888dd0c26187438d80190f9e0e241c0934b077e3494614460b8bf227b42d8949911220064305861d080a23743b186ff0f1a418c39087ce919b1c44a0648b38212524a41fc31b1dcd14d62eb84e10b5617a442d910910921d4c6d185348ef71ba42da883e80230044061c5f913d9008e40489568023006406180110be221743d08023116623b43e790f30ef6052451248b38bce00649c988b31aae260a011c019018600440598d27116626c2008c555002215a46934011804600444da876d0df605aa462c56911670e6c3e7c5b111bd030e2d880c311ee23141f185d1080a218c8e5885d10ca1e8440984410f9e22cc65188cc8f9f1dec1f181e706060c2c2a287cf12aa36848a2897c918b23dc2f38023002205b400c80c311da267446281511aee3e9c2c08019016626c439b85b10ba217b44b8948b10b6260c4a7949925b2443c4878db712d923fe1c4844091e7042420b919a91e30f7c1c6841e91d3105c9e848e39fba493416d91c491bf218c465c865102611061f18924818717e400c876713da1104061848d2099224600c89aa8f9f0064497839b11bd1dee3bd801907360e544c1477b803223b41c788e88d5f09b43bd44418d5e110c22086130c1619fc24984db0f9e232c78a905504ee407a357c6af04a22244465c11b297a110c220905f206a410c78a802f00b602241c2887109164ae482a48919122136c4f64891803253fa357c5f90d5e1f3e00c87668d5f17e44f680c3209903463b3904c803f03b435740198bd6006448f840b0bf227b42e980d1297a17bc42d910f221207d40769233003e25f200cc0190bf227b42e885b10bde216c884801f1c1a25f230cc75f1b210da61da81e8803f43044e9401981a252f42218019003e18640888369246635546ea88cb1bc918660ee83698bf227b41b487cf01a2186439b80c3112216c4a6b92d912f918662fc87cf0ebe209c448436986d217e44f687cf1a1216c447f85690c3217b2460c40d1c410da63e7836911821c2c208889111b30e7c8dd48c1882203441fa80230032004400f943325c522462fc89ed11fe360c4ca436981a20fd42fc94bd081e0a7445a889103ba10c4215875f0e6e0da2448d4bd01a2224491948bb9f2e4edc85848b5881e45ba357d00725d9186642d910f22120344a5e8019003e044491988b50c32245c6db89748c3339bc86089088bd717e42d889ec888b17442f740d18bf227b43e784450c3217ac2d880d110ba1e849c986af118222ec1f681e71946052451288cc8d5f17e44f685b101a221743d08da08c33238c459948711e517ae2fc89ed11b211164b185f913da16c42f587cf01a221743d084d7088a16c41f681e7029226d42aa8b770d5e25dc47840d18bf203444f644458b62186430586ad0166259c48184450f42270e42e950a888b2ddca7889c7018211122f5c4d70bd5246e1f68ca28bd71f3c2fc89ed11ee17e44f685d10b621f3c2f5885d0f42246c4718b7711e1246e2d8896313b2270c067891a9c430e7c9a54e1d9c3a41d484082731e2d387670e8f2904d2429a70ed51104ce3c8a6d0d47b12c5098e1318da104ce09ac12990989b43368412a908e91bb158c46e48d98ba216c4059948311b1386e5d491228f9f1f3c70cc3f7260d383620894bd02120bcc83482f107820dbc2154def90ba218a558cab1260d375e2b485ec9ba31744a45483b88121b0407b883a8efb1df43a0494b87ae252a6dfc40d086136e6206945a9b6703d498048cb8996245c4ba80f3119536a68b091ce9097212c89e4da1a11a09648524d978196364e2028d8f873653aa6c5c1091549361e1d3915a904f0fcc4134d838ba225c24bbc977272535fe2b2891a9aeb03b488646d182121b426b3d401223d356e1e0836f05d935363d094f0888b111422095169a9310042104d45a97221724a5c00105911abe30c860b0d5e385c4a54d3d82a24c4a69cd48316ed34ce1f682b503d134be00083d7078a0b22682c5b11a0934a63c7911112ad349e05989029a3f16c41f195229a370c6c9a14d13994605446d44d11860a4832686d1c9083d236646c949512cd2616a5a885c91ef15a42b188f6929726145bb894a9a174fac42e41298b6204a2684c5cf0ba6245a682c5eb230e4e4a67cd08b2166094c8514cf580024c62676c415031a4d2a674c5b70dda44fa66fc1e70f42202c4924cdd8dda3eaa66cd317108e141a669c3931fd127d620289f4904f0e7c41349a387e6268a5f3c3fb06b5289622084470df6171c29149f587be30cc69849dd8ece045a4eac71122be) (ReplayFast.packedGroup 6 0x145610780170042084c74881a48a230c244b0447d814e22f2197c3e926fd07be2d8898c824b046c30d860d041e003c109820d003a3a7c741832f0dc211f428a837d024a0d641ae83fb07e603840e18f3b1e821ab47a58e9705663cfa092ce830a221454109820f06fe3a7c23e807f128e0494a4c92d0824b049408d9262824b242c10989691d4e0a6c20382fd024a07bc3cd45158a2211f403f832f0dc23a0c74f820d081a105420994dd1302242c7538969128e0c243e38db68a230cbc7418e9f0236003c106801d01c23cec1988f4088fb11f474188bc865f3a7c197840d082a104c08d8bc3041e003c00e80e11e7a3cbc45c8f3e865f3aac741847d04a23a7c08d860d001e084430f820d003a03846918f3b1a423d0496184f3065e14542888f311e863ccc31b931d01090cbe74f811b001e007475580e11a42084430f860d1a4611f47418213041e0df41ed92c31e823cf41068f3b1e8e3abc798832f036e17cc47388e10df639cc4804eaf89e60d4c28c87031e86070c01d86371dee52ec9434eab9d3e046c007801d01c23d3a753c90b01e625a245cc8b905ae25aa741c11b001e007474f847d07420e941d480e11d05385670a84229d47251c37589649d43239c37589009d07003c010816b1e623a04741814f1d5623aa741ceab13013a064a3814f11c111f64b08e9f0422084c23e8ea31a463484740892d081a0f6c1fb83f31d4d3a0674f8ea31d55371640594d488fb11f41838e811d0511f608d847d1d3e3a8c6908d231d421854306861f0426249c20989ed1b8a0fdc4968eab86123cfa6e2cea1124e104c74f8ea31a460e24755839f1b8a24b2755ce9f1d463a9e495893f0c1a187c38086eb1e9d3a8e08d800f003a038223ec30708f93a8674f811b001e007417e80e11e7d26de49586eb127d23be47789b710ee266a74fc0c912c13a6e88984229d2f23841cd894c9d273a4c7f882b1202d3a4e15b82b51fcd3a3e4808997071a26ba745c9970dda276a743c6e9130d11f61078ffb041a3f9c10791ef04a2003c00b82571e0e4c4424880af08fa12247e390130396404480780630a563e8431b90bc9d07083c1068fe91ffa094c8064e81841e0834a538ffa9cff104c17b4dc5803a005c007811b01c2083c1068f411e763cf469083a10746454c05783fb1dee095c49f8dc5124502860508221051d39ee37d932c8ccf199c95d4e75848246ea738ce71217e1c7c8664e718e421c9c8724e63aa5628f26a2c3b51a893976a90885c825704ac3d185ee9cab004c00480e29ca71044a2d4d859b0a07ca1adc31b07460d6a728c5bb019653aa726d02920421c8c8114e4b88020bec3db4e4988060c0c7258e849c8b105c839493392661512721c40307c6229445588ad0f421f2440981e91bfe047c21046f7854a1bda71ec17d0abe51f271cc417021207e271ac4171b6938b624b879f10661e0409384ad099a01fc224845f092538ae5c388089c530f7c9a647c19cde1f042124e258dda141a0ccc4ed03321532710c55f0fe938568e485ec9c1b10141cd8e09a83e43ec2204dfd87ca50942104df987c6032483594f08c170a743054de5853a466c305c2ed22a2182c1634cdf87c6337a6eac1490f424b5a54ec51f153a146a3d9c1c10f66107a3c1c7830259370e20283df0b7a4dfa6dac5e320e600440fe4daba26207ca6d2c7a1222e44e26d1c3fb0e9936861f1839b1aef4ce46514d73880a1e3266cc5b702b2336215ec2bd05820f6a6aac6611c7647f4a8d4d31814602640124d2784ba214a692c0b7008a004213cc27926c1257e1ae8cf312bd34261848dbd28f51bc6335918b0d0e05d2359c14f071a36f40f1453d8a7a1a1c37886b299e300dc33c926110de054c98646c980aa1b224d5c1a913550c6642b920f275104fe09f83190f520602672c5ab0bd9314e44a889d221e43d40fa87a7a5ae1e9c2d143438bc20d0a614c1870322036a072c13101c90046008911c977b00446b94b45802253d2547c0111b692a360088f64946f0044704419d80220672512c0111c5527b60088df88c1f0044307453d802214f20cfc011033d2796008919e93c30044a4d40d38022034a4ecc0112449274e00891d282eb00440ba462180221882012c011004908f632b805904da08f402c862b04da00b43ed87e1235e0e1410d83950115271e3af8116936b012c98d49b188a251cc229477d8b5e17443be49ab805a015c045499d800214a42958e1506f636aa4ccc7390b361684813828a894b05040e1803f0949265602293488c8f1ce42c987370b421c0435a86470a39262e5e780cf18a5260e6398bd50d3231624bec00112fa33c41338ce492fb000413482731bf925d639d87370c721aaa4b6c6390d59259e02c8e5292c70e946a749558b7a53aa4a7c655273124be0008dc28c5f18bc01d82b3297d247e65a86c11875245e39c86650e35243e1f185b129ce07a2484c38d1a51240e272856d0a3507960a881e491ef004416682c9016e4682476c01108260a7418d92d91d0207841ea9201004a52b46d248df879e0f041ab48dd84d60ac45de40db8022035406d48919f923c240d48fa28edb1db4547838f15191db61ca839b171d1a060a786808c1700443228a3680c300440308004801b003492d425fa02a097c786825d2005097e13b825f1e0916562e985ef10ca))) (q (ReplayFast.packedGroup 6 0x1d0c4b748f58c1a003c010861f041a05b472b47ef882a1fba46dc3c310d20e0c306800f0042187c46d4591878621a41c1860d001e008430f859111b71c040b59119139a3a7a2c8c3c3068e3ada1e1c34710d20e0c109820d120210141cd859107860d5c0a488db07c60844106841f10161e8473a81e291b710141f18965083e27e440589c50f42078c06484d911ad0f0e1c18869068e24041cd859107f20f0c4b245919202183400780210c3e1c040b589972232053c4e68fb887870f141e1886912020e6c1c184050bc227e46bb89c513b6170427285910b510d1e1c488690706183400780210c3e24dc1c1886907120f8c67583471202236c201895728ca396c40588f50dc233e228acd7713b50d1e202838313920f8c1c4841f101233ac38585e1123213945c389210a2a0d1c1a4911892330f8c20f8809221e35dc434860d041e003c010861f042608340b686ff12320d7c71183bd24b933aea4c838293930e0c4f9840507120f8c20f8e5b10161b843d0911725ae052488c93e507c6107c40491091392176ca1b49d78dc233aa4b6c3470692446447e913b13ad24de380816b223225b43e389db0b6e337a434c38310d20e8c1c4860d0c3e1c0449b89cd07c637544ed8e5b07fe100ca4889189bab0f8c6ea8997262e36c43d083b726e137561f18e5b271e0ffc2019491121524de2ba85e10b7e240c88c81c508da503a434c937070615d4306861f0e021854306820f041a4f3433f886881d316f41f1820d083e396c07494eb10160ad43a58ea299f31e8467c496f8b7a0f8c2108dd515a524de49b83bd041e53441c149118e961f0a463c96f122203cc4634eb787f2278a4b6c96d1d3f1f1c73e4e7581820b1a704c3a11ce91d0e10782110e8653341774dd58dc2202c6ea835c9c0343044bd49e3842608344adc35910e60d5a477c1492361145620283e3042608342de8e5b1c02337a157c809101620043d082af29e10e0e202861f0c2a1c6c107821311de0e241c7838306fe05dc28a83bd082a24dc4858989283e442c71149378426083474f48ef880a23bc70489e291df10141f18419042608342de8eb31cb6337c37086eb029226241ae835f07460e841fc893712b628ac18284d511dd3ace2028e088b23003c010845726ba16441a9816a9d5f2024755d10f22123962753c5d31b093a7e1ab816725813a5e8c294f89d231e849c94e8b8b5e485a743d4051011396e991841e9aef0f8c6bb4e599bfe4dbc88f4ce58ac63392719c5d30b62107c708d481102135be2e985691a4316bc2f64cf9a5ae33ae0a49118936f159ca934969841e084420b88e0928f17443ac48bf8192078a45ec56519c91f1e45e87c711e922f60a8814f130d14464d3851111a11d0e4bd896105f6269a002c40d00091ab635b88bb05b60b647c840ab8dd6242a002c961277a183400287370c361ab4055860d0c3e1cdc3808d211dc102ae306861f0e6e1c041068d211c220acc72d4079815622f2002c0050422084c1fb83db12c225a400140058c1a187c03c894719d60fcc21480050e0233e469088fd1f7e053c4c9448989061234290400580f2251c67583f319f200143a1860d041e187c10681cf07621c0445f89b7139a148424491ee917f183430f8701001e083400e88bf01520382675c0050e86084410983db12d308344a1cdc105663722002d3bd128e01e4306820f001e084400b861f042625a41ed80051d221c0409782ed12863a8c72c8e3305ae35ba4b4c60d0c3e10a43808ea319f233ac49183b112d133e60078021039605aa675c20f041a33e24a3c9610856251c106820f04c6094430a860d0cfd251e03c87430c1a187c10683dd07e627cc675892b0b7a1c044db9149128e22fa675c61f251e419c007820d003a348445f80ab01c122fe45f82b7056a41e245fcf5705663d7203cc743117e3a1c21983f300f233ac306820f0c3e083438088b9124642cc159908a99d7083c1068ea3136e3c9c1598f1b04ba41ba03cc60d001e008430f820d00f2488c3808ceb1d46407c1598ff899d70834859908b19d63efa743c8bf086133ae1598e80917f1d0c1088213117e0f6c45f842b041a083c675860d001e008430f8dc11b920acc491910300f2488c751870112d33a047d548bf885225a4106820f117d2736745896d8dd63a1a4b4c429117a24ea4a3c0c121ee227245cc9cd1172424c12b8f2491c3042417647438006454c3a1881b84a21854306820f041a19fc8f7474387e6183430f820d0e862384495893f12461c04375881a91c30fcc470861b041e003c108861f041a00749478e9720ce25b4070812f202e40947f8900520ae0bb47c3833105ae25a2470c3f3001e0084214922311c2265c4a38e9f1da5206e80d881b1fe92386306861f0e020834928474387e6083c0078021041a1d0c4a38923051e01e49118ea711c11d0e1f9820f001e00841068743051e01e49118e9f1da6240475389969d3f186c306820d1d3d3a9e30d860d029e1ab47d4474387e60f74495893f0b7a3a9c3df889f0dd61d0a753c93f0b7a186c306820d03d23a7e3568e9280f3083c10680789d2f186c4b6861f041a3d2c8128ff11d26419c4a3833120ad3a460078017003a03840024e838422084c1fa944f29a60f6a690c9930dd627ca5e1c6a907fa513a45cc26904a63c723e3c15911cd) (q (ReplayFast.packedGroup 6 0x4e644d586511fb23bac82e408fa0a609ac04791af10de11c418cc94f2081023e135887f10a2217c7a882ab20b212f492f405588de0c647fb823b20121204829826b1f5a00dc02a86c91a6e214c3c583851ea241648d788710c8612f422e8851011e0aac830853d129b4174328939890a7120482983191fee09ac7d6803710a6217a18ccfad063200ac2374319863211be2418f12863312048298fad02420c640d981a920523f641b7900910ae1f841c2951a863309dc6f68319201228ac820894d08de09ec523c9cd209528ae13b8319201204843f9933f20b2291c82e49f384764072292c72b20c108ee2928f13047627be23b90408a4b1494829823b12cf11d4820452592ce40cc31b80590476410432b862f0a4a224c82c82d319a241724b3c23b08da4102292c2530cae149436689ee90a71f541c286c8847727cc11d8631891e3c4a11dc9f30cc2019c016823b1ea200cc09185a50c62259c169905919ae417211dc02d13e6094c24090330c6e08ec3c487cd102e1b248f68d171f1a0aac25189e28477198403386cd10a608ec905905c93e7414c330806704a64b2c4f7c62b10da19e24b3c967241e240a4f1c13101cd276e3959028939b1cbc81449c9836a06c47d68d251fb127161a69334937704ec0d58180936b077c06983d4935f4e4c8c38e208497104c14e82ed04961cdc1fe89af01a6077c9d349af87fa1cdc209829d07aa46f46f2499b87c6472a4cbc38f065126362d8840312ff174c2b485ed28fa21743d0897f130f0f8c194497f835643ca4bdc3e31012202c88787a121e206b40f349439286000a15ec001057925ce2b88e7a92130f7c48441e58b6e07924b7c5d1287125b600089b492cb056467449618c4a4a4a014c05900512536000937c9277000498d490380b2349a336c03f0cd90d0e2b68342833317940cc48d9881a2362329c5bf12050c4e1fd8652838b071418946a38b921a8a10ec637043907de2ef81f6926f1a846b54921800237da48cc0011c0524560008e0686c7104c1b142df876e0b7a278c3f726bd0f461e884f091ff0fc499340338066351a19fc001067d23d69bd82ca91af4fe4a18885a91a3100c06146ad8ad234ea23ec4e90a390ca668685ec806b0ff435493fe802f25841088213002e0fd4a278693000600d408c890a85af1ab47cc82d721410b56769897e806b27cc108820d003b0fd416380c1289e1a4c7694017803a2584108820d11a2513c16590ff07ba0ff40608035002e23d44d74017806a03041a388ff0606100417f88d701ba005c1c482d5127e11f474742d58182083c10685a30f6a1efc44f912d06520cc440082d51fc9235e46b85bd071e53aa47fc8f512fd234600e8961134e046434980030422084c48588ff12f60c0c468490b8e6e487a47fc1ff07ba0fe401a897b08020bfc4f985bd26fe236c47e48f58b7a4e342d146c58422084c39b83fd289e1a4c001811907b5007630d8615041e084420986c505dd005e007801700420074a7581110b6226ea46dc93b0752083c10693cd12751bfe7578956884f083c10882ef05da1adc6ba42639bfe0b6c88f42438d82417a0ffc61b0c1a084410682c70486513a08cc4150826186c30a86c5041e005c00e811912f6007e00f86fe822316eca7540798c2a1834107820d03fe01e4128867f11b6109c13140798e6e231c0ff8111084e01e449d48db8e6e231e741800483ff0fdc6df411191a2025604a811b022207fc4d388af8b620f8ca6d4095812a185430f860d0c36383a434c5b11bf11c1e2078e828dff3de47c482d91ef516461f18e4e82530bf407b81288a2b0fa42a24511a98e0c2c183894c87870e6451542dd87360e3c47341ff801e007438383c30a21044628a86fe812b07fc28a811b0e6e003c1088017042604443ae840d07ee517c1ed87e3015e0252088c017003a046c08894cd0b221c1c108820d024a0ff416786a905b9164610782111cfd0b7600b801d0236044416e8f2f019616444cd42dda99a046c10788c701963cf47a682dd12f51c1e108820d0dfe14441fe82c68dff084410683f7058e00122c8c40507c61084404910f2212380448a8db712e507fea6681ff0bfa083c805905f0b220b644f4897a8b2307fc2fe901e83ff145408d85c30bc617fc3ae94cd0422005c106801d13d2044c0ff82c70a22083c79f92ed1d95145608d800f003a03841e1cbc301c50e0e0798e9a84070f8c2dd81e681570d1c4f7403593020e0c2798347131a265c28a820f042602ac20a80351d4206341c3870b25a20f0c074c8092212538201ac347131a00d44cb40ab870613cc1a3898d132e14542d88591068e26341c184f3132e145405585d3080616c445783e304063a9c07494eb1c9e493474d813b0ad2017494f45918e421cb46b945158b6222bc1018e7d1d16225444e889f221e211440994f913120f0c48584030ba635bc0fa90f100ba04ec62943c3841e084c20a81a111fe0df21c1c347070626344cb89870ac6540a1c1c021001e05cc4e6860d0c3e1c1c8a7838f07c6276c2028e5a868f003c010838310d20d1c2b6816d07861f1c2b689cd0c1a187c37f8faa87870f0c4348383068e15b447a860d0c3e1bfc010800f02da084c106896d06bd0f0e4348383068e15b447a83891202101428a4347868e0f0c2c888db083208344f183bd080a) (ReplayFast.packedGroup 6 0x21620b890a80e7088c6a540558e22507c2b0915c809f01b4020864919e900e609d805d0ed500ce02e80b101fd00a680e808700723c4c0279033005e015443883850d923e34019905310de46248f384a3235e00a411988191ea23fdc0988057808e48aa014d0590052402404380391e26013c819802f00aa21c41c286c91f1a01cc019905310de46248f384a3258a21b48f8820f0c520c4482e865100ae4104239904b24fe34648308fad0c82021408d812309ba3d4405b9227008a38d4089408580aa21bc8c4804f206600cc82986291a323eb404380391e2600bc43883850d923e348d780292012083c0468279139240a47a8827b03923fda02bc5b3005e016c1228e3b0112131c26084e102464d6a02ac0552096021c0199053009e40cc31486790caa11cc8204055810e00cc829804f20664ae482e8029201200e4789805520b21cbc814808500ae14f2042c03320a61ca4830872f205200a480480391e26021c0279033272e3eb40428ff70c9209ea042c02f05661b3c2b38d3480ab00cc02780390aaa384a014c04f206600e4789803320a618a402c889320ba015482080291a8612f2014c0391e26013c819803320a601548208473209608ec7fb820d00b2021c43688710d9a0e1442b936b00523e344e48f5080ab021c973823b1fee00e4789803320a6350c82c8055024604847a88f8d008e0b0c25c80e480ab00cc82980391e26013c819802f08be124c6a1905920ca0c34830872b205217f412d8d5509e614142938fad039a160201cc03320a6407401c900904763fdc2468054807300cc82980390caa27ba01cc039010e013c819803320a618a433c804f206600cc829862910de462422984f310da47c4043848d08ee412c82087291a3249b48308fad1fb2070c25281410fae3fda01cc03320a6013c819803900763eb47fb827d26f6418404289da810f00cc829901d04ee09ac13a8f131fee40a4042c43520c200cc829848d05b101961909460806718c404290290066402404380651fee18fc144901d120647d482e40878066402429287e1070a1f6c8c4803320120214814804f20664d5c1448fad1a0e41844ae8f5100524072042c033201201640279033005e09840328ff7010a1f6c3f09189070a20a43fb808b2096069c0d981af1f5a3f640a0847927424104830921b219e18cc2ea8451250e125c2d984f9109502164b380332012098493c4065811e00ce0428fad009e40cc043827f1fee18dc1428f13050640a480e8251041e11d4820805b00663d440dc878b235e01920dcc04f206600bc36486630c9501960279033010e09fc7fb8637203a0a1478984752082016c0198f51005e0a0c814825100ca01dc82c82ab09724a944f1905d0b163e32042c04f2066021c1428f13050640a413f8ff704a202143ea83851a2a259a043d01d010e3fdc2478f13009e40cc0dc8fad04d211d4820805b0d5e04d411e9028810f021c2478f131bda407409181211ea23e340238073127502161368084810f08142478f13009e40cc0dc8fad007211d4820805b010e1e2c8c48d0720c218ec494423d92a64182102c48f1e2606e47d681b3035216920dcc1b90cd2013c819848f1e26122c23a904b2082140c02d836f205208f495691bf20c106e60dc93571fee18c4027903300760dbc7ec805704ca20843c8848b209606c4102808a84cb013c819848b12a6412c93f90608373259c2478f1300b640a402790331bda08f40dc807322da25b480e905d1fee196431b8467006620947a89189235e04c44ca41b99f1a123c789805b2052013c819848b209606e42318825105646243c8927f0f2e41849bd8ff6837306e402d804f206600bc26184c9203a04841399361255a1e2c3c49061231246bc8f8937b1c763fdc30086cf07964eb427a89b0809f013c237423d84e64072027c04f0902414a102c2692039071631a802d0f2e0cc41369384809f013c0e2848520c211fc16c41c5809e11fc25b84b520963d4482c81c51fee09c410281a70362121c7ec41c5838a0c6480441c5809e195c132823d08ba1e2c3c491af23e2144c22b847f08da12dc25a904b20823d4482c926d04323f640e28ff68a27013c24290610e52412c28993750a49117622e852593e63fda243c04d08ae476a22ed01d00523d4425b804f090a4dd42439060847b4074814867700fe013c3218f51047a11b4820805b1a6e117211ed009052a08f47fb937b0a49192e7ec8d251f19190e814804f096e1214292427b84f636622d2d0290a7b0dbc7ec44bd9c164162243c51305b31ca4825408f93e64022027d01d009e121c0474055a09601544e6408f8902414c027904b011e3fdc16c8055886a015216cca4720a501563949060809f3c4c24090530a7a402402c82771f5a00ac0478ff700aa3e34027905d05b241643218d4285b3192c2409053096a11fc343904b0d561ca4832874520c1013e32b8059009e0b6444985a50c4a3d4482c84bd05860392321c871070a11fc95f904a86230bac188453d8902414c047845d9fee0c66027847f20961ca43979061205209ec4e2408f80aa3e3424090531f5a00dc135808f08ba416418c886f235e21fc4288f510556012425e80e48633414c135831904764024829826b129a19d4175924088bb3c4c11d900920a609ac01b821510be1f548d7838510de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d0e53c86cf0e861b3c61e85f9196d1b3e2e886cf150d16961cf85a48d9f4ef436747898d6e22d23b5c0f3080e020c18087aa8e8f2d9c2fc8cb28e8716bc6b7885b10ba443c88491171b6e388c450917502ee1c2c4608c108e6345d463547219af6216c07f8ada8de3301c3788d6f073e1c1e9cd885a8de3301c5e885af1a1635ba36dd17518211b3e5b58b350ad216bc27c46c98d922f041838b888d930bf41808b7a8d8b159c37493c927c91abe1df824e8d5702b4a554687882e39140fe8185024919e636093f48ceb174424b91d501fa1b048d2466987f2087c18d895a8cc716048264659a82e2272325c39b0651190e20283e121820bec87e463ba7ce461467246338d824b1a318d1c9048918862f7861f90ca204c3f5461b9012216c44a841f0c2b34843968e8a8c1b100c17d94cb23a90cb6196939e8c0304547c745a587e60c6c44c85248b170c6c1d0925882ab388c0aa8dfe8b0f16f43da88951a6637a229ec75d2821055613286eb00ba35b48a48e7d113a04ec0aa90f50302168c7f687a88a4b1f0c45288a11c461c2c0bb88c0887f10341cf883e887b029c0eb426584ca16c421f843d0ba2528ca594513873e4dda132c26513d5134e07684d28a23022c99d450b880244ca284c71f0e7d14162f28119040113e668585ec89eb1e0445490c085670f7c37682b3083d13263549150898f173c26644c3a926130625c8101004912f620b812503f112e6082948c896f16bc74b9174890f1c4424344a58eca045a233c15308cd121e1ca873088f305244d1446f8b861d742ff42b3900e0aca233c6ed0565118e88b87a125ae275c89640878bc2021a1e5c6fb22950d1e0a483ca866b20243f5426584ca135419a83471381117622c94a088a31bb466c43198ff60c6221dc40507ca0e6c619841e84cb099419a44398f4249aa1e5c6fb2231099613284d50795109e2bc85fe879726a44e889c1087210ec21e891d19f603b42dd80cb095a20bc8c783858bb613321a3c439087a43a42dd891284cb099426a89c084cb099419ac4db11a50cc61cd844084cb177c21d843d0662274426688390b760992198c0f513a10cae9ac84ac86332294a0f431187ca255a186d10f0f92202445589570e4e50da16ec0a903a50b661f292170e42255a16ac5e5281d0b0e041839103810af61f99218856714242c2850a855f0abc07b80f316b90abe61780f516550a16209824105de1bfc1e7838924b10a0e887910904c509fe18d8be684f708ec2c3883a84f308bc8c3851484d316e42224265887a10fc3fd425b8bc604f40fe401d80760072125c413074a51ba122c40507ca540c2d7841f0e4e1cb49f194e0847b0634a4981d102020414087423b881208ce36091c6845f16b4222422387c2536a109c10905e1084609792c8800b0014125420f800a26d2106c0051a4908160028d3083ff001461441ef800a1bc20e6c0051b69072600288ec8373001447b40db800a036a008c0050021067e0028bbc833b00145a24175800a1b6a09ec005033904960028a24823300140cf410f800a2792069c00513c102ae00280d2812b001442c408b800a274a03cc00502e900de0028620804b00140124021857a08ba00ec3cb0c6e4ca2002c81b0009005e0d681b51e01003e2049120800b186c30a860d041e187c007800503720fd415586c50182513c34980171b96231c383841103fe48b408792ed05a9003e00e803711b601e404a873701163724007812505b9003e045901f1b921b140078021041a04f40b58fa11d02046474994eb015607ba08cc7370e92046209ec08b1b921cdc092408b8e6e083400b8943011604961fd81198232454a045c2dd001e00840b58993002e083405582b101163e7a055c3e3083e202c3d094eb03c616c40a788f8812b007401b88db00f21d8c106901f1ff2005c15882b31da602ac48085b11b1d022e0a788fc803b007401b88db00f226842d888eb041e15a42e8878d12e217b4388898110b6267c1d094990112243203cc9a7001e008410683470e6e1b1408c87431fce372480f91530e8e0fec80d816b1f421f1c19a9119131221dc4734037806e001409284051186102c204890d12d225aa01bc01d080a00dc2058409121a27a44b5403787fe38da00ec037125a007445b8095127e101403c401d806e24b400e8969124e10041f18079127e1b1449181c91c960a6c90689311012202c40087a1011616c426c89388117083401b801d0d8a07247f3901f1246084c0f481e71d26052419587490e8a0d7c4954079806e24b400e820d0e7a16f41a382051272248c0e4920d1fce022c40582b71a9900de002801d0822231c15580171b95007600e803700f224b201bc905006e04f400b4037920a0f8c201820f0842202488791091cb2249c2fc8934803b24fc4828211041a073449c85b1006e00744964037880608144918037027b0bec4938413084d00de1f284030ba608347f38ad30842472c72782af2a3a25ec01b813d0fa508161f2820d0556005c210874b101507360e6893f0422083400ec01d000907361a3892c8393248c496851105f622dc4b489268373084410692a3000906be2b491ca8263174c72440ff8b5e1092044d109221e177c04481f281cb1c44014408f8b4e2254884943c811b4f8ca17408b8b5e37f2044d4271141021e272856d0a99) (ReplayFast.packedGroup 6 0x100c42b85bd0f86244488b821f0e6111169fd81291ac62d0a094c86f1925047e53c8265023e04a42de844506062c9c3eb8dff0f86244488b86da888b1d1c60d4129904a03fa08fc11f173a0c0c5c4411f86160c0460d40ff94f2047c3908a790262099407f811f088a04a2337cbb1060e3012094c12918060bf461c4129905219bc09485af103519be36484112206214c2d782fd0f2106be61d82fd1809047e07f9501026103fe1328a790cde03fc39f8309163221dc60140ff8cde099453c87f7035e03fc5b38cb30532100c6348d950f86443c40483e50666255a07fc30b0b5e03fc08f94e70b4503fe5828b5901fe1d2c42e41af992232042d780ff10ba445c8b283f9035d1fde53c887f1922306c3fb8b4290ff0c0c61c8b2710ef16f408f890e8e7f32445ef948719011ae635e86b90e7d21c65e0830317bd19be132813114f21f6442f8c0519260c2c6648bb10cde03fc65a466f90ba45941df866e90bf0c2464947d998760c0c64943359cde443c19a477787d207a2132cccd0eee0994207813114f2217c8ab87d91ce6301242fc77704ca361c09848599caa489a40cc69320fd099613284d5103120ee07386d38da63d4a40cca7910320994412d3fb0261206661d883b16d11dde132813114f21ddc40c83e50b7a4fec2028df91bfa108434988091016443c3d0911708f2530c8a4829d01824cbc8a88b35077a2ea240cc13104ca1ddc53c93fb1686320473787c30f42445c6ac85a31bd245245ef80c10d264cbc62547478e8e2d0a3bbc7610d96247c858473f905a4a4a132c2650e7e3ae2222c5af081e455c222885d0f42445c6ac88248e7f332460e85af026229e426e8cb50b9e1094a43885d07e21e8488b873f0e8218ec8ba85a325ae1b84349881917a203040a483ad2656257a301c7770c05214e5e09285182120a65e09487185504a62e98128903717bca42885b1af62c6236dc21f0db51d2e88b874b2292087c59a47d78fae2c9c07b8b588fb31bac63543ef87de18ea3c2c3ef0ba218ea21ccd7d24d509a6134843910b91b4e06580c917d50cfe2e987851b6d09963af882882633334576833f04ca04c453c86d31c0a1f62369c4a312b2101419888091016442488b8de9225a2fcc31685db0eb250dc35c86bd25261b4c41647d986121f6219fc265067e04c223cc47916310cfe53c84050b7a37e44298bea84cb29e40988265067e29e442c83e50b7a101414e84211bfa202440586930f42530c060932f10be206a19fc33f0d6e0f9465a84050bb6370c3ac89f118d622941c48ec2867f077463c833f10df0c2c5d8433f880a16f498183e508422b4c40586e10f424b5c0a48c6b07f24b6418d833e90db1ce48de485f88262ea242cc30b16d2358c5d84857996a36545b448538b7a365a416c879105909960988c3b123e1b2c1324851a18232d2132ca790606406201cc265007100ce13280328f4f09943d3400784ca001a3bcc2650ef120b6132882c8c070994301477784ca1dda3b7c2650edd04c65768131192511e67378bf2826304c426a8478903735b459a4807881e0fd414e928d22b511e653c881b100e2da414f840b08f2469c65a480783ba32a406584fb100e3b4c60286931a5e4b62425c5dd01ea24ca40dca79026230ec41d8b6903ba178c2088cfb1cd61b2c48f8dad1bce3d3405c80cb057a206a41dcdb70f8610e465448398902146a415c1b11fb51f5e07980f518551b3e2de8d2a826304c4367479398760c0ca6d433f80020d7a0d7d175189504c6576833f199a29e409881dd0eca1f846f981af082e1e4c3eb885d0f424e4c96c8c6a835f324c61d8303035d20a6365891f20bd06be2d783f10ba210140d7479387e216bc5ef8bf31b8603fc5e894db10b60c2c8848b7b29c21c2c704479184762fca19fc33f0d9f1b3c66544f589ea4de2367ca7915d60a646b68c688d2b173c56d433f8d2a1b3c53c833f15b6521c07f8e5d15450cfe34a86cf02620cfc53c44799ab249ac5f5433f8822077419f847907ea1e4223cc829290e35b45e8433f87e611e414e9377067e0b243c982c688f320a42e7948701fe50d442e94a90f421b8423c92d690532fcc2e8879690332feca438cae900f35b463546958d9e29e434a8aaf0d9e16bc40c46958ba216bc3f08c0507ea201c2f7869510b920968ba8bd0903735b462a481984762b6a403c5af0ba217bc42e87a10ff34e4c63547e18ba252123ebc5af08891b3e57786cf0ba216c4289895118d91b3e53c8c3d04f632da098ca790d9e04c45758c9116ce0a64634840311e220248878d95196504c609887d70c6317442d786310bdd1f5e3678c9282632dac3678a79026232543eb8c0707c60a742018d6308262ecc5d4830b27151f5e64a840310d104c63eb87e114f216bc0988c1b0fef36dc887885b01fe3202098c3e52a3e04c461547e18fae29e45a18b271ae2204442280ff16b11f5e53c8b6b192a30f42e987d387c639223e3c90f1a3e047e08f94628e8f17e464046f18612523a367ca790d9e1bc46658b67053e332c390cc0305324a1463446f18e8e30e2367ca790e421b3c3788aef0ba60a7c3d5d48515451bc620786f1053a174c2d88ba90ad21fe2378c5d30de21e5e2b4948a8f2345944e1478ba2ca21723a1c31b113104a65938b1902522d62390ca790d9e1d0c5778721155d)) (q (ReplayFast.packedGroup 6 0x10442f281dd03fa067c05d853a91ef494c77d8f09036e3c2a1aac3551655234e30292f68ee31f0c88787a1222e216c3b8485f8b5e16b456b46a190da1a821aac27b16b908bea878355233103a6a7f80e9045e213c42f866e845f53fc117866f0b3a23dc826857711a523de2b18c8c91db03f443f48d38be221743d08c8d1936221456548298bda052c42d4825917a461c44247138b8e25ca32ec48d08e611fc2458ef91f023dfc7c2805b0cba00bc38947758eea234c59f477581ea03dc590422fa9fe03a41178df31b010b660d1819b01ad08be3ba8555045e16c433794ff0b3a15bc2bb86cb0d4e417ca4c85d1105217b44fb885d10ca0e6c88b88130846209416c82db14991dd63ba85e70cde08bc0748767209a1b2c82f856311da23c60b3936691db29243608a6e8eeb03a4117866f29fe128c19282ab209a203c2b1933b08ae1dd49b3486990d2206a45bc1b51e29218e0b0935c845f08bc074866f0796217e25184e509e603a419282ab0bce1da442f477586aa40d43ba8ff890bf4cec22b90350eea15bc9ae83551ff119be2f384dc8cb30c0c1858b8c85ab179c75c422f845e16c4212885d05aa03a41fc83e30bce1d9c26e91450b3a536c185916517710b561f185b1045e1094432881311ce21743d090e90bce1d9c613859d05aa196462142d5848a30da117c5b10bce1d9c117859d1962158c431885d222e169c65e422f87c616c4117885d1ac2327a074c2d501d2298a30fc589262d03a6337861f0b62109407444c78b9e125c26640e985aa16c452983df14ba03a42e88a191c22255a074c2d514a6131c2b784e50ba225c450192550e1603a442f44c785aa131c337861f0b9e339453a47c7871e1e4e20283288cdf0b5452b44c794de294c98b87a11016297433792dc85ab1f1c16a84c70f2632142d8842510ba1e8428a94f702924d9c3e08b3c906f05249b34793898e139416a87c703ba17943c985b1084a21743d091170a2a53dc9c9814926ce2b044e5845f229231f439b85c70b52125441b80ed15491e4e3e38c848b131e8442e8ce4898f0b543e385e7098e16c4212885d0f42445c98b88b7229253ec64744c798fe16ac98b87a110ba1e4c2f686ed0b12336216ac7c7188e173c2d885ef10b62174887918f0f4223c44768c510e6e171c47b856f09ca311c0ee85e50b52125455281a101da131c16a48f18f8e23c462448f79cde2cb2478c7c7188e196462885b10b9e17bc42d885d0f4220c421b94fd188923b6439926b188910de2d885cf0196125c989843723ad23ae3d0880b0fd5239e1818d488f8f526447385b10f8e0f8c598842510ba21943d0881321d243cc597814926ce2ccc6518a810aee2e0c1c483a900322bea473c5b10ba2188232cd3e50ac61962263c45f098d21ce99d887326cd237e88892dc91b716c43e348d381e63062463c15919bd230e2e894e28f230ff42c784eb0e9a1e448c54085853a021245bc51529ee056463b48b582de01f47d747d9a62e293a06bc7d901ae009203ec07d140a053c52a489388064b7243fc5d328a121de1818b2a90e3492462886e9189121be1cc82ff084521a62b18a6f0bf2292242fc7eb14a5215e2fc8a7290a7163c99848298ba217b442d885d221e445c6ff8825943628542d38a1e9037158c50d480f8ac615a450246a79ae6535c52146a18d4e1a8401b4095812a124a3ecc7d9004914fe38c87170a7d1fde37485068f47158c61a412d8be21e8c09647d993b249d2117c22f084a327a3ebc70b1ae51f4e0ca85328f27158c63f47918d4a1c123a5c5690ac62b623a3c32112151cfe13d8c848e6b0f2497889d88e63158c5a041938aee0094102819289eb13d456f46c9a1822b7a19dc1290db603fc1fb93b114f21b6c07f859d0d92213c2d8833b15da32fc2e88d7e8db704a407f875d199203fc0948e1914f21b6c60292f51ba11b6e09480ff0eba3324a8093bd0d932bb46c18c6a8d67101c079856312911a7e46f941506b90cee0658ca88647087c8a182cb0e8a38ba132cee710b504c612083a9064504a653c8c9304ca2da42018cb510ae1774887880907c604a4364842082530f8c5b48403084204c46b1812884cb324c36d826501fe29e465a84050bb60cec3648c0507c2032490686431012203c61d841527f644243cf8aed286e1acc096870b18d6020c7048bb0867732d42ed81dd0e6e0ff48a586a90dc20f8c34f86fb18d60e3c3f589f11016247c3fe8417053a0f6c18a93fb0676053c576469f83ba32fc34f87d90252105c14e80731a960f6c10f93de8d3f1a7c390c39b1b7a3a32378c6ed0e691b6e1328a79192632a406590e90b761ed488784051b26215c34fd3fb15d919be1db8db08cc703d474d42b3871a159c0a982b289932b8c33144458ac62fea1c1d1c910c50d86181838284cb332407f8a79192609941fe85b107c617443c985ef10ba1e8487494c31952030426441818302001e1b0800684cb30140d7c40510d104c661d87d316d1047e352869f006d03fe6668a790262099407f811f088a06bc207866f076245641df83c104825162222c4450de21b6c9fd83a904821c841f283091632162c37f838f17a11c865ef8b431ab24e6c3da46f186160c1c5ef46db96f60c245ce46c990be3012222c6f110e1047e0989501023e03fc132813114f204a49fd844516d2) (q (ReplayFast.packedGroup 6 0x19bc0bc87f38bca1b4400346038ba2101430141798fe605e454547f38fe605e4410885d0f421ef23f9c82110b63bcc00347bd96ee2a9a3b6c3ab25d51c2658e869916e11c1e20992188d7f033c50746bb8b9e2d7a16cc103020e0092150c305172905e60bc86bf05b20a8442e87a1298a0e6c3f942d9800e05e435f86bb10ca204c42e87a10e0e0e245bb844117c50a862e885ad054105e600386bf0bce484c3b387091be24b643d885ad18f2322c35b80ed0ba205e4150c2a10bd905e642d885d231e1e8416c81788e13179c3b385e7242637c496c87bd20561c246b1876c8f7b0ecc12087bd1043174c12e47f38ad217442d685ed10ba1e843e794c48f7b3aac42d47b1876640ac3c8c76d0e130e4438446bf800e1afc2e8851312e22ce23bccff50e3a3fba35fc6bf000d1d4e2e989708d7f103c2d686bb10b62174887910917521e8471188a1053a34ac5bb81770e1623045ea46bb8ba616b46eb46618ba21ec43a946299ed23cd47aa8f591ed63d9c33082590c511a3e3bc88208c8b05dca8242338f7a51ea003c007184e16c42048233193d18062b485631541112e3608b5c854315a454542299b062ce20bccb3127262a1207cc68f0941016e055811f059a0b2c15089d9045200da003c007002616b42e880f90bde15a402d40f98ba2004c2f880f91496522c5e240f990ba1e8442d910921822ddc5fb405b90ba1e8442d91090d921802003c11b000e526432285690d96149c02d93bd01f225dc60a40f98ad217c442e884110b644242d684092182535c35d86bf16ba273c62f870d050621fca3e901301f603e40bc856f089632c202dd04720321234239847f09163c4481e902f209e016c32a802f04ee3ad2347c68f07b511762e3845c8c8b191456f885b0e2f173c12e4645a2121b24559446789ca1e4219dc4090cf10086322802084bb16b42f7419f84ba046c0cf4131882604c215ec56708cd09f620682bc84b7105412d404f84fa013a108c013067501a603482108d47104c704409f8236027a340c2512a1118a63148cf08ceb100c6c245358aae14d2339c1a70d0107261fc81c88c970f8c47146338b5e0f94301c5690c9514fe2d8898688cb15a48e242d787f6034c3a640078b62149c16b84650a7e100c4bf84030ba62ab447285ad0bde518c42d885d10ca443c3d0881303e643cca618441027601744dd8031018e001a29fc46505ae5264591853f14fd119660f82d78b62180c23282d68c07526431985ad167a17e463a444b8896119a226cb7717b5112e226844b0c0518ce31985d10bde216c88791d5190918cea4c85d10bde216c88490c1167d0b5e16b94990c6619cc2d685f9159d19ce16b94990c66518c07e8ade8c672a0c2d68633150919462e78b5c88d31004234460196ee2a5a29fc5ad08c911a617d920c88cb17442f7839b11950c3e2d6863285fb054462442d795862aac56085ad04750a0601f813684bb307c17e8be28347299c34c8a38833f11941848bc481d30fa45eb401381d2004c0cf9410805700ac3f9419f81d2004c28980e900260a742f3875f22b60e9443a84dc82cb15bc9334003800605941ea40af87ea0c6c15e8eb113b2068c29f934a812b243c12f405f99ee437a009c0e9012a335402f8115015e0b5c1d38012815f017c074809519aa21a41404095815e025402f856f209a15a450440af812a017c07488271169025647e805f01d20fd42f380af0ebe02549448905114600f402082cb0d520b5a04ac8fd015e179c074875f0d96017c6a7819f0ade1034a4c82d702e2452c49b836f0129067e2f388fd015e1d7c02f8a2d101e0c3c337873700be03a42e485b104ba067c451425d8ba20972187c0e90bce404c3378f0b081a09dc8a5817112a64112140c5d10b6209762f6885b221e0c3a057c8fd00be28b4057825d0ade179c3af80e907ea097c33786a3246a4d9c33f8e1711ea01143818468815f017c47e8a2d101e02bc12ed289050102be339901320020974785406f80de2404057430f94e2292c8ea8a1c85af28745258a710cea29aa140c05f0d96007c52540d787ea304a02fc0e901ae504402f419384ee097484f405f80be035c07483f50502364416b80692552064c95e944327450b5e07480d71b220abc7c742818502045406b8c82851b0b5c45d428181ae23e202fc6cb01ae417c80f80e907ea10c4208843308320aac300825105b6048478a828d050241548058651061e017a32ed23b29410b662e794068327477c91c82c681af03a406b829d0bce19bc8ad93bd074a21d43af4057853a0fd402b409f8006027c0b2c6931d31037e3768b6481af03a4a8080de80274d9c0b2815f0326004c06b40f781ee2c0206fc0df2932045206fc5e709ba128c47e80e907ea149c451840d277a10ac365875f120624dc354914b10ea0f3c06f82d91a9e0dc4014865d0a9d0b661c387170e324a7401b864923dd037e0d182d901be4fb49e782ca921f4f3c8f74673891a122c12f40958a9e19cc94e8094920716c4481490d89ca26ca234c4690cca153a482c06d260e02ba47ac6a911ea452a481c903067e2c22481cb850f822be247ec0e907ea23f4206842a9203010c01f851c80df01ac037940e8337087c34f40658336019232ec2af0cb923f61d280e880af45f402b82c891f33644074453b83b61214249419fa5f2) (ReplayFast.packedGroup 6 0x24fe927930f026d24ee979821386de084a46cc39f0636533c33f89290cca2362378c5670de11eb6053912e8b0b16143d649318dda056498b917b28a91bfe1fb8c128def05f42b08786883b24ec20e88b302122bc45528e0d1991107649d8413080a30241f08b6d0dfe1bdc18d83a31dce162c404841d17691bde5b68931195624ec6048c6f071e0f842ef89f50fd627c433a8cc91012202c35b8177221e44243d08dff11424c5c076870b0dee330a37fcb6d080a24ec604841915e21bfc2c5876720f6213c3d8cd7719851bfe5b68af107c231bc1c684190ece1ec412086fe9277302461f8643197124e637d933a926f085c583493587f6391a25fccdb288e12fa37bc6f722aa09342884181829a060238fc71f28a924c620c84a3004624c42dd80cf1b2524c620c87670946008c1cd84050b7635dc1978bfd109e2f4a487cb290e0e2cda437c5bb065d20060548e788e1b1c449f092968a8307442a081da87870094087845c847b0404053815d03a1061605383a9047904fe884880111421c3409f40239956325c02b8023126a21ba011c18500ae21bc1e180a1004521be0c2876512610f0e3b286b1268e416a0c2cc9700ae21bc5da81850732243a0c2c3c3030a008c5b6490f87c62ed461f890f16da23eca4c8cc8921f279c48743c3976a302420283c292671d1470f486f80ae24cc050886f126b22cc5b6486f90de3022499c767126330fc36582431971008e1f18bb5080a0f0c60483990045211e5b68c3f0bf232e2410c1eb108e2592050c2411bea322c1d480a08317024401241859c72105c084818503162082050c10702060284012415d82ba058c012492d8752464a105c4e10ab21142104c20904162002401c5d70e2214dc8c193e68b67125c36085b2811b1bac1f5808c8b6716cc38888028b7316e46b347f789c21fda113c227004924ae6d4941e883b0c141cc841c924f1754a3b40239de6008a48ec3f11b490a0e20287b50f420a0c754490f8b76101408880cd018e110466f8809221e442407dd29701f521be5bb87b5080a03444fc431989c20c620cdcebf286d015e57880571b72066c5658405154e2b542dd8e4b0f6e27e46fc8ab3060a0e3c5048a93157a4f5c2c58a8a841b16eca61419b923a066c5598acb152624ac43740fb9c4637fc09d80fb0301066e48e805715962acc20083fd07c6249c4878a8b0bc624ac20f87eb082a0e2455e907303fa0c8c106819a9257202488486c8924f2acc365824315bd248e12380d2923b247402b800315aa2b2c50483fd080a0a7439b8e51071e1c1c55e491da7ae24745658a8b15260e642208ef3101124769eb8d631515244e1fe87511c2e3a52488c3411d29241638383b28e8f0a74209874690cf4fcc8054679958a056455b44f5a66e3f6a02bcaf115aa19e402b8af509f62a9a02bcad509b62bd4504926b01961ed4769910f0d26219c5458cfb00ae13d2433ca09053e36dc55947a782761e9a27ac4f5156519e656a8acb15ea2bc420284fb154e19e450490e90a16329c3da8ab3061644245498c790d6e219c56f4679959610144828a8b082a4f5c8398ab315be03b433c490595ea13ec5538acb120a2acc487c5f915bd24167798d6310122a4c1cc831091f305dc043478791f234aa2c2c5850f0d240e2d793ae920315a41cd8e1491fb08a447e88c518f523f611485d112e24ef462c48f9829e43ba216c3c1085923961818a7c91c7067c67148b587424bfa41dc0470c1d1b461cf9304837f020c0df44c98bce13222d6c2a30e0d0b0e18d83a1043e0d5c4de8d1c8453231416185ad000e08a436881290abe17442f6885b10ba44243d0883b10d32ddc51a46a7896e3082161c00704521b4409485ad0ba2157c2f385ed10b6442442e87a124260b0c41d86a68fe70ed42a246a783ba157c69584150e22293c89b86a6858716b42e881290abe17b442e87a110b644243f9883b1429087603b82c304390d8e206836302e11b4611486d110d216b445a85d10abe144c6828a56916b17442af85e910b6442445a48cb82921bec13f48b5a52e292a434c5d10abe16b42f4885b221221743d0883a8da3001c368483b8a8a1fe61da941e8da329e436d8211107508a63fc8229116a17342af85ad0bda21743d081dd190a34ac5bb8869189e2f8c60f92d90b361b4245dc37301c922d62d685cd0abe17b442e87a110b644240ee8d2b16ee22d43688e39277a166c4038bd4916b4ef494b8c148ff3001c3fc8c928453001c2d6822919261fcc5a342298ff216b43f993bd04511fe62b485ad000e17442f6885d0f424ef43fc48698b5a20a23f9c40b1c791e5e2b085878e22535a003c00710d114264048587241909161f284050ba2540c122861b1016442488b850929c1001e4628797000e004c0bc8a5b17b2521c63a40078fe61e5c0bc88b508161e5c2f387670ba2001c0bc85b11176216c432910f2212204c0fa81f311421d6407681770e161adc98f87b126660e242208c7a9177174c6eb48b5918a2cf23cbc79710d305e456a4797800e21a40bc8d8b0ba2004c3cb48a394d651ec5f6479794d61e5c5f6486982f221a45a9487f82921bec4d148698ad217c442d910f2212388c450817710d21c2c46048699b0631620aad149112a443c0aa4841881621fa410d19b01560ff48b5860a84bb173c4c2825c82f3)))) (q (q (ReplayFast.packedGroup 6 0x1f8a2f8c23b182a1e5c11d85f10f6323f455945f1956617c43d887bd10ba08441f987cd07960c6c1cf889918851f3642e87a110b64424a0f83b5194630d23d8c7b10be20fcc5188a790b6238841f6885d06360e7c3d088991236079c526887f14911ec62f883f30f7a216c42e91090f421ec42d8949517820c6c1cf941f11320ed45e388cb03cd1ef67108c3a8f63216c42e91090f4252545df8bc10ff2328a2f8c0130ad2292c2f8885d0f4252545e247978476052c60f473f957a08a462c46118c22485211dc73f04761dce20885e7074e05c211dc23b2932317c63590c1115621147108abc8e7f08ec0a58c4e8d5f1abc983470da90e311a377c5a31bd2030440c46df8f7a2b52352d48b154d180ea458bf0847708ec11e86028d2b1b0464246038476052c90486028c3b16c40b246038e7e298a2c8c2110b0f16c425f435f8aae522a11dc5b104760d7a232d14b0d5221eca864447a22e1e841f885a325ae1d0406081490d26257a1afcadf0b621e5c20484652932247a1acc3ed1236549c3d0817710ba07f42e588bc84874a5c108414b8486052c60a42a98aba111a121c4190bce1d9c0a586cb0486317a0b2c55d0b0d052e0a58165055208f400388fd06b2187455742a9847a0aa21acc5690aba2aba154c2a906b2231455742a98832179c15484f506bd0aa620c85e70ece0d7c39b83fb0e9e1a741548aa486bf16c4462824515690c8e884850882cb05940a5402186be50a41d0802082cb059411ec4150636524c1d1818d049e12e411e41658832179c0b28767109e0c8c00388fd15c616c4a6b871115d90c8e0b284190bce1d9c2ce88c506462a9a0b2c5b1048a0592242c5cd0d2905961f1840115ea32f436081648647190c56f41658b6217448e289f1128e06dca77414b82960c8c520840502ca030c3778bba82cb052c191841910122044884884512de5384a9281290e16303c2f281a102c90c8e0a584850b220c8c46289fc864710642d88603064604a2301c5b10ba21014389818f1492158c6b9853f0e160e246a84591829612143188a4c89a734cc481448582961bbc24284050b6222bc36f8b730e160ebc67644858b620f8c0d78603152d0d662ae861c8297052c1ac8a53218222ac42285b10c8653e41088a3286b3052c1f1835911ce0844408855d108a1fd20a5c4d3090a1bbc0a543238d4a53e20a5c3230b6210042c885d1066e17b417d885b029628e22c8c4190aba158c09487130b210c8e1918013140e1064094861d8b9a18722c8ca6f0c8628ea191c401083216c43868591118a0c8a2c8c5d10b211c362f38d57101d1bbe20c8013025217342d8869f088d1a9642d910912dd1a7e20c85b38aba04a22c8d1cb12020f844fd44f58b921aa449a44d38b620c0c20083e30ba2473225fd4f917ea216a242c4850c6216c42008a7307c6173c25f8a3f0422157447291ca897f0f8c200841905f61edc8e5859114da15742b1814902524d9c53b44858832179c3b191b886b316c41f190f911ce2044422842517990cde2d8899a86470c0c98a42818e060114140431f9d123b9a06dc1ff02be036a17ad24f097d0a469fe86ef02b20bd213bc1871b5d09262098ee6842b0efc3b941bd9f4e3e6c0d88efa82db2c6c49b8b3681271f948684077806a0f241fe842a801f135c00740179f62005c7ce81b11df9016e06c8d8c80ab0ff410f83ab06461a7c06c805b063a015202dc3ab23c20f24881405582da385c37d83231a3a02ac18f8093023e0924a15400f80aa4ef400740058e6e001496c8107041d008e64b8c3f05fe2ed2007c023034e1d9c02a884f001e016c83d8c97080a1ec202dcdf1109e4c8418d83fd05561cdc128821f07423fe498283590de6121481a80770f9a1b3402d83c9151e091c97286650521016e12883fd05920b1c08f80d90c9e091c8ed84f520150156007805500b60424002405b90de0154207800f053a0b4c1fe8737000a041c107874710da016c12681bd1e56243a0dec023001e21bc02a840f053a0014083820f12160c541fe874701560b1c10a886d00b609347958b51072a16ec19b4055987e31bc011800f10de211ca4c83fd182610342158389029e30943658409195633245da8cb90b761c4494b85610b66015424b86c1114a229c454870d19861fec2a387810dc2171c3a886a5118e09dc0de81770a5e134c0fc48c79f6642bc6cc837120ee09648484009801205aa437cc9700461014655886f18dd008e26b802290f70d340b84023801e008c1fe930700ad1f162e389128047003ca7d80228ef310146d046ff83a2029c9c04263914a1f0c13146818d1a46520afc32102be508a2c2c87b0881132e2db88c6883b23ac98b4363829e3e8a17cc30505f62e2a173c14f037616143c3400f883a325c9de841d192e386420e8c9707ee003c91086ff176a0be41738b6d1c720dbc49d91ee85f32ed46378c09288a171c4988cc285cf32e42ed841d192e003c1fb92210dfe4f1c5da8af118de302439b8dc11262330c26580ed06c60be417392f323dd132e0a7840b072a0f9c0fa8d2d0f861f143d087fd0a8e078ca2a871f1d261c7434081c085f33fcc6e083f70e6e3ddc1b182f109960a9412683711fd6022c01484750ef1003e37f93c7176a302461f82f9053632e436585db0d82003c83b80ed127d1bfe20e86ff192d) (ReplayFast.packedGroup 6 0x15942518457206a019c09e81691f5e02448158349068a0dbc8318ff92016094c09a409188aa3fe46f080411ea63c540918273144d019e6f9810d09e6042c08482d31abe04f417482e5004e417c805844f0cb6205c366823f0472019c04a86672085011e023809109ea0d042e6832501fa07746f984d725b2159647e885f0bde07e642e87a10dbd011e04884f50682149c19280fd082e07746f98f8f203e446c26481f90b2e163496c860107820a8c09e816908b2148c28e90350aca011c82d80e70c7a3d4a300c2ed05e60dec1b792f31c4d011e22b9035063607746f992d9082e446c2cc858d0b2e07e480f8707240e0a8c09e81690a46159437e86f5222a416c01b848b008e193c82a862f1ff102462928091068113d62f38767073e179c27a87668be30e7c192937701f914961cf84f5864a03f41f9919c86834ef41a0429789161234086810b082e077414b829505ca089451b443f87e61db21a0c179087e149427a83408b13042420b81dd053a0fe447980dd1b76182a2b2c68b26a514961928d8b01f913d62e78c93080a13d221fc179064a03f46c58054868332044628ada84770a8c93a4229901e1804a43874a82f35264094414d891611fc2469055206a3c548f3926f1c7503f601a861d04c9024629380558bce1d9c0bc403584ca052c044803501224dcc07e8055047632a202acb6900aa03f6251822915d901563de8055123e16c449e40918296022401a8b69012230145bb87a10a4902460a58265011200d45b480fd19520eb420385d3068203fc2d88c05199a02442f6855502990d0660284070ba616c41a0809119ca44d465f43418b6229e436d86b3109e32fa07ec14b04ca00d407e8b688477135c07f40fd8b62101c97a894901fa32d20bcc84f099101de27d8b770b1229da01ac089006a128c9b9817880b72174a924035811200d43f0826500b608ec03b80af8bf2327a03bc3ad00ee1c4c2d8861b0ac6101c2e989490bda03f45fb809190ba1e8442d910f07da53c40f380c10121016e3f0826500b616c400980af14d5060606681f2815f174c74287c30f42228a02dc14b04ca1f8401a805b11e2004c30d84070ba617c40fa87c30ee21e8442b94951819016e3f0803504ca1c4c2d88633030100d604487e10aca099400380350b5e016c2aa85f90e9613942e285690d922474452405b8b5e174c2f6843f10b500d60038847006a1e8c02ac3cb103100d642387fb01fa32f400380dd07aa101c39b859d22961aa401a805511ea1be41a085b12a1a016c1e4947d069a05dca3080ae908f21bc07e887b0f46155400388471032229427286fb0b621e84443814903ce0fb45fb487b90de03f42d885d30bda216c2038bf705360fb4206839f063d21be20385d303ea1f2445588470ff51e8e2b487a2908f15a436448198bf21d2a3fdc4070b6225222b2c265029615942f381150ebe1fec7c74565800e24e42d88181067e17e456f856514dd1fee07e80f314e106062039449030225223f0c14b0fc1062e04e818a8fc31f843fcc4d716a51fc6507878514351f8600987e08fc7158c5b147cd943e1f3458f47e1963a1f763f08a1c8f9b521c5af47bd91fa2b423d3ca6d0c7629a21f7ca3507de297a3b8c3f10ee11e8e2fc8ae08e9b059c8f447218ac6300237fc5631475192e203864a8ca3321c63f83ef17b519162b18b168c2b23f457645f1855e060607e8a708113099404485d3080e17c464989df0b6226341f186150302333230ac98d15da18542b18313197d18c647e8ac68be3099404485f10c6216c43228245197919162d880fd28c518ce2b1861a8c6309942038c9b0b5e23b464245f1811209942f886150ac618c430d8713000d18c62b189390c3717e46584615880e16c432545f1811209942f885690ac62b2c3898c8c8be316c4203894901fa3212044c14b16d2052c0448465968e18c45b840898296099430a846501122d4c1878b5c88cb10042f8871308ca2d8c2b18651066d18560a58b468be3001c2f883cb168e10045458da116c517c60038465168e24e4545872116c513d65768633199911965a382fb1639099601c8c1482af0174062414d937202a40a4864503b102460a48090806716c420185d310b6217488787a121e207d487994c302ae0534019423b8bce515a01cc23b26e600e2101c0cd03e9031e2ae80fe8073052c11d8039018e174c2d781a712f2307c20183e50303186c31d910f21e207d406687a10f7e202c42e889f0c2a0c42066c05d0f4e079a063c5af048a2c8201cc23b26e600e2048c3ad07e607cc0fa817701da074437f8091013a0f3c93a8a8c818b0fb4a7880c503ce00c40c04039829600e45958c1f1876100c2c340898bce13d201cc14b1656310c11d87130f4608ec38985d30112308c2f6885b10ba443c3d08979183e309c2018fdd21e2080c10680cd018e47143e7833716ee00e41cc87f11a7d02262f3876707f6174c2e4874f0e9a1a740698c1f08061f743e7885b07120e640448247171908ee60a814b04762acc59585d30ad2103418d839f0b6209942f64359898a249a11dc14b183e2cac4c68ab28297052c11d8359182a482460f43598476052c2f88c150f62307c1f984110bce4b3455984112206179c23287bd0ad22f1461a8b8d073a0d623dec41122060fcc70b884f06360e7c499479787ea)) (q (ReplayFast.packedGroup 6 0x158c2d8813e825706ac0958010847734e463d41ab8ac616c400881a7081612fc0d541b386360e8c12441ab8ba616c42f6885d0f420fb44a4947d00ba11840624157882601da06ac40307da16c42e9924d1fba0ca4a3e830501da0e240bb9193175901860a380d502ae2c5c0a3806082af055c06a85b1048a0fc42e9801128a618ec5ee415781aa0044a298be5080652942e985b10e423f74a3e8329073203b40bb838923262e0206ac5b101aa0914008945301aa055c0a381aa81ab055c06a85b1028e0044a298b491ae6057438583050d462c2a0aec5d1080a0cda0abc0d50022055ca2985b107da174c2f6885d0f42445c3a08d3305a9055e2d880d50022514c09f8157191d04fe2e985ed10ba1e84a7883ed10b6443c1928011034e100c9268fdd21e20ab402e9109283e04fa0abc01128a6174c2f6885d0f42216c884910f034e26b42058e231bfe507c0ab412ba8a6323206ac0d5028e519c06a85b1028e00442b19453048a2d0206ac5b101aa04ac1f685d30c76091464640d58ac6331a03bc241099d018658f83f101aa18ea020c01100c2010439b83fb00ed04b62ae8563197d01de18d83a302b901060088077036601040a3812b025906ce00881b300ef059c03b85550022157477180fe845f109458a41b3825606cc2d880410ba61f0432841b380ee01040a380110313514c398407780ee01040a38189045e04ac2d885d30bda217488b87a1002229940fc81b3225908be00885b1143e283c50a84fb075a285c6f7819da22e50ec223418980ee16c40208061028e004409683f3075a06242e985ed10ba1e843a18a3f008e052418d93808313051c03b819c825b08bc2e98a1480ef01dc0208147025616c40c485d3025a522c2e985ed10ba445c3d0801124d644b45ec81b38dc20e8c22341899ba22c42095d453002101de02080770ba604ac096840f00220eb41f985e704a610ba0aec121270104b6a458be4825701dc2e985b10bda217488b80410256103c00883ad0ba616c42f6883f10b504aea4593e517b901de0a38077163e1aeca45407780c201040a3801100ee0fcc09583ad06364e046ed8120825700440e7937680ef2d049328b108083018400880410aaa0574095869f031204b420185d30b620f8c37f8077040a1e9c0d9830508422024405910f0f4207d4a6180ed018208ea0aec8db025701042aa8419028e00442d885b3025604b60b38ee28257106411f839904fd01061f180410b6204ac2e9924d04e617b442e87a1222e0e6451784d3144104ae20c814715ee28341cc83830845010646d85d1083201840a38af70b6217b442e8865222e204c21183890f9a240c74586930dc2004418d92b100fe051c096812b018203b414b823b02ba0d740208cf3004a41fca76429781960324589427f8e621914684881a84e7174c2f68865102609cc211831129bd018603083a3002109ce2e985ed10ca204c20183290032504a030c01100c2076c139873707f60482139c01100c207642f38253209a104c0ca85390b65094e9bb8762847f158c581412186364ac411c815c80c30044209831b2562048439b83fb0472057413f86f322ae0c6c00892b1047205749a180271d3a4c1420982d3034e179c03089ed0c9e09343b38f15205622048054121882615540a385e702420fcc94841218bce1da478a902b203e2bdc13985b117423f740908a2c847307842d6422f87de29920a3c41700220c6c0c6861307464ac47b7824d292244a4a498597021605740e88147097a010493d835c844b0d4c16841f990d2296a0d9c56314510046008832501fa06cc2f380050a261d8c28992131b0106ce19280fd0022179c0d985132426000c96c41b38022004c19280fd0bce17c490992d91be200442f3876903660f2c5718dd883671da41e5858083572c443c28b40829b1f0465840d58b9e2c5202ac149008d0046008805511fa217c06a81f929f10356003861480ab004400393bd00a9004626b8010812b13a443140918546040c24e80d5017d016602c82571b3608da00ed33b069e4d9a008c14d09e60c9404a884f002215542ae80ff09ca4cec22b9367206a08bc1a78ff920560074133901e802302540a6904d0ade004419280fd0356090420988b5012247ec9f841ab8022053404a856f109e03fc80f832501fa4f7446b8af6812b179c0a693bd012906763f88a1e829b179c9de87670992149c2518229209a11cc245847f091a410c82a90351e2a1954017814c832746a495d416986122dfa0adcf1f0326425485641459f5e06cc78a41358e1614d2086c2a505e502566ab8762808f0fb42d881e680230c9407e85e7012a042426e84f5008e025400882510682149c19280fd0992115c27992a7206a049400e82251ff1004619280fd09ea011c04a810b04a20d0429384c91be6115c27985c5206a157400e904d1ff208940928011028a148c1a8834d052d025619280fd008e0d0429380918d4609048e882f080cf19ec33e8036808f149427a83410a4e0c9407e841703ba179c02381090216043480f84c909e6019c0fe8fdb033a4a9c2cb858d206a049401381691f5e148c09d8091205606ac0ad87a509ba2074251844e812337cc1928349120a0d341728ff92016094c00e406789ea0d042938525064a03f40238109099213cc80f80551be6042c2e681dd25b2) (q (ReplayFast.packedGroup 6 0x50a02ec55500ba16c42ca405d807231640ae805c831b0e3c7194033820200cc030803916722c740c68b5316ee1e8442e8112831b15745b485b102cb0e3c41b8cde820305942d884030ba617b4432881325ba00e40808bd482cb018401c85eb167100ce0198c8d0ac600cc64680330b6200e40308b470ba617b442e87a1262e313a0a1c71717ed017638b8c5e80670174019814302ca016c5ff4165806601740a1805b1962100c46f860d186a43c40bb8d1f060a24b45d64143828600e40b1c56318c905761f185b1080600e442d885d10ca443c3d0881321e2079c4ab920d02ee05241c4843d027d050e1f185b10806174c29f947d0bda0e240bb885d0f424b840f3413f85422f52089cb5d0e2e2d4a02ec05d00c2044c09dc05b16c5044e01c856316650176030813f00c216c40ae81628067018401c855509ae16c401981130ba617b442e87a100b9044e596805b1681017602e8bdd262e2f2202ecb77008e31dc0ac8c448067135c2d885550226174c20185ed10ca204c96e85550b62174c2f6885d0f423f74201947d00ba216c0d3803907c614fc0f381e90c9604ec018898b016200cc4a28bcb179a1dbc24b87a9124e26ea089c55500c2044c2d88555028503ae42e8865102603aa0b1c5ed0b9e016c5ab415d90ba1e8498b8b628203174c2d8840328fa05dc19b8101060a09944968b9482870f7c2e887c6822700e42d88b0f0ba210140ae81010226471209fc0391671044e18282650d6e51e457d40eb8f424c5c3bb94f703a62c5a074c17303be050a028c4590a424f2c028409d889a31d203ad07f2331018604e818d00ea018466a80e714f21b6c369406180c2063404e81290bca063c934807501d603a42d8870b0ba217bc461885d0f42521409f40e980ea01840c6809d025203ac2d8803901d217940c792690e1615c4272854b08be17440fd80ed29221e541ff81630eae229445491170f021d040d184d10d82131c52240eb80c2063404e820d025101d603a809d0822063466a86db232203fa03ac061013a063401c812903f603ac111857109ca17940c7854b00ea044c99d849d016e241c88a40eb8ae213942f2818f0a96105c075807502160592111c57109ca17940c7854b24d219c40ee87372366126c288420d8bca063c934857109ca152c0ee87370b8e150c552815f00ea02ec1e141d7a90a16c45288a4f019e520c10641d387ce10141119205124906ce25b8a64833b00e452b89f514c506363b9852700c2179c0c694930ece3f6c2be904d0a5614b482180290ce24aea0b2c10f26b904062008164813b0184a4984b9031a04040af810f004a02742be81d2820b07ec0828101021e063c2b882dc82cb0bec19b40db8b8a44a4a4984b9031a06142cc810101b6057c17a8025021e02745ad416394e6293419d8a6c828f29c43608a4a814f17446188c23055101de1c78d0880c301dc0b28cd5014e01840a38162814f05940c78cd500ee01840b185d10b6210140d788c329ca1c2c18580a716f1059603b80610ba20594657855d0c050596a438bfe82c72f74a438c7e80c301dc0308a74828f06bc5df827b17e101de03081470ba2187c2e880390296105c0ce8165031a01dc38581b303ae058c07f41d78ba200e42ab948b0a6a2f320d9ca790a6a294a0cec03919aa293c0c4c70d1791059601c8129149e0d7c5e441638db60fdc9d84147828e10740a541478b5601840c68147080a17442d5803902c606bc46194e50e160c2c0538b7482c700e452b414782b20e3c66f40a7875251d203bc3a715610186459814b0b620fa4894818d082a172c03083a700ee15542f6885d0f42079c0a481d1014e1aba03bc41500ed0186a4c88b3028e01845fd8caf1862190c644406180c227d40a541358ba252441ff83c7031e07ec2d88cdf0a7e05242aa9461026a074a0a3c8b30296016e98b87a100b504d604e84c0825722cc0a54077831a1eb40ec824f013a0c8426140618ba2052ca499499031a10540768c1f08121a543ac88a511521fb45f1829b273e0b8c18a8c93190a323411a8135070d01060b180a303b500e62d88325008200d40b280388083004403080410e9a06241d181b3025616c403b814716e213ec5a9819d10ba53e45b441b3825606cc2d88077028e091458f41b380ee00440a39453168d06ae44a889d221e43d40d5412b80220184a29812a80ef174c2d880770bdd06ae0f9910f03ea08240664189875e0c6c1208df525624e4401281031ab9010602080611282004209fcbe5146a49ac5ec412ba9fe213a06ac1db03a2155492340c5863621f2030c147018a2c7406280d500c2157422240d58ba616c42f6807790b606cc008406180c200441fd873706360e8c209812100ee1f4c9c08540818b051c06a87e3018a10642d8806107f61cdc00885e70ece0c6c1d1841302420d6c74e86f3025609346f889ec8257004418d83a308261f5c1bf40c5828e03540088189028e03542d88061002217442f6885b10ba21243d08b77018a514c5a040c58022051c2e8841307460c6c1fd85e728a61d9c59e874f0b921a7416b824d06fa133c0bb9469168500ce46d840307da16c42e985ed1fba4714a3e885b10ba01743d08461018a0d6401940d58256236c1f085d300c20fec39b8011027e03542aa8a75061a43c40bb80a9074604840eb413f8256) (ReplayFast.packedGroup 6 0xbf2095c0050256052c55e81050b1200e2095c4b70255037606e86a907fa4542095c55d026a16c40954135800a27d4565412b8b9a00142f4885b22121b2409583f715e904ae40a86b7156638e4109922082272294884832c820b0014003807515da235c0028075151604ac08981048257001403a8a8b000a004403a8105157a001403a8acb000a001c03a8aed000a04ac03a8ad5000a16c4003807529f221743d08b77026904ae47986b7025504d64fa8aa2825716c496341138b6238e420785e702e20014003807515da4bd438886610d6e084a082c0050b621ec400392f50812001c03a84850bd2216c884882925fa1d5a050c44b165500d6658938f18bd00160028047006a0a74209820c800b011ca808047006a22cc0898005020a2cb405485e70ec622cc05083a315fa07244be8e5e822700140828047006a22cc2d885e70ec6088c1d18df3039100160828047006a22cc0024105806a22cc5a38105006a22cc23241058bce1d9c02383fd00b60e3c192803511660a742d88b63080a27d466f85c729d62da40a4918b01821174050941c81130fa442e8d6910c901dea808046806b011ca8080770112099446b80350bf2317a044c0770816022420585b1238e029e34a8c1e81130fa40c6407780ee0994053861d0111029e0958b3880ef01dc202822a80ef029c03b8113168e179c3b386cb20be016c6468105123d044e053807725ba202c3d0805b23ca0e3c19285b1022601545b88135198101de03b938703f501de1f485b100ed029e11783ff014e10142048c3b29222c82053c22f008e179c3b3859d0aba149c02d85e70ece08ac200815d014d08be2f38767008e16742c3805b0b62044c2e885ef10b644243ac8c8d0d2a247c0828b2082270e3c96e88091022442442285d10eb2247c09a81128457102460f4223848a2cea106c5d10b62386a002c005167107ee8a48c9a83f30e8c0e441f587be0bfc44b41e98ab22332090c3a302410166016805883af001c31841d387d20a420d1c3950de10676209946c831f0fcc46c4187879e24420afc5b50fed05362eb9468827722cc11e410383be1d1a042c1dd010900ce155803281fb0c9407e4035864a00d203ac1a711f9011e02385d3006616c401c807517aa45d4a40889c80eb040c0198c0c80ab15f422b94f70eee052406080551b12190403a410f8bde21743d091170299014602885d30b6228f42f7885b10ba443c3d08479106e53da028c5b100722c3c58a8b1907d2109409d9366808f00cc0308b1c8067011c01980510b62174c2f7885d0f422ddc45140558afa36249ae84e70e01011e01980510b62043c2e9840b097e52142d885d314f2520c02a9366806700cc087857d0152014420583a7008d05762be904c829b1bbc48e413b91de2172028c0610fba00cc03080a902762dc41fb8c1300c2043c2be8039167200cc5848051042e0e4c1d38fe8827713ec3fc40518456493c9dd8050825b39c482c410f821e2ffc087805b00722f52087c061025a043c09d815d0b6205320aec12d021e29d209dca1b290e2d5a06ace651141011e2d885d301aa07640a481772502011a096c12d027600ca087c563021d04b6096810e82770e9c0ca8800821f00e408185b100c2043c09d85d30bda016c42e91172292331a087c5b11672174c1f685ed10ba445c63993e718c9040e70c8032820309c49b140eb832a44ba068c5d10f2502be0ca87ac80ef17342ae899680bb1a143618499110500ce2d8803301da210402e80d100ee174c01980ed080607d4887880911b602bc01c92dd1465034603b80af0b62174c01980ed080607d48878809296e1f0c3d090f329860f8c2108fdd0aaa00e418282ad071205248ee85f30aa101de2d8806100ee03444088845045d03460758077815e018401c8076815f00cc05785d301da100c0fa85b11fba0f8c2e9830c815f00cc03084d7015e0344589806103462c32068c06109ae00cc05781e91c9607ea057c0610206041c0578b13162a1c5c432881301d502be03080af0b6200e40c780cf00b627d41228b4d169e2d5408780d108ba0092057c039015e461c0ae40eb80c200e43f58b0e81a3061c0af409da23e1adc142403381a2018401981010ba216c407585ef10ba1e840fc819d01390406030803301a204042e988db03a616c431041d38072075c51941018b62174408082972906530a080c5d10b6200e45098101141d062601c8188833b16c43e041658b62040203bc5b102ca286403b8b3082cb521c50e40d1806603445f18c85290e298a075cb11167e521c50a40d1806603ac46d85b101a200e452b819d02ca04a2075c5b100c200e459c85d10bde217443287a1102643cca6181d31639034603080eb11b629c451e80d10c1a292a068c8db0b6200e453a8a57262e05643da80d119bd03ae2d880391672174407585ee83f72c3412e8b2483d32c8c5a586431625068e1878b14831f16c4a6187a1101621743f5815d965e1c5c59841018bde217443288130201050e5878b2f09f62cea080c7a12986074c87940af961e2ddc5974033815e174c01985b117c6135c11d40af80c200cc5a3405d80c22d1a019c03300ba02bc5e285f917ed02be019805d09ae040472580ae820330bc12e8c2680bb00cc08084d700ba2fb42ae8c0500722f540ca892d16fe0e2ca5b8811108a))))) (q (q (q (ReplayFast.packedGroup 6 0x179c90981f8800b1cdc0818226800701cc00285d100aa000ca428bd48007000c02a8269008e00d401984f3000a084408f8051000e2ae2028c2110abe047a023c077006b000c2d78005048a313a001c00518e600d400280030ad22af2001c05500061744002948b17a9000e02a800307ee174401a85b10026084402386a90aba1c448a885ed0f1a03046a240478b62001403a94f91572217406587a106d212fa01ac07700070014001803500aa1cfc0238bd5042253f42af8abe808f06bc6274035800a015463980610b9a16c42f7803510b9000e00280030ba20154a45873f17aa53f46394003800a01843fa885d000631cc01ac7a1008e0014a7e8c4f21d23162001c005008e01843fa885b221216c40098a4f14b21f3c2028d7329fa0e240018946806700140b180510b5e174400285ed10ba1e8496b8033023e011c03e948b179e209454c403380a217440028c65104a04ac02885af0ba217b442e87a10b460fc43be92d7222e44b40028c6509fa528c25386830dca18b40198991189e00d434d92c70d7a20b202ac00514ad01460028163000a004c028807500aa31cc06885b10ba217b442e87a1000a08bc519891b14a90156028805500ea16c42e885ed10ba1e8400285e704663144a7d818880ab16c42e885ed10ba1e840028e8d18c9014602880051579014603b85b1008e00140288055026231ca02ac0470bce53ec64d40518b6217442f6885d0f42216c88480050026014412987cf29c24b1c1c4800280a3217441887a110b600141198c49188a10dc623400580e60012003c5d10aaa001c2e285b108ae043a003c55f15cd001600280550112001c2b4805b0aba084407f805110e608ac5054051842628149428aa0800f001c063400580e602240028013081e01542ae8211045215a42e8821125ea139406e85c90b621cdc2aa801300a207742f285a9093612742f7885d0f4253dc0a4890d0a3e116c0458505024a04640cc8671281d01462e88a0904220374a42805081bb01d400387ab14f100160a580fd020a004c06e85b1080a0cbc00285d102ca2a9a0a5c0fd00aa15a40028aca81fb02242d885d100aa03f4202832f0aba08442d8823b29c903f62ae8129287e075c1f485b10ba24d9c0a4948303cd022602a855d00c1015602a807389ae041202ac0fd00aa01cc044411f802608441fa878b0fe902262d880890b62004c20985d10bda216c42e91090f424e4c3bb8a0b018203240658aa915ae08441118815049a1e22044c5d109f101ce03b8055802603f42e880550b6217b442e87a1272601cc20287cf1ae602248e2838907161c2c35b9471152901ce2d885d10bda21743d09393222e03f48ba8acc80ab01844fa8061096e01cc07e811f04f201843fa885d0f4216c402a8c7c823f01844fa81b281fb174408f80fd0b6217b442e87a12726282413c85d10d4a004c0688ad481fb047c2e8814b0b6217b442e88650f42204c9c9815d01fa08d20aec5b10ba217b442e87a129ee1ddc9c98865102621141f489fb140210143e7920d064e0ab41dd414b823e53f403a814b04f22b520a5c0751411047e00980471b0e011ca7e866e80071c2c35b800281a30fdc08f407380e616c400985d10bda217443287a110260fa49c9877729ee4c5c06080d1048601f43be83331ab21a4c2208aa122fa19e2068c0730b6217442f6885d0f424c5c1f48013008e01dc0a5840501a24714044838b0d6e31e45d7414b80e616c42e885ed10ba1e8498b91172292323a039c5d100e6084403085b10bda21743d0939329ee4c5c03e948b154101ce4fa80728263004c14e8405238a1adc63c887480e717443378073135e05745028ac529162a841fb8013023f0a74609887480e7149c33780130bce011ca7d83f7008e0a748a586a9292e3a54039927b02621c12001c19d049a104c023827707fa0a74001886d023e0b3441d82c88257004455e40fd880a030c3f58a988027174412e80fd00262acc030c047000a0842009c0fd156601dc07e8ab3002604ac11e85cd01fa052c02394fd00c210142d8824f18850186009812b01fa0184521423d81fa08f45254061847a004c07e806129fa1a9c0a5406180c22a5c0d78aaa847b16c408d85d101fa004c0a585ef10ba1e8411f823c81fb03f42e8825d802625c40a540fd81fa174436488ab108a16c42f74243a62e2ba207ec409008e00142c840138026001412180fd04ca360c53f40fd848603f459c825d0812090c05089471d22229212ec243002600145454243848609942e989710486004c0028ab28487004c07e82430bf21d4c62f42438bf2001456f401380260d5450e80138472004c20588d70422011c55986ad185d004e13982391b6e1f24455827104f603cc009824304ba0454428856f1f0509ce11c8db70f9222ac203941e8487090c0234271867e08e212ec56915bd08e652585f914e1089e1fc83a30472048418d93052562089a129ca5921d2316a127c0890bdd09261848b1c847f43a4613423d87d2305a11dca0906122a9a009c5ab1961001e0038013008d08d6023948b153508ce3ec8a5e845f00e462f948717a908ae0238aa9290e2b82111c29d07ea45f41ea86a08427016c57441f182fa317c5ca81f126da06fa106c29b046507ee03581a483930fa48da418d872a0b9a0aec4e10aba114209ac679029e) (ReplayFast.packedGroup 6 0x136c52b4003800649da011c0030045003e001800e80af000c02b42038006271a0fac003278d07c600187e483cf000c9a341d780062a220d9c00313cd06be0018a7a833b000c6674199800615aa0c9c00315c906260018b66830b000c66441818006332a0b6c00316d905ae0018ac882cb000c64b416380062aea0aec00318c5052e0018c4c828b000c638413f80062bc209ec00315e504d60018c0a8267000c58d413180063022097c003152104ae0018b92824b000c5be411f80062c1a08cc003173d045e0018bb6821f000c5d2410b80062ed2083c003197504160018cb881bf000c61f40db800632aa06cc003198503460018b6e816b000c637840b01b22af406885bf016a15ec2ff859718be36543e187a1020a052428e8107000631bc5bb8d5918b231cc25a8ce681a3319406880df1829034606d8c6b01a2036455e8db70f861e84435810797aa0fd49d840df98ca036c63580d10b6e102ca088bd528f6037c3da40db800631bc06c8abd023617842ba80db0bfe11bc2e08c7318b2032c21c8c152822039c35889831e9503662058c5f1b2a1f0c3d08831020a05240a88c65020e036400184e518de15b42f0875d19ce1a4c4868449096231642dd84aa820f317c63585610e2207c4a94930b182904160018c6f25ae4c4c6398c590eba16745ea83ed117d037e8878d9518bd036e0018c6f0eba03660018c7318de036463286b522764f9437492ab157a22540a485752212412445087230976120482840d98816177c23188a50f8622840f9870b11f103460018c6f0eba458c63940b580ca13cc0d380b51672034436d80ab0006176463789910eba31cc1f885bd08161c44a0f8d2d114a22ac3d087c90301034600180b5167231bc2bd85bf09e6069c4c885e109ca0344627875d18e60fc42de85df081624745c387c30f6a080c0f940d1816a2ce420c80aa816b000c9fd8c6e815701946278a570bbe02ac1c48399172a0f8c7248c151ac62f549cd880911a102ae2ef8c4f14ae0d840558c1506160c245ca8d6317a902ae00185df189e100c63784231012443c88481f3286e50bc0bb870b18d6021c6328065189e102c2ef8a5707c616dc7248df9182a2f546b18b9507320c2c3318c5e80e316dc72140658006136c63740599c56224a029c57f03b100ae2fe8492802331e40088059000602ac355805700a6322c63c82410022041406883f5077e094414e82c1016a0a1c015821501b20b6426e91d10ae61d840de88b7209900ae20980db00561d84032402b80e2064c0d291fb09b61da401540db821604f2015c071034a47ec08d90551f5e3c5480f905b0056410a032c2d300ca0b6426e857320aa3ebc82688671e2902d62098f6f06fe11ac3b091d10a4e410c908900a815731e41208011020a03441fa83bf053a450c20980b5091e0b2c1448f6f06fe1d8406f405398f20904008810501a20efc14e91430826014c05a82cb05123dbc1bf80ab0e05014e6458c79002203441208105020e0fd414e914305a61aac0b591fb0266136c06d87690582415478a900b20b6189402941078212042c12d84dc820b088405280da81bf02ac00180570e06051481540db81b60b2a06cc66b09de019438d40aba2d606549674059a6a20b2a008c003191631e412082d301560fd41fc82c5057e02dc149828f0752015c00880d90ec245ac833805902de1c0c10a91d10ade037678a882b20990166928906320b6402c78a8ff90c5a0162008c003191631e405583f507f20afc12080b7051e00441d4805707120f7406080dc80230044915804500920ea48b4876101be04d443886b51f7d037e2bc852122d61c0205bc0b7025e48fa06ec0dd01be1e8407ec80b0661037e15d825281bb10144aa40ab98f2322c120829d08260374083820f01560c841ed916925b634ba06ec0b71caa3174915923f0372088406dd2db0c720a4a068c29d1efa4542063c7f31b2902d631c92da81271ce439d803680ef000c14c4073a18243ec0fa405d8bae10142de850909f6443c8848e231bfe228488f87150a62201405a84c500b90146001805100e6003c6348c99199501ce0288077080a31ac1c789f909b232a2028c003018e003c03b8763012603444598003071e024c00780db00e601441d482f881b7000c0c282f91c510346001800f055631c4202808f1256318c06d8c568127000c0078093000610146388323283d031e9fd807713ea1014388941f115622b43e488131672175c20282ab1a5a48340f9846901da05dc09f892d182902262818443005101de03b80890116000c20280c723ca332a063c00307be10142eb81e901264e2466288b3188223ec0c28bb68127000c2028711071e4e242c28b6e8117000c637408980ee02243b08c7318d616f4047943d18ca22942bd85bf27aa165c48e408980ee022420289f523ca301a044c38f27f627d45b48cb5088217e44048ef3187501de00184db001d01d603a8b330dd22cea03ac6eb01bd017e03a805f19ee431c39390ea80eb1b8442a8cf721c21cb4864407380061ad40494061800605b202dc05b175e1bac5c8405b8dd21bb45cb405581ea3e2a028c00327ed011e00181168073000c25240358bc61a1a008c769002100ce00189dc80271b0465e40118006045c5304007890e222444591090ffa51043ab4003800600e4008801328a6)) (q (ReplayFast.packedGroup 6 0x42aa092d3bd082648841df837f05d60fd4120893f07ee079c3588e1d024a4a84248812c824b24fc0f38e1d033602a4092419ba14e43141359080824b0e7402b410f822e049427d810e8333194c0269118831b053c045417b87560d5a090c50103310406007861881fb1d7c41340fba276326a06dc1bd01b606a40da8fce81b73c2c0d68efe815f004463d840d220200160088c7b000a015c06d80fb02ee4ad45a9817d1952178420680af195a170c3ae813928ba190407e856d09e21c1429e84670daa1b642a9838712c60e0207ec0db002231ec07d8177000a015c95a8b5302fa32a40578cad0bc211ba057c0af011503ee045801118f6036c07e875d01f503f6045800500ae036c07e8b530816053c1f48e230f861e846518ca527a632a41ca940a81fb022c06d801118f6394c07dccad015f00146b68056802303ec65680db015e17840028057073610141988d7710123294884856d00222d4c07e94370b060cbc66f8347011503f606d870b0342021a07dc0af000a015c06d913b194a118c07e40af9952001470680568023001402b8e0d06623a1c654400581b600440028c7b02f6022c9fd83a316a602bc656873706260fec07d8ca90aea2e0c0908c9f0bf2309a057c01118f6036c9fd8b53080605ec04583a3000a1cf43b08101205603ec1cc8ca9174e15d4057401181b605ec04593fb28be2d4c2d28cac800b00bc0cd8ca918f605ec04583e3080a175ca0f8711115a063440983990186239c5d38bed184e0014008419b805e036c63d81a302f6022c1f185df1c92065418d83a3184e4ccc43e870b174e0e640c6417b864a036c0bd8c7b28be32b49fd8b53011626fc4ea815482f7022c0bd80db0336068e9fd8b528337066c1c7802f07be100c20d8809221e365464f419b805e0c0c1858c27174e0f7c06d87eb101244249fd809d16a505ee26d80da8203059c19280db0af616fc1f181a713fe213c9ea8b53035632b207dc4db001e0364047819c819b0fe41614031801e0672017c0fb0bae06bc0178a1d006229f42938e5314c610140668a750b86178c2db83e303d215640bd91250e22507c70683190116512c4538a09092a1b848c083d10a6e05dc0fe84171496238c47d94b1145903ee0178a1d293229e2066c1af005e28740188a7d019a03ec531817b0336101420f88092212507c0808a78833706bc0178a1d006229f406680fb07c6298a0bdc02f143a06bc1cd817a831b10140cd4101835e00bc50e803114fa4fec50480cd01f6298c0d080870e1629c419885db299103ee2f1846e819b06bc2bd8a09005e28740188a7d0ada394c07d8a62806303340188a63035e00bc50e810114ea44ec0bdd3fb141104060d7802f143a27fc9e98a0901f7383453c40cd8062023639e876080634ef404586eb006228241ca802f143a526453c8561111900c60d7802f27f62872017c02f006229f2017c0cd035e00bca2f8a08806316f407d8a79011a00c207dc02f141206bc06680310bc202c42ba8a7d2292225420683a7032a2e0c88481d904562282066c02f141200c40d78a6307be177c1c789f50cea16142658a7902ee1c2c53a85e124d101662b0818c805f00c40178d6d14f900be01880cd14c6016453a856702a61bb41c6840307be177c3f5940d1b56202c40682b30f661c3c0bd87fd0efe00bc19e81a30c6e040202cc1af01f629e42f080cd14c600c4272856d00b103ee0668a63121200c2066c0cd14f200c41ca840b029e502a066c031035e1d7406693d314e903361ca83e9035e178409c875d0b86517432083f7064a13cc4db93690e0a525c0bb807909d615cc2a640b18bc215d423740318476102c2ef808b035e233c1f180cd145a0e6422085850cea2024385871102ee443c8848a791bfe021c53a8da10b6e2824a758cdf0fa600c405880fb1495033611c8a3d01160c6c0668a7d07c60e842c58d1d09fe292c37d8149050647fc53a42398116091411c8a2c848b0f8c045840b0bbe06bc1cc83051a2216144f88675224a202c385817714f21e840438a75028e328c2998a088473162c11c423b81164ef453141f38b86368a066c0cd0b4a298a066c40307e20934122842110161e84404910f0b7a233c1278a790bb21e3c11d81f31bba0332127c3f10842202c0d784631bba29d2126c40323c909162de83f1011609143d091170b464b5c896874101820ad40a486e10d2628f49978d5314960bfc516424581161f0c201880b08820e2412281f302ee2294131875714961c2c99942458bba29c2121ce3902121044007875f02e2356c218423f801e1d7a11ed49100a106ae2de84f30b2e172c28f81ab287508ee2018ea4846b003c35887650467079c82d422f8b7e109a115c70b007e09dc8e040c587420312114cfa31e12089e76b92b6836f3cdc7b181b71ed904767878f4b023a3e1a111c70916a508867318ce7035d08561e9800106ad084e1cd8164842305b40ce81b302aa022a0dfc0df23aa04120ccd2df109a0662055d0450a5640e2045c08b01562ce40328c73041e394c62740b5834e49c2032c20f189e0844635808b01562ce495a817707e202d455e8561042631640328a5709f615145ea87b90a8e035c0df8b9484271354045420f816a2af410782118156526459c40b5811602ac9fd8b38815702d4055420f9c1a31aa05ac08b016a) (q (ReplayFast.packedGroup 6 0x1c2c0ae415f815200ba0aec4770a9d04c65d08131005d02ae0558fd08267156409941598d2608820aac3f302f5054e1df8186828b0f1410a400f83e6003a09fc5bd123904f60498a8e802b024c0ba4009802a002209dc00d0e0504de4718f951f263dd209ac6db0252517407f4047808e00ba044c089119103e626a80b681ef03e42d440f381e603dc57c40f381e603d45c241338ef6057c37485b5076a210ca0d413186160c0460f412b80d6470c0d24125a5b21e4208fc39d07362e82007c00f0071001e1ca85610e22175c003411981962d82089cc5d057104363ae800482170e84334410786121eda082c711025104064fa8313041d03f67df8fc10e3a3ef206fc5df0816443c8848e230eae50bc0bb870b010e04a2008c0cb0021036614b86bf142d034606580c917d10186254806080ef01dc1cb8391029501de08c838d025501ce295903e80cb1284346810c80c3096410c82b70fa221e44b0403980ee00ba019c3f30da100c6068808a803b02f41ed4005803a022c019816d000a0594018802f066a0412018c031006605b40028165080600748f2808a800b00740458005006200cc0b68061026a4522002c02f006605b409280df006605b400e808b00724e6c98582030f6a042c1fb93170a2a0e4c06c80050b8e0194098829d10e901961558307042e51148384033882a00e40b88033082a007403281650062022c6e1823d027d019600e80310116041ca4c810101be000c61281310812044c3ac401d80ee00bc9de816500620c6c01c80fd02da100c00e807300ca04fc2ef8e231bfe22843ac81770e1614cc9a580df077a0b6c44c8dc481fb01dc017813b003a04fa032c077005e00c4452910900c9007603b802f001e0072039c077005e00c43e1910f00cb226428483f9026101461ca808a806700cc01740398072019409f805101fa0592032c051007205941d183a9011600cc085802f1166041403980de80a300e40b281b302da01940178031023e04fc1d1808b00a2149c0aa411f80720594032802f00620f94007816d071234a400e821080cb00cc01cc39f074e0e94045813f021600e401780470406020c09980d9029e0194180830701be04c408f829d0e8a1f12032cf07044e3e8201cc00f00c900760ce806502ca0f9401c802f0ed2084c81580fd02da100c694895728ca061440480d9003a443c11a8ef3037d03f6a4c8e0d030901960ce813701fa019209bcd6d033904d644a910f037d04ce01780770116054c0178077011604cc09f856715ba4e743d74133805e01dc0458393026a10243b3802f00ee022c1f4820b1b624c5c36d83b90f6a33542068132826b1d9c017807701160e4c06f840f07d2082c6d893170db60ee41db87b519aa04ce1d3831f02d904962fc8104823f1d7400783f7229602bc08f8693005e01dc04585bb0a2a032c3dd8833095e041208fc00f005e01dc04581a70ea2171c0a7816f19ba036208bc497095902fe151949f017e0bb48b4916b0d0104263048ede820f136c03040d58c2249ea068c6eb023d018612193bd001e0184293821080c301849de800f0ebe38fc09f80d10b7a05b404586f7030903461c4823f0865018600780d5022e0e9412080610e16103c6099299078205dc36388e101da45cc06840d5a77a003c0a280610e16103c06a83c107ea04d410b8125020e176c669837102120bb417780d101da1adc205875b1bfd049606a83f504a2003c9de814500c24ed49dd930f04be0dec1b881d1027a0e4444840d584a2003c9de814500c2103c983842b027a0dc41b98367029e38e406880d50002049412f8d0f23c64c3a092c63f25350356128814507d21c2c8f7866525de4e9409a8e9301aa078a030c4db001e01840ce411f8dda331a048c14f02a2319a030c06101224ef41d2873d0ebe047c39e812503ea3fe2092d447278608ca08fc73d1839024639e8061074e4ef40b786b50122047c09281f1026604dc0ae4133a77a1cf40f886b5074e05bc0a88fbe8213104c084906906de2382092c091277a04940994137829e3efa099c73d27550496048873d277a504426c86b10dd6260c82d411f81224ef403083a700ae136439e86b502de07c40b193ef032502460308429277a1cf435a83a702de16f41c4841305a6046c04586eb22ea226c44e87ff21ea02440e988ff02b207ac18a8fb51b3e36741ed88dd05620a743628aa681231b3c5734061812248841e093db01da104c1df838102ee23a41fb915b0496043c03084db022e034409a85df081607dc3e187c90ffa22ac1c988a1285e06040ca813d029e1c7c6d5406189b6024491083c111d2104c1df838127b603b408783dd22b6092c9de81770dd6452444a889b221e1ffc0fb811f00c204cc1c994550672053c1db81d7271206540c4410fa77a022a048c413277a48841df83f706fe0e0412082eb021e024426c8125050204dc09f818b00ca05120c5c39106c504de08b812b1ada04ba092c1ff04ee062c09b410fa77a104c91083bf06fe0bac1fa8241127e0fdc1ee86b70d62043c09281a925e6066a0d4c6b724420efc1fb83f50826043c9eb838102ee495c111412588260dfc1208125034702bc5bf8699177104969eb841306fe09040578bb90b722c22087c41324420efc1bf824107ea0fdc092810e8337066c0d1907504ea421a0d1c26f04ce) (ReplayFast.packedGroup 6 0x39a473385291ced008e00287370b36164c2ff84d5008e01ec03f80230a76208c103407b800a011c2cd85930bfe135401f807b01b23aec06c8e6d0e72166c1e6873707a6168439687271daa3b64813807c81b30f3439b83d310460a2c4cc807d86fa06540e1814501a901ee29d8cfd1a063402023c0050b36164c2ff8477007e0764235828b1d7601ec736403f8e6e008a01ed067107100b6430802d000a166c2c98e410bfd00b6002859b0b42164c43085ff005a120c01e84db00021cdc01f8ed7008e00cc3b04047869e146c3f3403f87561d82016c005007a218426a8057007e35e41928ddb19c224bc02381b1069e369c6f5802d04ae0dbc6e3402d925e18d4016821b0faa207c93f8dd309021ca46ef403d800a218426a805709b601f401e803f1af2044c6708d230246372a01fcddb036a338201ec00510c2135402b84db00020f5c23b8483007e38c406c894b058e001439b85a10b36164c2ff84d526a2123c23b805709b600041eb83cd18ba03e401e8ecf0c1e41cc08186db025603ac5b180a10ab63b02081c549248a152a06cc7370d62378c4c1814f1af100fe00280570b36164c2ff800107ae0f641e687370b42044c0b792b7007e1a2400d814100320b3c0e686db01d603641118d4080fb001443084db09aa164c2d081030c8e35e428f807c820700041eb83d90b36164c39b85a1022605bc34482cf1cc6378a075c17d1b4d01562069105260d014e0e1803880970a3c14a804b28d5001e57d8b0b07d61bac00340478696373a00cc4ed1161000e001801900461d842bb819500a6057405692732531008e1d3876080331d7c001c5770032136c71f81950f5a008c36580028033011c2bb8195003211d4458858f28110066365804727f604542bb85e1032a08bc0b2801903b203ac1b883a302b60a3435a805b14462e1402a8af881ef07840ef802481e315d400240d3a5fe263c1e487610d22034a067ca6d019e28fa077c5d7080a43f4a1b401d803a03da05ec5fd0009000e00190b0801f1b8400740b9a1c6432c8448f2d21ba0714876401d803a16a205ac00509aa015a042cc8b053a1aa41fe8103037101de61984208073123436e40278172009c1858039017a03bc03b8c9b0b8602141fe811680ef1a4c0778027061602f40ee8c9b0e6e1aa496c80af011614543dd81711909009e03b8039004e02f405a80b901e22e8c44287bf113e047c09283f90235049614e841503ba0f6ca0c8d2e823f0c6c08dd38f171d03c60ee87370b8602141fe92d9171e4c5c3dd883301e2045e0a9875081e30a740ee873725b221d45cc869302322e6a077c027227601da05ac0770ef2009a03bc0bb02d100e605d8039025e0c2c0b54039823600e401384f3017601dc1d980b4804f02ec08d81250616009c01c816b00ee052c0418174804f02ac05d8169293202f408f80b9024a020c18580bb023604a40bc85d5134a009c2de85790b7e1cf42f1841503ba135405780cb24d6125c3da87bb100a1e7c41984df024e045c34480ed089234bc10092e925b21c0a013c5bd0baa009c26a80af019649ac24b87b50f7620143cf883309c6049c08c811701e203bc34b868f08a505e61858c84823f047c05c4175876605d208fc1250616326c05e829d024a02ec0ee811b0e6e0ff496c8169120a047c045808302eb053c1144125974205d405e80bb03ba02e40b480ab17720a7439b87c5024a1aa42028e51015d05d605d8169023605d40bc417b8b7e197488c417588762e820b8c833023105a6549830b1595058e5a3830b1611057e64280f5168d04de1858bab01ea2c22098c0291c9a1c9c3929044822315fc0024105822a4fb2079cf0b02463d1a05ec11b0cb204c205dd3fb000902e605c830b060e2f8a05cc169174102ae646830b17590266056801080eb3b0c452407387da083201ac3a11c5d00461d38010803f08bc241859725d100664299408802302a40518005038e0e2400f85e1002200d48ec80190262029c80c4019a10603b403f802f0cb23ab2008c01f000a073c0e5815f091e02a426a84830712069c03f801101822d1c20280190222285a00cc0191ca22bfa00cc01906161e0a008c52709aa03cc0088a1501962cf2008c4d5002200ba00fc0a9003e0414014401f800a4fec23b801e80c307840ef8204803f02a4094815f000a071c0e783a30906018400f822f0bfe170c039401f891e0db41d181c701520dc4051815f0396165c3cc91d102120814118801f022a02e4177406186da0e8c0e781c7091e02a409480ab06e202640af8005039617dc2fd91d100ea122423e84350c4e08147e1801f244e02ec030852b2002096458440619faa3ce47e28fcb00c23f4a05dd02d1e8a3ffc81d80612079007e6fd801e80eb0e8c054812902be071c0e780bb00e701d435a807281770db41b383a306e202a409480a3091e057c0848231017651348fd82f1003f284400f8f7a81771cdc054848f038e073c0e58799040a07842d480bb017a0bdc485801f026d01ce82480731fad03ce7988f471e9204847a1401f803e47bc0798a2282bf05c4054815f02c604a20b8c0a902be00bc09480e50e1634b407a8c8482c70e24759415f800a071c0e7838902be135403f816318f632140b6c0cb01ea049c3cd879d221e1e8406341658bc2492c23b90c282c7110440491091142)))) (q (q (ReplayFast.packedGroup 6 0xa6075805b07c600ec0148125025203bc2cd802f13ea00f4045824903f221da02dc0ef168e00ee075805b024a04a4077803b1bfe1f24455805d287a307a02ec0eb024a03bc02d803b1bfe1f2445592970251016e075802f01d60494094802901de017402d930080bb03ac0928029025201740478071020232c202ec0eb024a04a420582d300520444077858d0b2e01dc0478cb1197a04fc02e87c310162fdc6b281851ac604da047c0eb024a36cc094407781d604940949301011e03d465e402981d6034407580d3024a04a438880ef005247445a3807701c3058c1248c7910ed034609281291b9a02d204fc0eb013e00ba064c4e70a1a1c6c3328492817f0434427403587f61cdc01a8d5e801f3894283800f011502e60758ed703f502c68d585a8815b442420285db0eb2082435c406f81d603e4272806e804b029404d80248153000c05a4045808a53cc070409989d205ea030c129027203fa02fc3f107c6326a02dc00302bd01560c680b4809b04e4058404b82de016c3398faa80833f1c0d89012807f03bc0bf4011a09a410c2958fda800704440014005a77e4f04469801080070014054802f01b2000a008c71b00bd000e0018005015254040734003807e00142478003019602ba001c04b0082000c0028011086604347b080d50261012e00280ad009601340028011086604349de86b51ec24a6c4948054809b000c00280a9002210cc36d810d2a02026406883f10266200c0a4817700c1012e0028011086602b40869307277a0fd435a930f0d62123c326403f890600161d3843300ce012c1d381db277a01340ec814102e6146428680f90322009498383f519b60f1467780eb1c3202ec206803f0a2e1a2407391ab08da02fc365810502b20012025c04b0926000c92183a7253211ac02a407b8c2e181a025c07b0b2e0574075800301fe012c072407b881a02ec1d380eb03b20644983843319de0f141fa80d901ce01ec03385a9005e04148d58065817e0192025c66500060e9c98381db03b20fd41bd804b021219fa002c0050171012e9de804a816300c445c4005823a051a001c0c90162000c0ca800480230ec400840c9874e0322069c0eb005d0326078819503b1010608d80c9075a01041f981671282346ca8080c8819f234c09e86b08193059c08d831307461d8400f912a81470f242164099819e032406780cb17dd008e1e2802280e301c4a174077880a0f8c03b40798b7a16ec65040638df605240a7406182220752029c04700f10056023918a800b120c029809900c2028c00a845f01e204940b2800502fa075403d82050b3e1684151827d01d100ee157802e802b02b40518477091e005481c81a70a4e03c40088483038600ec3979036807742d485b90b902423eda00ac0f1091e11dc00881d5002a4dec01d90b7031642e201dc1890326435200ac0f1091e11dc008907d090600540c78477002200ec069909704b2425c32b8fdf0c46018a0c7c0f108ee0014102817d0b4205942a7801103aa0364247806100a649cc1518375031e19343a486b11b0e1d820c7c35325f5034e078847701a6063c397909a831f03c40b28477000a08140be85a10a9e00440ea848300c2014c9398379054606240c7837481a709bc31180f108ee195c3978fe100c7480c3ef403b8c4603c423b800500220754241848f00a6434c7f180d303324274031803b266e08dc32d82d31ee6436201dc03b0fb646bc10d832502e5066623b8011091e42e407890d502ca0014102817d0b42153c0ea848300c2014c939837905460dd439690db031f089497d40d388ee004424790b904ce42a200ac0f108ee0014102817d09d616842a78483091e01840298011031e005486990d521723f8c31b803b01a64274939837905464b0c0c9c72d21b5034e12a806301a64cdc11b865b05a61b2c86c40d38fb646bc10d934f064a1c1486d4015832603c40b28477000a08140be84eb0b42167c2c7854f024a120c030805300221c6400a82a70332062494192c30e0a034c20986ca833318ac85a90b71fbe425c01d82590fbe1ca43ed90bb235e4e54382419381e211dc002820502fa13ac2d0854f09060184029801124e60de415192c30312062c85b41898e5e06220c7c0f108ee123c008907c80a7049407884e500a605ea0c5c7292175062639590d6830f03245f1418587c630b201fc03f03c24532063c119105e20d488787bf018d0066272817a800b0064002416582ca001200fc01f00090606a89800482fb22c4002417ba5d200120bcc17b0009037e06f800482eb066400241719ca60012058c0b1000905ae1178004805700ac00241698a7a00120aec46f0009021e043800482b70d0c00241538ca600120a7d1190009052e95a8004827304e4002412fa8b60012096ccfb000904ae6738004824f492c00241258bc20012091c5f50009047e2b68004823715ec00241178af20012081c573000903e62df800481df178c00240eb89b6001206cc4d5000901f62ff800480f717ec00240678bee0012023c5c3000900fe2e08004807b1c44077402d91aa0012011c0050b3616842c988610bfe136c26a80010e760f5c39c8737005a1d84011848f00ce25d423a803f03b2076c0a0818f032a419c01e86db122e04b40b9847b008e011403d82cf034501ee1368261123224544ce8920808f) (q (ReplayFast.packedGroup 6 0x4c0108cc717fe16f408f4021873616dc74687bf113e169c08f8c0c802f003c00a80fb1919004e0078015034e004c04586b502de00c402a8dc3198e159c1058fbb020604a2009c39b0556004c007805f002a005c0108cc7015616f4211880910161e8488b80cb1bd2485c37186e7015a32c2010ce8d0ace05443df8121113e169c5dc4017801e00543bc810b198d004e007805f002a1ebc2a387a1101a328c1988c8c801f00540108c8d001e1ebc3d08012801f00840078015191a05442b385b702422e8400b88a70f72079469580c1011645e464290c1183d005e0018021002a32340a8856702422e840078b470b6e210c00b80cd0252087c0ee83fd082a0c6c0d088b5006a3ac449140178006210c3ff8015004232340a88567001e0aac028808b038206ec1f48db104161bb415e8081062e0cf40c1933d02cd003e00a800f07361de45ff811f0b76062a007c003002a2d1c646818717c6159c1f6800f005e344c4db807f02ee015c0a08103007e069c0af8017008a3d6a02bc015191a05442b381e50f72151c0908ba10f6a442441092970116031460f402f802a32340a88567030e07943dc854702422e843da88490fd244242db838900a20c6c0178129029a4a5c0bb887d183d00be0018b47082a2f8c3f78aa5034209040768c1f02be102416f8072801f005464681510ace061c0f287b9108616dc00784e102520364081808f1ee1005600a80218736036405784050239005608b80d9015e321424b8021002a1ed48c78003168e0684552818101da117c1c240218006008406c80af190a125c2dd8117168e04a42b085d5005e014404581310f0e1ed40bb918f111e03b4266852f100900be64281290baa02bc24b884f005e326a010c0d90006045c5a380af0b76024402b81410ac2175c388802100a2022c09880590f761ee40bb877f111e1ccc0768677024a3212010c08d193602bc70b86fb07f61a4c010814901c61eec4198119190900860018117168e07742908459082a0c6c0104057800652645a3401581ce04c40718c9b00c6022a001c095000601e400a8c8d01b2045c05780710122015a00ac01500ce004e069818a80070254086801500060364057816d00b6020c04e801318864c2c5dc409d8006036405783f10816049a04ac1ed01b202540ae80af01223d4a04ac003012a3e3a03cc07900050056001801500f3100c1f181270315005605480b50222005406c80af00e3000c0638693092e17740388c8d005e326c70b808b081605fa038c0910b76000c24b85dd00ce038c28084f70655005605a80a901b20052033c0030f6a443c08d40158222000c0578091018e015c349840b024e0f7400a805e80af000c04a81ed00ae05747a3405b800602542ee813d280e0ed441e87cb01b9015e05e8f828007000c65e805717ee13ec0c540038006016c086816a8007016c02b8003021a036404793b31ea5000e02d800300ae32c4038806701a101c654f913b17f1019e3df889f197a0fc49f38cb080b7015c06c8c8500e202ba02bc0d9013a015c02d841908060f8c1cd811d1b42107c64e80df1011016e03c81ed0bbe04dc3658067021a417c06c810d013a015c3cb8c2f027e016a033c0a700cd04de03c8169190901e606c809d00ae01e46428137081e0a7414f8ba90f6a144c6958c60826f32f40578173185d02760aa83e3031604243da87a12212202c09b80b3013a2eaa0c5c0d9015d04de09b8c2e82ab000c64240eb843e055203ec09f00f9038624f807c805f16ec04880e70f6a1eec3df88051066227c26f84ad225a1124370802e81a734f4069406f81c2034a008c01100dd01860758060808b03ac022410581a603ac0824187830e034a063c0c701a505b60b680d2822703ac08940f381e6034a01cc011007102ae05580d282c7058c0694027804e034a0c4c0eb220d037e07580de803b004400e413581d604d2039c07301a5046608c80d282d700440b5417f8392034a0bec29701a5030e06180d282e710e40694167843a034a0b2c0eb05c1057e0cf80d2816702cc069415d81d621620acc0110e69053e07592f8828f21dc069414181d61b6a094c0eb025103fe07580fe827f1dac069413d9096034a09bc50b01a504ce008815c826314540694127a36a034a092ce2d01a5048e075866c82432b74069411f9a12034a08ece5101a5046e73780d2822b197c0694109a1d2034a083c0eb298104060758ed681eb03ac9e740f181d648fa077c01125e103a6075927c81cf49ac06940e3a626034a06ecd9501a5034643580d28197151406940b18022049a04ac0f501a5024606580d2811f03ac07340818102034a041c08301a501f600885a880f7004403e407781d600448bb80b080e3034c2018071020e2fda038c0d307c6100c8da406781d6034c08a86cb0eea3e22024c01101d6012425980e280bb03e454e405b85a64fa201ec117012900ee02381ee8033047c00c402f81f2146a014c01101f201ec28793c4803f007c1928d6d01221ad4001816f19b9007e6b68cc6802303ac0148125002203fc1fb840d0db610c2008c03d002200ec0758029074a019c4138123000600bc76b92b7003d00be0178028807b22ec01d4011807622ec0918067005202a400880db0006209c0b740118246019c23b80108077019c2198028805f048c03380dd0151) (ReplayFast.packedGroup 5 0xc0048b63001e002c1d2800302a2159c00380051f4e3bec041810315f6082c582400b80062d8c0a880071f45002600793bd00a1001e00793bd034e05bc00380d90046139407c807d000e069c0b7802309ca03e4004800b001e001406c811300ee04142078064800f000c00881410ac2003c005810d0292001400d80d7000e020c00681171e15006e00d80110282158400281a7031200740798041000a3c8200ec0bd0021006e00581a70275002e0078011021a00140d381dd029600640b78703022e03640058023005205d402e814101ca11ac0644019a77a003a008c011034e05ac0b74011904e003a006c1a702dd001600180190036000c08b848f001a004400780190906054c1d280610ac2036409c80d7277a00141118143072a42fa008c00f001a00640d38101003a045c00880b9003e4adc00e800d0911007e4d1898f00da041a00ec0030032006e5b1800f001a04e400e400d834e0034081801b020200443f381a7001a040c00d8011004e0084007801f231a1924019401f801a040c018401b800600840068103004e1b5400c800f075600bc00f86fd004a006c0b0831d007a03c407586b10059009627280f90136029407b80250e3200dc04980e0803f000c00f802f8006003c01083f3001a040c0138019017e043401d8b63087e159c05090e6804300340818027001e069c010801109ca120c052817b034e1c0c01c400d804e00bc06a800d022e00c6099800e805f000c0068117001e009c20686d50032069c05f831b0dfa0e7c959898f03f602e467f801b03be13a404c803d01d605140678049005b05f411181b6801b003c01386d500420034959898e801b003c013802107e6103436a8019034e07ec006806b06ee33fc1b9801b03be051451b8e61021a028a010d4970041009e00c800f034e009c206802d005e07ec05c8cff03be0c841d2837f048e013c0198be10d6900be016800f11821ad4023810d016100b6013802d022e03e423b80b101120502016c1170032069c0fd8cff09060262013c02708ee056a013c00f081a009c88086b4804f040c007812b021a190423b802d0dae209c38240218d6a4da41fb810d00a5007e00c8b63003b000c00c913b16e10066007814b003a0c940d38021014a1c0c1ca812d02e2036405b801f015e045c00c80ff0ac20e940488f5e804303640078171003a069c096806902ca010c20880ef01ea052c0918395064a007c057811708ee006424780ff0ac20244314836f1ebd0076087800e803300640bc847102b5005e27280f9002e021c1b583650039005e1b68367003900568f58b5c8027000c0138162801f005400780170736))) (q (ReplayFast.packedGroup 3 0x8c1b2800b03ba04b40cb801080170364002800700020024007811711ee036c1b280f9004601ec1fa840d013e0f6c07481150ac2005c0a04009800203e4007840d000e00140978009022e01ec06d842900460dcc06c809f0d62005c07281348013001c002811711ed00060078007000a000447b80bd08650006000800f001205c400c86b529321034077814b000a069c1d2836f06e6002c35a8007000a069c8d1822d276a1814006805501f900368cb802a80030064007800902e210340a58197025a07741fa80d708560dbc1b2800d000200461ed8807029e0562006c6b5001e00140d3800b809a012a004c00f277a) (q (ReplayFast.packedGroup 2 0x101400180090d6e002c40491090029002e002800300de0612004c00100060024059840501861fac3aa88a50f4202d45848b1d01160ebc10f818507c6032c03a8147015e2dc404b8084801310149578808800f0014001838f0026051c0ab808a800b02a4000c007000a003c206800100120fd408b88f701b6) (ReplayFast.packedGroup 1 0x202ec0028003168e0014004871102520004202800b07c6110400384208017036440587a1021202ba000c001016900260018005168e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35424 : (runProg 6 (evenMask 217) (s35424,get4 s35424 0) p35424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h63 h64 h78 h80 h88 h91 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R (R Z7416 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z776,Z4740,Z776,Z776⟩,⟨(R u29 Z1555 29),Z5492,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z6366,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z146,Z3823,Z7517,Z146⟩,⟨Z1023,Z4924,Z1023,Z1023⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5726 u103 103),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2682 49),Z6542,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,Z4114,Z328,Z328⟩,⟨Z1207,(R Z5200 u103 103),Z1207,Z1207⟩,⟨Z2151,Z6008,Z2151,Z2151⟩,⟨(R Z2994 u124 124),(R Z6767 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z536 u27 27),Z4426,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1409 91),Z5325,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R Z2291 u124 124),(R Z6186 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3335,(R (R Z7073 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R (R Z7437 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z921,Z4784,Z921,Z921⟩,⟨(R (R Z1630 u16 16) u64 64),Z5540,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6412,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z181,Z3880,(R Z7629 u64 64),Z181⟩,⟨(R u93 Z1077 93),Z4959,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),(R Z5794 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,Z6578,Z2770,Z2770⟩⟩,⟨⟨Z359,Z4246,Z359,Z359⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5224,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2186,(R (R Z6042 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u60 Z3056 60),(R Z6822 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u91 Z557 91),Z4534,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1441 91),(R (R Z5369 u56 56) u120 120),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2323 109),Z6228,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3397,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R (R Z7459 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u91 Z967 91),Z4813,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5579,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6452 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z4000,Z7715,Z247⟩,⟨Z1139,Z5003,Z1139,Z1139⟩,⟨Z1989,Z5841,Z1989,Z1989⟩,⟨(R u63 Z2807 63),Z6640,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4314,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,Z5261,Z1342,Z1342⟩,⟨Z2225,Z6084,Z2225,Z2225⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z6935 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4607 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1486 93),Z5425,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3460,(R Z7292 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,(R (R Z7486 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z997,Z4854,Z997,Z997⟩,⟨Z1783,(R Z5630 u103 103),Z1783,Z1783⟩,⟨(R u49 Z2591 49),Z6494,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4062,Z7821,(R Z294 u78 78)⟩,⟨Z1172,(R Z5034 u103 103),Z1172,Z1172⟩,⟨(R u45 Z2084 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z6680,Z2946,Z2946⟩⟩,⟨⟨Z495,(R (R Z4354 u56 56) u120 120),Z495,Z495⟩,⟨Z1359,Z5293,Z1359,Z1359⟩,⟨(R u60 Z2252 60),Z6130,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6986,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4680 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5459,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3505,Z7363,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R (R Z7421 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4747 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5499 u56 56) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2508 113),Z6378,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3858,Z7557,(R Z164 u36 36)⟩,⟨Z1030,Z4932,Z1030,Z1030⟩,⟨(R u100 Z1860 100),Z5732,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2713 113),Z6550,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z334,Z4200,Z334,Z334⟩,⟨Z1215,(R (R Z5204 u56 56) u120 120),Z1215,Z1215⟩,⟨Z2160,Z6016,Z2160,Z2160⟩,⟨(R Z2998 u124 124),(R (R Z6782 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z542,Z4446,Z542,Z542⟩,⟨Z1413,Z5334,Z1413,Z1413⟩,⟨(R u45 Z2302 45),Z6194,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3351,(R (R Z7078 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R (R Z7442 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z928,Z4792,Z928,Z928⟩,⟨Z1645,(R Z5559 u103 103),Z1645,Z1645⟩,⟨(R u49 Z2525 49),Z6424,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3884,(R Z7654 u88 88),(R u100 Z185 100)⟩,⟨Z1091,Z4964,Z1091,Z1091⟩,⟨Z1943,(R (R Z5803 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2780,Z6586,Z2780,Z2780⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4260,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1311,Z5230,Z1311,Z1311⟩,⟨Z2197,Z6052,Z2197,Z2197⟩,⟨(R u60 Z3066 60),Z6834,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z567,(R (R Z4539 u56 56) u120 120),Z567,Z567⟩,⟨(R u91 Z1447 91),(R Z5392 u103 103),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2328 109),Z6238,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3424,(R (R Z7197 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R (R Z7471 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z972,Z4819,Z972,Z972⟩,⟨Z1712,Z5601,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z6460 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4016,Z7721,(R u14 Z261 14)⟩,⟨(R Z1143 u88 88),Z5007,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1995,(R (R Z5853 u56 56) u120 120),Z1995,Z1995⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6652 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z4319,Z459,Z459⟩,⟨Z1346,Z5266,Z1346,Z1346⟩,⟨Z2236,Z6092,Z2236,Z2236⟩,⟨Z3199,(R (R Z6940 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨Z601,(R Z4622 u103 103),Z601,Z601⟩,⟨(R u93 Z1490 93),Z5432,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3465,(R (R Z7296 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,Z7490,(R u65 Z115 65)⟩,⟨Z1001,Z4869,Z1001,Z1001⟩,⟨(R u100 Z1799 100),Z5638,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2605 113),Z6508,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4072,Z7830,(R Z298 u78 78)⟩,⟨Z1190,Z5040,Z1190,Z1190⟩,⟨(R u109 Z2116 109),Z5980,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2958 60),Z6696,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z505,Z4370,Z505,Z505⟩,⟨(R u91 Z1391 91),(R (R Z5299 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u60 Z2261 60),Z6150,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7002,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4694 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5474,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6338 u16 16) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3536,(R (R Z7400 u16 16) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4770,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),Z5515,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),Z6392,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z172,Z3866,(R Z7574 u88 88),Z172⟩,⟨(R Z1037 u88 88),Z4947,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u100 Z1864 100),Z5738,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2731,Z6558,Z2731,Z2731⟩⟩,⟨⟨(R Z348 u103 103),Z4218,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1224 u56 56),Z5211,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2176,Z6024,Z2176,Z2176⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6789 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4453 u56 56) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1427,Z5345,Z1427,Z1427⟩,⟨(R u109 Z2315 109),Z6206,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,(R Z7106 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R (R Z7450 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z933,Z4799,Z933,Z933⟩,⟨(R (R Z1656 u80 80) u88 88),Z5566,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6434,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3938,(R (R Z7684 u64 64) u88 88),(R u1 Z195 1)⟩,⟨Z1107,Z4974,Z1107,Z1107⟩,⟨(R u104 Z1951 104),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2784 u120 120),Z6594,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u104 Z383 104),Z4278,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1322,(R Z5239 u103 103),Z1322,Z1322⟩,⟨Z2205,Z6062,Z2205,Z2205⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6902 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z574,Z4548,Z574,Z574⟩,⟨Z1456,(R (R Z5404 u56 56) u120 120),Z1456,Z1456⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6254,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3434,(R Z7231 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z87,Z3735,(R (R Z7476 u16 16) u80 80),Z87⟩,⟨Z989,Z4829,Z989,Z989⟩,⟨(R Z1735 u36 36),Z5606,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2576 49),(R Z6472 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z270,(R (R Z4034 u56 56) u120 120),(R Z7731 u64 64),Z270⟩,⟨(R Z1147 u88 88),Z5023,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2002 u40 40),Z5954,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2893,Z6660,Z2893,Z2893⟩⟩,⟨⟨(R u14 Z472 14),Z4333,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1351,Z5280,Z1351,Z1351⟩,⟨Z2240,Z6102,Z2240,Z2240⟩,⟨Z3209,(R (R Z6944 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4635 u56 56) u103 103) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1494 93),Z5437,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6310 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3491,(R (R Z7301 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R Z7501 u88 88),(R u65 Z125 65)⟩,⟨Z1005,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1005,Z1005⟩,⟨(R u100 Z1848 100),Z5645,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2615 113),Z6520,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z307,Z4088,Z307,Z307⟩,⟨(R Z1197 u88 88),(R (R Z5047 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2133,Z5988,Z2133,Z2133⟩,⟨Z2978,(R Z6708 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z509,Z4388,Z509,Z509⟩,⟨(R u91 Z1395 91),(R (R Z5308 u56 56) u120 120),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2272,Z6162,Z2272,Z2272⟩,⟨Z3320,(R Z7021 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4704,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5481 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3545,(R (R Z7406 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z27 65)⟩,⟨Z906,(R Z4776 u103 103),Z906,Z906⟩,⟨Z1606,(R Z5534 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R Z6402 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3875,Z7582,(R u100 Z176 100)⟩,⟨Z1042,Z4953,Z1042,Z1042⟩,⟨Z1894,Z5745,Z1894,Z1894⟩,⟨Z2754,(R Z6566 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z352 u103 103),Z4226,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1278 u27 27),Z5216,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2182,Z6034,Z2182,Z2182⟩,⟨(R u91 Z3045 91),Z6803,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z551,Z4464,Z551,Z551⟩,⟨(R u60 Z1431 60),Z5364,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2319 109),Z6216,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3385,(R Z7169 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R (R Z7455 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z958 u27 27),(R Z4805 u103 103),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5572,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6444,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3990,Z7699,(R u65 Z232 65)⟩,⟨Z1116,Z4982,Z1116,Z1116⟩,⟨(R u104 Z1966 104),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z2801 63),Z6630,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z406,Z4294,Z406,Z406⟩,⟨Z1329,(R (R Z5243 u56 56) u120 120),Z1329,Z1329⟩,⟨Z2214,Z6076,Z2214,Z2214⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6917 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z585,Z4600,Z585,Z585⟩,⟨(R u29 Z1477 29),(R (R Z5413 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z6272,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3454,Z7245,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R (R Z7481 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z993,Z4836,Z993,Z993⟩,⟨(R u100 Z1753 100),(R (R Z5621 u56 56) u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2587 49),(R Z6482 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z285,Z4044,Z7783,Z285⟩,⟨Z1155,(R Z5029 u103 103),Z1155,Z1155⟩,⟨(R u104 Z2071 104),Z5964,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u113 Z2928 113),Z6668,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4345,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1355,(R Z5286 u103 103),Z1355,Z1355⟩,⟨(R u60 Z2245 60),Z6118,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6964,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4660 u56 56) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1498 93),Z5455,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3498,(R (R Z7305 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R Z7509 u88 88),(R u65 Z129 65)⟩,⟨Z1009,(R (R Z4890 u56 56) u120 120),Z1009,Z1009⟩,⟨(R u100 Z1852 100),Z5720,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2651 u36 36) u56 56),(R Z6530 u64 64),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨Z314,Z4102,Z314,Z314⟩,⟨Z1202,Z5194,Z1202,Z1202⟩,⟨Z2144,Z5996,Z2144,Z2144⟩,⟨Z2990,(R (R Z6733 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z513,(R (R Z4405 u56 56) u120 120),Z513,Z513⟩,⟨(R u91 Z1404 91),Z5320,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u100 Z2279 100),(R (R Z6176 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3327,(R (R Z7069 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z771 u80 80),Z4735,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5486 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u104 Z2472 104),(R Z6354 u88 88),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3551,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R (R Z7417 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z830,(R Z4743 u103 103),Z830,Z830⟩,⟨(R u29 Z1556 29),Z5494,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),Z6368,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z158,Z3824,Z7532,Z158⟩,⟨Z1024,Z4928,Z1024,Z1024⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5727 u103 103),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u49 Z2687 49),Z6544,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z329,Z4116,Z329,Z329⟩,⟨Z1209,Z5201,Z1209,Z1209⟩,⟨Z2152,Z6010,Z2152,Z2152⟩,⟨(R Z2995 u124 124),(R (R Z6779 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z538 u27 27),Z4428,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u91 Z1410 91),Z5327,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2297 45),(R Z6188 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,(R (R Z7075 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R (R Z7438 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z922,Z4785,Z922,Z922⟩,⟨(R (R Z1631 u16 16) u64 64),Z5552,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2522,Z6414,Z2522,Z2522⟩⟩,⟨⟨(R u100 Z182 100),Z3881,(R Z7631 u64 64),(R u100 Z182 100)⟩,⟨(R u93 Z1082 93),Z4960,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z5797,Z1924,Z1924⟩,⟨Z2777,Z6580,Z2777,Z2777⟩⟩,⟨⟨Z365,Z4254,Z365,Z365⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5226,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2187,(R (R Z6044 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u60 Z3060 60),(R Z6824 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u91 Z558 91),Z4536,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1442 91),Z5371,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2324 109),(R Z6232 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3399,(R (R Z7191 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z968,Z4815,Z968,Z968⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5582 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6454 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z249 14),Z4006,Z7716,(R u14 Z249 14)⟩,⟨Z1140,(R Z5004 u103 103),Z1140,Z1140⟩,⟨Z1990,(R (R Z5843 u56 56) u120 120),Z1990,Z1990⟩,⟨(R Z2810 u56 56),Z6642,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4316,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,Z5262,Z1343,Z1343⟩,⟨Z2229,Z6086,Z2229,Z2229⟩,⟨(R Z3183 u61 61),(R (R Z6936 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z593,(R (R Z4608 u56 56) u120 120),Z593,Z593⟩,⟨(R u93 Z1487 93),Z5426,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3462,(R (R Z7293 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨Z998,(R (R Z4855 u56 56) u120 120),Z998,Z998⟩,⟨(R Z1787 u36 36),Z5633,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2602 113),Z6496,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4064,Z7823,(R Z295 u78 78)⟩,⟨Z1174,Z5036,Z1174,Z1174⟩,⟨(R u45 Z2096 45),Z5974,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u60 Z2947 60),Z6690,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z499,(R (R Z4356 u56 56) u120 120),Z499,Z499⟩,⟨(R u91 Z1388 91),(R (R Z5294 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u60 Z2254 60),Z6134,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6987,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4686,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5460 u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2412 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3527,Z7364,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4749,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5501,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2509 113),Z6382,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3859,(R Z7565 u64 64),(R Z165 u36 36)⟩,⟨Z1031,(R (R Z4933 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5733,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2714 113),Z6552,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,Z4202,Z340,Z340⟩,⟨Z1218,Z5206,Z1218,Z1218⟩,⟨Z2162,Z6018,Z2162,Z2162⟩,⟨Z2999,(R (R Z6786 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z543,Z4448,Z543,Z543⟩,⟨Z1424,Z5335,Z1424,Z1424⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6196,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3352,(R (R Z7079 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z930,Z4793,Z930,Z930⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5560 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z6426,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3885,(R Z7673 u88 88),(R u100 Z186 100)⟩,⟨Z1095,Z4968,Z1095,Z1095⟩,⟨(R Z1945 u40 40),(R (R Z5807 u56 56) u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2781 u120 120),Z6588,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4262,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1315,(R (R Z5231 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2198,(R Z6054 u88 88),Z2198,Z2198⟩,⟨(R u60 Z3067 60),(R Z6873 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z568,(R (R Z4540 u56 56) u120 120),Z568,Z568⟩,⟨Z1450,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1450,Z1450⟩,⟨(R u45 Z2330 45),Z6240,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3427,(R (R Z7199 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R (R Z7472 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u91 Z979 91),(R (R Z4822 u56 56) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1729,Z5602,Z1729,Z1729⟩,⟨(R u113 Z2558 113),(R Z6466 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4020 u103 103),Z7723,(R u14 Z262 14)⟩,⟨(R Z1144 u88 88),(R (R Z5008 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,Z5855,Z1996,Z1996⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6654,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z460 14),Z4320,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1347,(R Z5277 u103 103),Z1347,Z1347⟩,⟨Z2237,Z6094,Z2237,Z2237⟩,⟨Z3206,(R (R Z6941 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z605,(R Z4628 u103 103),Z605,Z605⟩,⟨(R u93 Z1491 93),Z5434,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2382,Z2382⟩,⟨Z3467,(R (R Z7297 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,Z7495,(R u65 Z116 65)⟩,⟨Z1002,(R (R Z4872 u56 56) u120 120),Z1002,Z1002⟩,⟨(R Z1817 u103 103),(R (R Z5639 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z6510,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4078,Z7840,(R Z299 u78 78)⟩,⟨Z1193,Z5042,Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R Z5982 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2959 60),(R Z6698 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4378,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1392 91),Z5301,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2264 u36 36),Z6154,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3317,Z7016,Z3317,Z3317⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4695 u56 56) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1507 29),Z5475,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6340 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3538,(R (R Z7402 u16 16) u80 80),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4771,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5516,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2513 113),Z6394,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z173,Z3868,(R Z7575 u88 88),Z173⟩,⟨(R Z1038 u88 88),(R (R Z4948 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u100 Z1868 100),(R (R Z5739 u56 56) u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2734,Z6560,Z2734,Z2734⟩⟩,⟨⟨(R Z349 u103 103),Z4220,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1225 u56 56),Z5213,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2177,(R Z6026 u64 64),Z2177,Z2177⟩,⟨(R u60 Z3007 60),(R (R Z6791 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z547,(R (R Z4454 u56 56) u120 120),Z547,Z547⟩,⟨(R u60 Z1428 60),Z5347,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2316 109),Z6208,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3373,(R Z7109 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R (R Z7451 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z934,Z4800,Z934,Z934⟩,⟨(R (R Z1657 u80 80) u88 88),Z5567,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z6438,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3976,(R (R Z7686 u64 64) u88 88),(R u1 Z201 1)⟩,⟨Z1108,(R (R Z4975 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1957,(R Z5823 u103 103),Z1957,Z1957⟩,⟨Z2785,Z6596,Z2785,Z2785⟩⟩,⟨⟨(R u104 Z386 104),Z4280,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1323,Z5240,Z1323,Z1323⟩,⟨Z2209,Z6064,Z2209,Z2209⟩,⟨(R (R u60 Z3077 60) u64 64),Z6907,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z579,(R Z4592 u103 103),Z579,Z579⟩,⟨(R Z1465 u124 124),Z5406,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2334 45),Z6256,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3437,(R Z7234 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3737,(R (R Z7477 u16 16) u80 80),Z88⟩,⟨Z990,(R Z4830 u103 103),Z990,Z990⟩,⟨(R Z1736 u36 36),Z5618,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2577 49),(R Z6474 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z276,(R (R Z4035 u56 56) u120 120),Z7735,Z276⟩,⟨Z1148,Z5024,Z1148,Z1148⟩,⟨Z2003,Z5956,Z2003,Z2003⟩,⟨(R u49 Z2895 49),Z6662,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z475,Z4334,Z475,Z475⟩,⟨Z1352,(R (R Z5281 u56 56) u120 120),Z1352,Z1352⟩,⟨Z2241,Z6106,Z2241,Z2241⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4636 u56 56) u103 103) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1495 93),Z5438,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3493,(R (R Z7302 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R Z7506 u88 88),(R u65 Z126 65)⟩,⟨Z1006,(R Z4881 u103 103),Z1006,Z1006⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z5648 u56 56) u120 120),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u113 Z2616 113),Z6522,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z308,(R Z4092 u103 103),Z308,Z308⟩,⟨(R Z1198 u88 88),Z5049,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,Z5990,Z2136,Z2136⟩,⟨Z2979,(R Z6710 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R Z510 u78 78),(R Z4390 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1396 91),Z5313,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u100 Z2273 100),Z6170,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3321,Z7024,Z3321,Z3321⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4714 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5482 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3546,(R (R Z7407 u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z28 65)⟩,⟨Z907,Z4777,Z907,Z907⟩,⟨(R Z1627 u16 16),Z5536,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2517 113),(R Z6404 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3876,Z7598,(R u100 Z177 100)⟩,⟨(R u29 Z1044 29),Z4955,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),(R (R Z5748 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2757 u56 56),(R Z6568 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z353,Z4236,Z353,Z353⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5217,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2183,Z6036,Z2183,Z2183⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6805 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u91 Z554 91),Z4518,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u60 Z1432 60),(R Z5365 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2320 109),Z6218,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3392,(R (R Z7173 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R (R Z7456 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z959,Z4806,Z959,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5573 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6446 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3992,Z7702,(R u65 Z233 65)⟩,⟨Z1119,Z4986,Z1119,Z1119⟩,⟨Z1968,(R Z5830 u103 103),Z1968,Z1968⟩,⟨(R u63 Z2802 63),Z6632,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4298 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,Z5245,Z1330,Z1330⟩,⟨Z2219,Z6078,Z2219,Z2219⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6932 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z588 u16 16),Z4602,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5418,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6278,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3455,Z7275,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z994,Z4850,Z994,Z994⟩,⟨Z1756,Z5623,Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R Z6484 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z286,Z4054,Z7784,Z286⟩,⟨Z1158,(R Z5030 u103 103),Z1158,Z1158⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5966,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2933 113),(R Z6672 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z483,Z4346,Z483,Z483⟩,⟨Z1356,(R Z5287 u103 103),Z1356,Z1356⟩,⟨Z2246,Z6120,Z2246,Z2246⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6975 u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z617 u80 80),Z4666,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5456 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6324 u16 16) u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3500,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R (R Z7511 u64 64) u88 88),(R u65 Z130 65)⟩,⟨Z1017,(R (R Z4894 u56 56) u120 120),Z1017,Z1017⟩,⟨(R u100 Z1853 100),(R (R Z5721 u56 56) u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2664 100),(R Z6532 u64 64),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z317,Z4104,Z317,Z317⟩,⟨Z1203,Z5195,Z1203,Z1203⟩,⟨Z2145,Z6002,Z2145,Z2145⟩,⟨Z2991,(R (R Z6749 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z517,(R (R Z4406 u56 56) u120 120),Z517,Z517⟩,⟨(R u91 Z1406 91),Z5321,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2281,Z6178,Z2281,Z2281⟩,⟨Z3328,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z772 u80 80),Z4736,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1533 93),Z5488,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u104 Z2475 104),Z6358,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3555,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R (R Z7418 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4744,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5495 u56 56) u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2506 113),Z6374,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z162,Z3830,Z7533,Z162⟩,⟨Z1025,(R Z4929 u103 103),Z1025,Z1025⟩,⟨(R u100 Z1858 100),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2693 49),Z6546,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z331,Z4190,Z331,Z331⟩,⟨Z1212,Z5202,Z1212,Z1212⟩,⟨Z2156,Z6012,Z2156,Z2156⟩,⟨(R Z2996 u124 124),(R (R Z6780 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z539,Z4436,Z539,Z539⟩,⟨(R u91 Z1411 91),(R Z5332 u103 103),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2298 45),Z6190,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,(R (R Z7076 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R (R Z7439 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z923,Z4786,Z923,Z923⟩,⟨(R (R Z1632 u16 16) u64 64),Z5554,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z6416,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3882,(R Z7637 u88 88),(R u100 Z183 100)⟩,⟨(R u93 Z1083 93),Z4961,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1931,(R (R Z5798 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2778,Z6582,Z2778,Z2778⟩⟩,⟨⟨(R Z374 u16 16),Z4256,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1307,(R Z5227 u103 103),Z1307,Z1307⟩,⟨Z2188,Z6046,Z2188,Z2188⟩,⟨(R u60 Z3061 60),(R Z6826 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z560,(R (R Z4537 u56 56) u120 120),Z560,Z560⟩,⟨(R u91 Z1444 91),Z5385,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2325 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,(R (R Z7192 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R (R Z7468 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u91 Z970 91),Z4817,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5599,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6456 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4008,Z7718,(R u14 Z255 14)⟩,⟨Z1141,Z5005,Z1141,Z1141⟩,⟨Z1993,Z5845,Z1993,Z1993⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6644,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4317,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,Z5263,Z1344,Z1344⟩,⟨Z2232,Z6088,Z2232,Z2232⟩,⟨Z3195,(R (R Z6937 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z594,Z4614,Z594,Z594⟩,⟨(R u93 Z1488 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3463,(R (R Z7294 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3764,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z999,Z4857,Z999,Z999⟩,⟨(R Z1788 u36 36),(R (R Z5634 u56 56) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2603 113),Z6498,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z296,Z4065,Z7824,Z296⟩,⟨Z1186,Z5037,Z1186,Z1186⟩,⟨(R u109 Z2110 109),Z5976,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2952,Z6692,Z2952,Z2952⟩⟩,⟨⟨Z500,Z4362,Z500,Z500⟩,⟨(R u91 Z1389 91),Z5296,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2255,Z6142,Z2255,Z2255⟩,⟨(R (R Z3314 u120 120) u127 127),Z6989,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4688,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1504 29),Z5462,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3528,(R (R Z7398 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4768,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5504 u56 56) u120 120),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2510 113),Z6386,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3860,(R Z7567 u88 88),(R Z166 u36 36)⟩,⟨Z1035,Z4939,Z1035,Z1035⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5734 u56 56) u120 120),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2719 113),Z6554,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z343,Z4210,Z343,Z343⟩,⟨Z1222,Z5208,Z1222,Z1222⟩,⟨Z2171,Z6020,Z2171,Z2171⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6787 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u91 Z544 91),Z4450,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1425,(R (R Z5336 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z6198,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,(R (R Z7080 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R (R Z7444 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z931,(R (R Z4795 u56 56) u120 120),Z931,Z931⟩,⟨(R Z1654 u88 88),(R Z5561 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2527 49),Z6428,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3886,(R (R Z7677 u64 64) u88 88),(R u100 Z187 100)⟩,⟨Z1098,Z4970,Z1098,Z1098⟩,⟨(R Z1946 u40 40),(R (R Z5812 u56 56) u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2782 u120 120),Z6590,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4270,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1317,Z5236,Z1317,Z1317⟩,⟨Z2199,Z6058,Z2199,Z2199⟩,⟨(R u60 Z3068 60),Z6874,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z569,Z4545,Z569,Z569⟩,⟨Z1451,(R (R Z5399 u56 56) u120 120),Z1451,Z1451⟩,⟨(R u45 Z2331 45),Z6242,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3432,(R (R Z7200 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨(R u91 Z980 91),Z4824,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1730,Z5603,Z1730,Z1730⟩,⟨Z2574,(R Z6468 u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u14 Z265 14),Z4024,Z7724,(R u14 Z265 14)⟩,⟨(R Z1145 u88 88),Z5010,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1999 u40 40),(R (R Z5858 u56 56) u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6656,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z466 14),Z4326,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1348,Z5278,Z1348,Z1348⟩,⟨Z2238,Z6096,Z2238,Z2238⟩,⟨Z3207,(R (R Z6942 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z607,(R Z4632 u103 103),Z607,Z607⟩,⟨(R u93 Z1492 93),(R Z5435 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3488,(R (R Z7298 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,Z7498,(R u65 Z117 65)⟩,⟨Z1003,Z4874,Z1003,Z1003⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5641,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2613 113),Z6512,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z4080,Z7843,Z300⟩,⟨(R Z1195 u88 88),(R (R Z5043 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5984 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2962 60),(R Z6700 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4380,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1393 91),(R (R Z5303 u56 56) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2269,Z6156,Z2269,Z2269⟩,⟨Z3318,Z7017,Z3318,Z3318⟩⟩,⟨⟨Z724,(R (R Z4696 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5477 u56 56) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6342 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3540,(R (R Z7404 u16 16) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z25 65)⟩,⟨Z883,Z4773,Z883,Z883⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5517 u56 56) u120 120),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2514 113),Z6396,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3873,(R (R Z7577 u64 64) u88 88),(R u100 Z174 100)⟩,⟨(R Z1040 u88 88),Z4950,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1871,Z5741,Z1871,Z1871⟩,⟨Z2743,Z6562,Z2743,Z2743⟩⟩,⟨⟨(R Z350 u103 103),(R Z4222 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1254,(R Z5214 u103 103),Z1254,Z1254⟩,⟨Z2178,(R Z6028 u64 64),Z2178,Z2178⟩,⟨(R u63 Z3016 63),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4456 u56 56) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u60 Z1429 60),(R (R Z5348 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2317 109),Z6210,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,(R Z7111 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z936,Z4802,Z936,Z936⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5568 u56 56) u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6440,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3984,Z7688,(R u1 Z207 1)⟩,⟨Z1111,Z4977,Z1111,Z1111⟩,⟨(R u104 Z1962 104),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2786 u120 120),(R Z6598 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4282 u103 103),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1327,Z5241,Z1327,Z1327⟩,⟨Z2210,Z6066,Z2210,Z2210⟩,⟨(R (R u60 Z3078 60) u64 64),Z6910,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z580,Z4596,Z580,Z580⟩,⟨(R u29 Z1468 29),(R (R Z5408 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),Z6258,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3451,(R Z7235 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3738,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z991,Z4831,Z991,Z991⟩,⟨Z1737,Z5619,Z1737,Z1737⟩,⟨(R u49 Z2578 49),(R Z6476 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z277,(R (R Z4036 u56 56) u120 120),Z7776,Z277⟩,⟨Z1149,(R (R Z5025 u56 56) u120 120),Z1149,Z1149⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5958,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u113 Z2921 113),Z6664,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4336,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1353,Z5283,Z1353,Z1353⟩,⟨Z2242,(R (R Z6110 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6952,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4652,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3495,(R (R Z7303 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R Z7507 u88 88),(R u65 Z127 65)⟩,⟨Z1007,(R (R Z4885 u56 56) u120 120),Z1007,Z1007⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5717 u103 103),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2617 113),Z6524,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z309,Z4094,Z309,Z309⟩,⟨(R Z1199 u88 88),(R (R Z5052 u56 56) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2138,Z5992,Z2138,Z2138⟩,⟨Z2982,(R Z6712 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R Z511 u78 78),(R Z4392 u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1401 91),Z5314,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2275,Z6172,Z2275,Z2275⟩,⟨Z3323,(R Z7056 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4716 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),(R Z5483 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u104 Z2466 104),Z6350,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3547,(R (R Z7408 u16 16) u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z29 65)⟩,⟨Z908,(R (R Z4780 u56 56) u120 120),Z908,Z908⟩,⟨(R Z1628 u64 64),Z5537,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2518 113),Z6408,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z178,Z3878,Z7599,Z178⟩,⟨(R u93 Z1070 93),Z4957,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R Z5789 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6574,Z2768,Z2768⟩⟩,⟨⟨Z354,(R (R Z4239 u56 56) u120 120),Z354,Z354⟩,⟨(R u93 Z1286 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2184,Z6038,Z2184,Z2184⟩,⟨(R u60 Z3054 60),Z6815,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u91 Z555 91),Z4528,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u60 Z1433 60),Z5367,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2321 109),Z6222,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3393,(R Z7176 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R (R Z7457 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z960 u27 27),(R (R Z4809 u56 56) u120 120),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5575,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6448 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3994,Z7712,(R u65 Z239 65)⟩,⟨Z1128,(R (R Z4987 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1969,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1969,Z1969⟩,⟨(R u63 Z2804 63),Z6636,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4300 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1333,Z5259,Z1333,Z1333⟩,⟨Z2222,Z6080,Z2222,Z2222⟩,⟨Z3158,(R (R Z6933 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z589,Z4604,Z589,Z589⟩,⟨(R u93 Z1484 93),Z5422,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6282,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3456,(R Z7282 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R (R Z7484 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z995,(R Z4851 u103 103),Z995,Z995⟩,⟨Z1763,(R Z5627 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2589 49),(R Z6488 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z289,Z4056,Z7787,Z289⟩,⟨Z1167,(R Z5031 u103 103),Z1167,Z1167⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z5968,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u113 Z2934 113),Z6674,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z488,Z4350,Z488,Z488⟩,⟨Z1357,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1357,Z1357⟩,⟨(R u60 Z2248 60),(R Z6122 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3306,(R Z6979 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4676,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,Z5457,Z1500,Z1500⟩,⟨(R u45 Z2397 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3501,(R Z7336 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z139,Z3817,Z7513,Z139⟩,⟨Z1018,(R (R Z4899 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u100 Z1854 100),Z5723,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2670 100),Z6534,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z320,(R (R Z4106 u56 56) u120 120),Z320,Z320⟩,⟨Z1204,Z5197,Z1204,Z1204⟩,⟨Z2146,Z6004,Z2146,Z2146⟩,⟨Z2992,(R Z6752 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z519,(R (R Z4408 u56 56) u120 120),Z519,Z519⟩,⟨(R u91 Z1407 91),Z5322,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u100 Z2283 100),Z6182,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3331,(R (R Z7071 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z773 u80 80),Z4737,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1535 93),Z5489,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u104 Z2478 104),Z6360,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3564,(R (R Z7412 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R (R Z7419 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4745,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),Z5497,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z6376,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3854,Z7552,(R Z163 u36 36)⟩,⟨Z1029,Z4931,Z1029,Z1029⟩,⟨(R u100 Z1859 100),(R Z5730 u103 103),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2708 113),Z6548,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,Z4196,Z332,Z332⟩,⟨Z1213,Z5203,Z1213,Z1213⟩,⟨Z2159,Z6014,Z2159,Z2159⟩,⟨Z2997,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u91 Z541 91),Z4442,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1412 91),Z5333,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2299 45),Z6192,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3341,(R (R Z7077 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R (R Z7441 u16 16) u80 80),Z35⟩,⟨Z926,Z4788,Z926,Z926⟩,⟨Z1639,(R (R Z5555 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u49 Z2524 49),Z6422,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z184,Z3883,(R Z7638 u88 88),Z184⟩,⟨(R u93 Z1088 93),(R (R Z4962 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1934,Z5802,Z1934,Z1934⟩,⟨Z2779,Z6584,Z2779,Z2779⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4258,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1310,Z5229,Z1310,Z1310⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨(R u60 Z3062 60),(R (R Z6828 u64 64) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z565,(R (R Z4538 u56 56) u120 120),Z565,Z565⟩,⟨(R u91 Z1445 91),(R (R Z5386 u56 56) u120 120),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2326 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3422,(R (R Z7195 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R (R Z7470 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u91 Z971 91),(R Z4818 u103 103),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5600 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6458 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z256 14),Z4014,Z7720,(R u14 Z256 14)⟩,⟨(R Z1142 u88 88),Z5006,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1994,(R (R Z5848 u56 56) u120 120),Z1994,Z1994⟩,⟨(R (R Z2835 u120 120) u127 127),Z6648,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z455,Z4318,Z455,Z455⟩,⟨Z1345,(R (R Z5264 u56 56) u120 120),Z1345,Z1345⟩,⟨Z2235,Z6090,Z2235,Z2235⟩,⟨Z3197,(R (R Z6939 u16 16) u80 80),Z3197,Z3197⟩⟩,⟨⟨Z599,Z4616,Z599,Z599⟩,⟨(R u93 Z1489 93),Z5429,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3464,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R Z7489 u88 88),(R u1 Z104 1)⟩,⟨Z1000,(R Z4868 u103 103),Z1000,Z1000⟩,⟨(R Z1789 u36 36),Z5636,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2604 113),Z6500,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4070,(R Z7829 u64 64),(R Z297 u78 78)⟩,⟨Z1187,(R (R Z5038 u56 56) u120 120),Z1187,Z1187⟩,⟨(R u109 Z2115 109),Z5978,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2957 60),Z6694,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z501,Z4364,Z501,Z501⟩,⟨(R u91 Z1390 91),Z5298,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u60 Z2258 60),Z6146,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6994,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4693 u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5473 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R (R Z6336 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3531,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4769,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5514,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6390,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3861,(R Z7572 u88 88),(R Z167 u36 36)⟩,⟨(R Z1036 u88 88),Z4941,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5736,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2726 113),Z6556,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z347,Z4212,Z347,Z347⟩,⟨(R Z1223 u56 56),Z5209,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2172,Z6022,Z2172,Z2172⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6788 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z545,Z4452,Z545,Z545⟩,⟨(R u60 Z1426 60),Z5341,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),Z6200,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R (R Z7449 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z932,Z4797,Z932,Z932⟩,⟨(R Z1655 u80 80),(R (R (R Z5562 u56 56) u103 103) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),Z6430,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z188,Z3923,(R Z7683 u88 88),Z188⟩,⟨Z1101,Z4973,Z1101,Z1101⟩,⟨(R Z1948 u40 40),(R Z5817 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2783 u120 120),Z6592,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z380,Z4272,Z380,Z380⟩,⟨Z1321,Z5238,Z1321,Z1321⟩,⟨Z2204,Z6060,Z2204,Z2204⟩,⟨(R u60 Z3072 60),(R (R Z6886 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z573,Z4546,Z573,Z573⟩,⟨Z1453,Z5401,Z1453,Z1453⟩,⟨(R u45 Z2332 45),(R Z6246 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3433,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R (R Z7475 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z985,Z4827,Z985,Z985⟩,⟨(R Z1734 u36 36),(R (R Z5604 u56 56) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2575,(R Z6470 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4033 u56 56) u120 120),Z7730,(R u14 Z267 14)⟩,⟨Z1146,(R Z5021 u103 103),Z1146,Z1146⟩,⟨(R Z2001 u40 40),(R (R Z5864 u56 56) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6658,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z471 14),Z4328,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1349,Z5279,Z1349,Z1349⟩,⟨Z2239,(R Z6098 u64 64),Z2239,Z2239⟩,⟨Z3208,(R (R Z6943 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z611,(R (R (R Z4633 u56 56) u103 103) u120 120),Z611,Z611⟩,⟨(R u93 Z1493 93),Z5436,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2384 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3489,(R (R Z7300 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R Z7500 u64 64),(R u65 Z118 65)⟩,⟨Z1004,(R Z4876 u103 103),Z1004,Z1004⟩,⟨(R u100 Z1846 100),(R (R Z5643 u56 56) u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2614 113),Z6518,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z304,Z4086,Z304,Z304⟩,⟨(R Z1196 u88 88),Z5045,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),Z5986,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,Z6704,Z2965,Z2965⟩⟩,⟨⟨(R Z508 u78 78),Z4386,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1394 91),Z5305,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u100 Z2270 100),Z6158,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3319,Z7019,Z3319,Z3319⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4702,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5479,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6344 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3542,(R (R Z7405 u16 16) u80 80),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z26 65)⟩,⟨Z894,Z4775,Z894,Z894⟩,⟨(R u93 Z1593 93),Z5533,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),(R Z6398 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z175,Z3874,Z7579,Z175⟩,⟨(R Z1041 u88 88),Z4952,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1873 45),(R (R Z5743 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2751,Z6564,Z2751,Z2751⟩⟩,⟨⟨(R Z351 u103 103),(R Z4224 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1260 29),Z5215,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2180,Z6030,Z2180,Z2180⟩,⟨(R u91 Z3041 91),Z6801,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u91 Z550 91),Z4462,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1430,Z5350,Z1430,Z1430⟩,⟨(R u109 Z2318 109),Z6212,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3378,(R (R Z7117 u64 64) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R (R Z7454 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z957 u27 27),Z4804,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1659,Z5570,Z1659,Z1659⟩,⟨(R u49 Z2532 49),Z6442,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3986,Z7698,(R u65 Z221 65)⟩,⟨Z1114,Z4980,Z1114,Z1114⟩,⟨(R u104 Z1963 104),(R Z5826 u103 103),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2787,(R Z6600 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4290,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1328,Z5242,Z1328,Z1328⟩,⟨Z2212,Z6074,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6912,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z581,Z4598,Z581,Z581⟩,⟨(R u29 Z1473 29),Z5410,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6270,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3452,Z7239,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,(R (R Z7480 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z992,(R (R Z4834 u56 56) u120 120),Z992,Z992⟩,⟨(R u100 Z1749 100),Z5620,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2579 49),(R Z6478 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,Z4042,Z7779,Z283⟩,⟨Z1154,Z5027,Z1154,Z1154⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5962,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u113 Z2927 113),Z6666,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4340 u103 103),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1354,(R Z5285 u103 103),Z1354,Z1354⟩,⟨Z2243,Z6114,Z2243,Z2243⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6956,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4658 u56 56) u120 120),Z615,Z615⟩,⟨(R u93 Z1497 93),Z5441,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6316 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3496,(R (R Z7304 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R Z7508 u88 88),(R u65 Z128 65)⟩,⟨Z1008,Z4887,Z1008,Z1008⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5718,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2628,Z6528,Z2628,Z2628⟩⟩,⟨⟨Z310,Z4096,Z310,Z310⟩,⟨Z1200,Z5193,Z1200,Z1200⟩,⟨Z2140,Z5994,Z2140,Z2140⟩,⟨Z2989,(R (R Z6716 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z512,Z4404,Z512,Z512⟩,⟨(R u91 Z1402 91),Z5318,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u100 Z2277 100),(R (R Z6174 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3325,(R (R Z7068 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z750 u13 13),Z4734,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1530 93),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u104 Z2469 104),Z6352,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3550,(R (R Z7409 u16 16) u80 80),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z30 65)⟩,⟨Z920,Z4782,Z920,Z920⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5538 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z6410,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z179,Z3879,(R Z7622 u64 64),Z179⟩,⟨(R u93 Z1076 93),(R Z4958 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1917 109),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2769,Z6576,Z2769,Z2769⟩⟩,⟨⟨Z356,(R (R Z4240 u56 56) u120 120),Z356,Z356⟩,⟨(R u93 Z1287 93),Z5220,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2185,Z6040,Z2185,Z2185⟩,⟨(R u60 Z3055 60),(R Z6817 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z556,Z4530,Z556,Z556⟩,⟨(R u91 Z1440 91),Z5368,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2322 109),Z6224,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3395,(R (R Z7188 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R (R Z7458 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z962 u27 27),Z4811,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5577 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6450 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3996,Z7713,Z244⟩,⟨Z1138,Z4989,Z1138,Z1138⟩,⟨Z1975,(R (R Z5839 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u63 Z2805 63),Z6638,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4306,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1335,(R Z5260 u103 103),Z1335,Z1335⟩,⟨Z2224,Z6082,Z2224,Z2224⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4605 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1485 93),Z5424,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z6284,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3458,(R Z7291 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z996,Z4852,Z996,Z996⟩,⟨Z1765,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z292,Z4060,Z7820,Z292⟩,⟨Z1169,(R (R (R Z5032 u56 56) u103 103) u120 120),Z1169,Z1169⟩,⟨Z2083,(R (R Z5970 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2942,Z6676,Z2942,Z2942⟩⟩,⟨⟨Z489,Z4352,Z489,Z489⟩,⟨Z1358,(R Z5290 u103 103),Z1358,Z1358⟩,⟨Z2249,Z6126,Z2249,Z2249⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6985,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4677 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z5458,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6328 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3503,Z7344,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3821,Z7516,Z141⟩,⟨Z1019,Z4923,Z1019,Z1019⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5725 u103 103),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6536,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z323,(R (R Z4108 u56 56) u120 120),Z323,Z323⟩,⟨Z1206,Z5199,Z1206,Z1206⟩,⟨Z2150,Z6006,Z2150,Z2150⟩,⟨(R Z2993 u124 124),(R (R Z6764 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z521,Z4414,Z521,Z521⟩,⟨(R u91 Z1408 91),(R (R Z5323 u56 56) u120 120),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u100 Z2286 100),Z6184,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3333,(R (R Z7072 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z774 u80 80),Z4738,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,(R (R Z5490 u56 56) u120 120),Z1553,Z1553⟩,⟨(R Z2484 u80 80),Z6362,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3566,(R (R Z7414 u16 16) u80 80),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35424 ok35424)
