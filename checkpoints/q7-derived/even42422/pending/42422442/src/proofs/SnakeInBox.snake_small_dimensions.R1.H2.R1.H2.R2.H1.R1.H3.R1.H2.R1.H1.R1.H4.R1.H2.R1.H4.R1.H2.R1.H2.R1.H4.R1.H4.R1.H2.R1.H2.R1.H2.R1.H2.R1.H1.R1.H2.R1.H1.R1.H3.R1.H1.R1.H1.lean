import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s21245 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7527136360068471586846) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 91269531746326) (lf 1351717) (lf 1351717)) (lf 112163609419908) (lf 16309182643)) (node (node (lf 7379382255801213173892) (lf 1474612) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488437388) (lf 135253218738246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 130305886871749) (lf 3408145)) (node (node (lf 11745353871) (lf 2097307) (lf 11745353871) (lf 11745353871)) (node (lf 9002839869819446395028) (lf 9003056034351061729318) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 119311441666201) (lf 3514795)) (node (node (lf 118207768879239) (lf 891787498379329544) (lf 118207768879239) (lf 118207768879239)) (lf 1466539) (lf 15638241477) (lf 86871619387416))) (node (node (node (lf 2483134469) (lf 95669054717996) (lf 2483134469) (lf 2483134469)) (node (lf 126456052433063) (lf 108862657576996) (lf 126456052433063) (lf 126456052433063)) (lf 44535120453701) (lf 16577650871)) (node (node (lf 42333143965709) (lf 112163071557696) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 135255768875116) (lf 131403384938639) (lf 131403384938639)) (lf 13557612686) (lf 3178789)) (node (node (lf 792713258540826760) (lf 1108016360619688046) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 135801968418983) (lf 1153049060304551992) (lf 135801968418983) (lf 135801968418983)) (lf 1663131) (lf 3375485)) (node (node (lf 13745439023113) (lf 101164465455116) (lf 13745439023113) (lf 13745439023113)) (lf 12953559197) (lf 6912794663) (lf 112160387203096))) (node (node (node (lf 1105927) (lf 112161729380396) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 17181229094) (lf 1400875) (lf 1400875)) (lf 57730333810761) (lf 208914994659388)) (node (node (lf 95118293049477) (lf 1753174) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995944592) (lf 891809494249029668) (lf 105564995944592) (lf 105564995944592)) (lf 133055269986450) (lf 3522875)) (node (node (lf 29139004465157) (lf 108860778528776) (lf 29139004465157) (lf 29139004465157)) (node (lf 466999) (lf 1153056760107286632) (lf 466999) (lf 466999)) (lf 1843297) (lf 85771570872336)) (node (node (lf 119307280507017) (lf 91268994875406) (lf 119307280507017) (lf 119307280507017)) (lf 12819292335) (lf 128108541542600) (lf 94568469331996))) (node (node (node (lf 13355835527) (lf 112161863598126) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 127555697705016) (lf 130303739125901) (lf 130303739125901)) (lf 1044945627757707400) (lf 3227907)) (node (node (lf 9961448981879765196806) (lf 10403102742) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702591025331) (lf 8560181053094384680996) (lf 134702591025331) (lf 134702591025331)) (lf 1108004270019068102) (lf 3211591)) (node (node (lf 810733705035423876) (lf 9002758780282980319240) (lf 810733705035423876) (lf 810733705035423876)) (lf 105565532897460) (lf 1925349) (lf 105562780467216)) (node (node (lf 1269899) (lf 118757188632596) (lf 1269899) (lf 1269899)) (lf 141300197728441) (lf 130307430383788) (lf 112160655638556)))) (node (node (node (node (lf 1106053) (lf 109961766567966) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 118757322850326) (lf 125906229502117) (lf 125906229502117)) (lf 1630279) (lf 958517)) (node (node (lf 900803498022609028) (lf 109963377180726) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11142328850567594852390) (lf 15838576720) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 130306960629901) (lf 3162391)) (node (node (lf 44531361898509) (lf 1071946881670430756) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855638) (lf 118759067680848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 119311374549144) (lf 3309933)) (node (node (lf 118209782145171) (lf 972852292208951304) (lf 118209782145171) (lf 118209782145171)) (lf 4362575925) (lf 15906676901) (lf 95667712540696))) (node (node (node (lf 4630814725) (lf 7896017206044386557996) (lf 4630814725) (lf 4630814725)) (node (lf 3825524773) (lf 129753378816036) (lf 3825524773) (lf 3825524773)) (lf 48933703852103) (lf 7986815065)) (node (node (lf 81000834017446539126980612) (lf 117660629778496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 135256305746036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 53331750395977) (lf 3326247)) (node (node (lf 1204243) (lf 8559919828922833928200) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 972885277557784644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 794717) (lf 3473789)) (node (node (lf 48929945346057) (lf 129751768203276) (lf 48929945346057) (lf 48929945346057)) (lf 864795044384964764) (lf 15638257831) (lf 123155503644696))) (node (node (node (lf 4764803079) (lf 123156845821996) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 1441872) (lf 15772000427) (lf 15772000427)) (lf 119310502125765) (lf 17248936127)) (node (node (lf 6346382602072256233604) (lf 747682759421771784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 1098975077108449316) (lf 12148170899) (lf 12148170899)) (lf 65426915254343) (lf 3440961)) (node (node (lf 10182836931263069331460) (lf 129751499767816) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 3825639449) (lf 1585320401457348688) (lf 7084324422609508073488)) (node (node (lf 119309428007061) (lf 135249460641806) (lf 119309428007061) (lf 119309428007061)) (lf 1564847) (lf 7449976939) (lf 95667980976156))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 17181376568) (lf 103915728511117) (lf 103915728511117)) (lf 15772262603) (lf 3416479)) (node (node (lf 87420906365063) (lf 11007123492) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916265447589) (lf 1153040262869221412) (lf 103916265447589) (lf 103916265447589)) (lf 1108003719927611542) (lf 3457357)) (node (node (lf 47832447000599) (lf 1044931879700856840) (lf 47832447000599) (lf 47832447000599)) (lf 105565532881048) (lf 1990891) (lf 7896107262643771342864)) (node (node (lf 846763051944411276) (lf 135249863294996) (lf 846763051944411276) (lf 846763051944411276)) (lf 1153027620231151792) (lf 201218077802542) (lf 7084324430306089467934)))) (node (node (node (node (lf 1204359) (lf 8265060166213724373022) (lf 1204359) (lf 1204359)) (node (lf 125355869642884) (lf 17181098006) (lf 125355869642884) (lf 125355869642884)) (lf 12027736550504451858438) (lf 134706416615604)) (node (node (lf 11476770955) (lf 112162400469046) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221931) (lf 129756868477016) (lf 131403519221931) (lf 131403519221931)) (lf 1062970472097464460) (lf 3391773)) (node (node (lf 1225023080250851340) (lf 1044936279022436408) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101717107957911) (lf 140753059053672) (lf 101717107957911) (lf 101717107957911)) (lf 761939) (lf 3285391)) (node (node (lf 118209782145159) (lf 9003056017858387312648) (lf 118209782145159) (lf 118209782145159)) (lf 4094074925) (lf 9003074085041038983332) (lf 98966247473176))) (node (node (node (lf 13221568645) (lf 8264961094718503436332) (lf 13221568645) (lf 13221568645)) (node (lf 7046897703) (lf 17181212708) (lf 7046897703) (lf 7046897703)) (lf 48933166964745) (lf 7852597305)) (node (node (lf 95118293049483) (lf 1638472) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524526737) (lf 6789149506826970382372) (lf 97318524526737) (lf 97318524526737)) (lf 12396644407632368042000) (lf 3457325)) (node (node (lf 14161191059) (lf 666607517010395144) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1044943972181082182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 761885) (lf 6420151563962208682000)) (node (node (lf 48932092846101) (lf 7231862344203410636812) (lf 48932092846101) (lf 48932092846101)) (lf 4362592287) (lf 16577781959) (lf 86871887822876))) (node (node (node (lf 4764917767) (lf 100067235512366) (lf 4764917767) (lf 4764917767)) (node (lf 59926403964941) (lf 15973351534) (lf 59926403964941) (lf 59926403964941)) (lf 119310502125705) (lf 17181819070)) (node (node (lf 7527046286980775231620) (lf 1098963530357309448) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1089971177462849682) (lf 8560118002699601379364) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 103367511432038939215151126) (lf 3547567)) (node (node (lf 86321931657349) (lf 792723703497785352) (lf 86321931657349) (lf 86321931657349)) (lf 532537) (lf 140752589652184) (lf 95667175669776)) (node (node (lf 972878684850667668) (lf 1098975075632054286) (lf 972878684850667668) (lf 972878684850667668)) (lf 1441187619047702584) (lf 1941613) (lf 7527091322972686172188))) (node (node (node (lf 84122371432583) (lf 8265006135112823734324) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304812884133) (lf 127556503011396) (lf 130304812884133) (lf 130304812884133)) (lf 1679437) (lf 3178761)) (node (node (lf 10671497359) (lf 13154607172) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025317) (lf 972874287676063782) (lf 134702591025317) (lf 134702591025317)) (lf 53332287348761) (lf 3342673)) (node (node (lf 84023517546408279781031942) (lf 828737103596027912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11584834534455200006170) (lf 7047258181) (lf 117657408552976)) (node (node (lf 1302559) (lf 8560027921910960783380) (lf 1302559) (lf 1302559)) (lf 1459221259950293061) (lf 16040911023) (lf 7527055295275178770462)))) (node (node (node (node (lf 1409359877) (lf 117658348077086) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199943) (lf 91270471270436) (lf 30239724199943) (lf 30239724199943)) (lf 13490512007) (lf 16577880279)) (node (node (lf 7453250302387237781643) (lf 7527172407557188288576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 134155988795496) (lf 105015240155279) (lf 105015240155279)) (lf 13624729743) (lf 3408159)) (node (node (lf 97316511015049) (lf 1044953871208480856) (lf 97316511015049) (lf 97316511015049)) (node (lf 135802505339063) (lf 1044936275599687736) (lf 135802505339063) (lf 135802505339063)) (lf 1810635) (lf 3449251)) (node (node (lf 7896026202252887867526) (lf 6051207673089068548108) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 499757) (lf 7047274535) (lf 105563317338136))) (node (node (node (lf 11074183301) (lf 7896071249239915102252) (lf 11074183301) (lf 11074183301)) (node (lf 7046733833) (lf 11140726822) (lf 7046733833) (lf 7046733833)) (lf 44535120437257) (lf 1693418338057388088)) (node (node (lf 112709673787525) (lf 1671244) (lf 112709673787525) (lf 112709673787525)) (node (lf 105564995961004) (lf 8560036937906308562980) (lf 105564995961004) (lf 105564995961004)) (lf 12396644407632368042000) (lf 3359031)) (node (node (lf 7748434236364146507923) (lf 91268592222216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 1153049062452035672) (lf 3825655861) (lf 3825655861)) (lf 123160135041180) (lf 5829873768000938803216)) (node (node (lf 84122774184073) (lf 8560117989505461846028) (lf 84122774184073) (lf 84122774184073)) (lf 12953575607) (lf 860263) (lf 6715389547731715719196))) (node (node (node (lf 11208302727) (lf 109962840309806) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292621) (lf 107764488110136) (lf 97318390292621) (lf 97318390292621)) (lf 128106595131529) (lf 3162371)) (node (node (lf 25840603766799) (lf 10403037198) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 7305793448880598712356) (lf 64324987297813) (lf 64324987297813)) (lf 119311441649815) (lf 3260741)) (node (node (lf 702645114753925252) (lf 1153011673687425032) (lf 702645114753925252) (lf 702645114753925252)) (lf 101717107974297) (lf 17181712600) (lf 98965710602256)) (node (node (lf 253979) (lf 11812372500) (lf 253979) (lf 253979)) (lf 175926223011896) (lf 130307497500845) (lf 105563585773596))) (node (node (node (lf 110510650499205) (lf 112162266251316) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709976289488486564) (lf 13288210502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535388872717) (lf 3293453)) (node (node (lf 11745222795) (lf 15570526312) (lf 11745222795) (lf 11745222795)) (node (lf 134702322458773) (lf 140749300875302) (lf 134702322458773) (lf 134702322458773)) (lf 6510288921) (lf 3375457)) (node (node (lf 87421443301511) (lf 7305793433487435923464) (lf 87421443301511) (lf 87421443301511)) (lf 1548443) (lf 7852564517) (lf 85772107743256)) (node (node (lf 855771350710796430) (lf 828743700665794580) (lf 855771350710796430) (lf 855771350710796430)) (lf 1459221259950268420) (lf 16443662547) (lf 98966650126366))))) (node (node (node (node (node (lf 155653) (lf 105563719991326) (lf 155653) (lf 155653)) (node (lf 3557138469) (lf 11812388886) (lf 3557138469) (lf 3557138469)) (lf 1026932878649892996) (lf 1108019665060905138)) (node (node (lf 900799099506311300) (lf 7527136373262611120182) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 17181491270) (lf 1433647) (lf 1433647)) (lf 130305886871693) (lf 3457297)) (node (node (lf 6420178585566483398790) (lf 747687708499165220) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 1153049059096592422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123709622395033) (lf 3539297)) (node (node (lf 118209782161559) (lf 7969885227341442498568) (lf 118209782161559) (lf 118209782161559)) (lf 1466523) (lf 15638241445) (lf 6420241640352802766872))) (node (node (node (lf 4630618117) (lf 7084360466799689891884) (lf 4630618117) (lf 4630618117)) (node (lf 126455515504774) (lf 11006509092) (lf 126455515504774) (lf 126455515504774)) (lf 48933166964805) (lf 1112522164304265398)) (node (node (lf 42334217707533) (lf 117660629778496) (lf 42334217707533) (lf 42334217707533)) (node (lf 7010555477762724118670) (lf 17181802604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 15973564558) (lf 3195173)) (node (node (lf 96766755192972) (lf 76974940848136) (lf 96766755192972) (lf 96766755192972)) (node (lf 135801968418967) (lf 1153055657374416952) (lf 135801968418967) (lf 135801968418967)) (lf 120960373571738) (lf 3391869)) (node (node (lf 31337759301653) (lf 107761535320076) (lf 31337759301653) (lf 31337759301653)) (lf 12685058221) (lf 16040927463) (lf 112160387203096))) (node (node (node (lf 1006706695) (lf 117659287601196) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 12349472824) (lf 3154485291) (lf 3154485291)) (lf 48933703852041) (lf 208914457788476)) (node (node (lf 112710479093893) (lf 1835104) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 972874287541846052) (lf 1466419) (lf 1466419)) (lf 1761367) (lf 3350935)) (node (node (lf 83417800140907063963435012) (lf 9127460872) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655833) (lf 1153056760912593012) (lf 3825655833) (lf 3825655833)) (lf 53332555800657) (lf 86871082516496)) (node (node (lf 119309428007063) (lf 11812323342) (lf 119309428007063) (lf 119309428007063)) (lf 12819292319) (lf 128108541542600) (lf 6641611578635998052380))) (node (node (node (lf 11208417415) (lf 123156980039726) (lf 11208417415) (lf 11208417415)) (node (lf 103915728511141) (lf 129754720993336) (lf 103915728511141) (lf 103915728511141)) (lf 1044953874296258696) (lf 3260675)) (node (node (lf 87420906365067) (lf 738672804676984854) (lf 87420906365067) (lf 87420906365067)) (node (lf 99517816152213) (lf 9076689887159191650340) (lf 99517816152213) (lf 99517816152213)) (lf 972895731106496662) (lf 3227975)) (node (node (lf 1237015) (lf 1153012773199069192) (lf 1237015) (lf 1237015)) (lf 864792845495992472) (lf 1990885) (lf 7896071233846752313360)) (node (node (lf 1286173) (lf 127553281785876) (lf 1286173) (lf 1286173)) (lf 141300197695665) (lf 1957999) (lf 112160655638556)))) (node (node (node (node (lf 1138821) (lf 109961766567966) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 127553416003606) (lf 125905692565637) (lf 125905692565637)) (lf 1468229559387750471) (lf 16443654372)) (node (node (lf 1138699) (lf 112162400469046) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 16509747280) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1062970472097464516) (lf 3277079)) (node (node (lf 44531361898505) (lf 828753601303609382) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104703966975552176150) (lf 127555160834128) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1008925627905540248) (lf 3162479)) (node (node (lf 100615985488007) (lf 1044909887320621064) (lf 100615985488007) (lf 100615985488007)) (lf 4362575917) (lf 16443547845) (lf 95667712540696))) (node (node (node (lf 9463472261) (lf 98967589650476) (lf 9463472261) (lf 9463472261)) (node (lf 2617548809) (lf 130852890460196) (lf 2617548809) (lf 2617548809)) (lf 57729796874311) (lf 7986815033)) (node (node (lf 86321394720907) (lf 112163608428616) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959783715618958) (lf 17181868148) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 44535388905489) (lf 3375401)) (node (node (lf 1543675923) (lf 8707493781512778776584) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 1044942872669454404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510321693) (lf 3506557)) (node (node (lf 48932092846103) (lf 135249326424076) (lf 48932092846103) (lf 48932092846103)) (lf 1564735) (lf 16577847527) (lf 6346391615862070296604))) (node (node (node (lf 1543626759) (lf 7084360467899201519662) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 14496956504) (lf 11745452171) (lf 11745452171)) (lf 128106595147973) (lf 17181884654)) (node (node (lf 7526974222789667537028) (lf 828747552714588168) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308936883) (lf 1107982276363206692) (lf 16308936883) (lf 16308936883)) (lf 48934106488855) (lf 3473729)) (node (node (lf 86321931657363) (lf 135249057988616) (lf 86321931657363) (lf 86321931657363)) (lf 466997) (lf 1585320401457315920) (lf 94567664025616)) (node (node (lf 119309428007049) (lf 17181032462) (lf 119309428007049) (lf 119309428007049)) (lf 1564831) (lf 16040960235) (lf 7527082315773431414812))) (node (node (node (lf 1677860873) (lf 7527136372163099492404) (lf 1677860873) (lf 1677860873)) (node (lf 130304812916909) (lf 108864805060676) (lf 130304812916909) (lf 130304812916909)) (lf 13758980235) (lf 3449251)) (node (node (lf 96216999387271) (lf 11141341222) (lf 96216999387271) (lf 96216999387271)) (node (lf 103916265447573) (lf 9003056033251550101540) (lf 103916265447573) (lf 103916265447573)) (lf 1777753) (lf 3178833)) (node (node (lf 47832447049751) (lf 1062946278210371592) (lf 47832447049751) (lf 47832447049751)) (lf 516157) (lf 133056612319460) (lf 109960827043856)) (node (node (lf 990878240020267148) (lf 17181081620) (lf 990878240020267148) (lf 990878240020267148)) (lf 1153027620231119024) (lf 1958123) (lf 7527046288075924013086)))) (node (node (node (node (lf 1204363) (lf 112160789856286) (lf 1204363) (lf 1204363)) (node (lf 125356406513796) (lf 1098975076168925206) (lf 125356406513796) (lf 125356406513796)) (lf 1468229559387742214) (lf 16443539636)) (node (node (lf 13624254603) (lf 1490998) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155303) (lf 134154915053656) (lf 105015240155303) (lf 105015240155303)) (lf 8707854107422429315212) (lf 3490077)) (node (node (lf 1225023080250851336) (lf 1071957876786708536) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135802102669491) (lf 140753864360052) (lf 135802102669491) (lf 135802102669491)) (lf 778315) (lf 3482023)) (node (node (lf 6715326495144419672198) (lf 1153049057083326472) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094074909) (lf 7449944167) (lf 98966247473176))) (node (node (node (lf 10000375941) (lf 100067101294636) (lf 10000375941) (lf 10000375941)) (node (lf 7046750217) (lf 11812519974) (lf 7046750217) (lf 7046750217)) (lf 57729259986953) (lf 7852466233)) (node (node (lf 112711552835723) (lf 117661166649416) (lf 112711552835723) (lf 112711552835723)) (node (lf 106114751783057) (lf 7231871364596804927524) (lf 106114751783057) (lf 106114751783057)) (lf 1513254010118275088) (lf 3359023)) (node (node (lf 12013723795) (lf 82472499068936) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8560262136579375169606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305037) (lf 83572547584016)) (node (node (lf 48932092846089) (lf 7305649320498383061004) (lf 48932092846089) (lf 48932092846089)) (lf 4228309039) (lf 16577781927) (lf 7895918118056491204636))) (node (node (node (lf 4765048839) (lf 7527136368864564609070) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 16376004724) (lf 59926403915789) (lf 59926403915789)) (lf 128106595147913) (lf 16510730430)) (node (node (lf 7527046286980976582788) (lf 1107970729612066824) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1482805) (lf 9002839860469435924516) (lf 1482805) (lf 1482805)) (lf 119311441748167) (lf 3178821)) (node (node (lf 99516339658901) (lf 6789140484234552836104) (lf 99516339658901) (lf 99516339658901)) (lf 4362543129) (lf 15101296856) (lf 95667175669776)) (node (node (lf 972878684850667656) (lf 82473304375316) (lf 972878684850667656) (lf 972878684850667656)) (lf 1441187619047702584) (lf 7315497005) (lf 100066027552796))) (node (node (node (lf 110510650499207) (lf 105565196386356) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739076749) (lf 129755526299716) (lf 130303739076749) (lf 130303739076749)) (lf 44535388921925) (lf 3211529)) (node (node (lf 11745239183) (lf 13288824902) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025301) (lf 1044931881714122790) (lf 134702591025301) (lf 134702591025301)) (lf 5973401673) (lf 3424599)) (node (node (lf 87421443301523) (lf 8560117987306438590472) (lf 87421443301523) (lf 87421443301523)) (lf 1564861) (lf 7047258149) (lf 123154966773776)) (node (node (lf 10551816850382935736334) (lf 882802293920530452) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1459208065542299652) (lf 16040911023) (lf 95668115193886)))) (node (node (node (node (lf 2483101701) (lf 123155906297886) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 11812503588) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 14430036103) (lf 16577880247)) (node (node (lf 1155085) (lf 109964048269376) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 135255500439656) (lf 131403519221903) (lf 131403519221903)) (lf 16040681615) (lf 3440927)) (node (node (lf 97316510998665) (lf 1071975468972752984) (lf 97316510998665) (lf 97316510998665)) (node (lf 101717107859607) (lf 1098979471933440056) (lf 101717107859607) (lf 101717107859607)) (lf 1810587) (lf 3539321)) (node (node (lf 7896026205551489900678) (lf 8707538819708075819020) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 499741) (lf 7449927751) (lf 109961363914776))) (node (node (node (lf 13221666949) (lf 105564659515436) (lf 13221666949) (lf 13221666949)) (node (lf 7046897673) (lf 118758396592166) (lf 7046897673) (lf 7046897673)) (lf 57730333745221) (lf 1693417238545760312)) (node (node (lf 95118293082253) (lf 8265105227498765598796) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318457409680) (lf 9002758795676143108132) (lf 97318457409680) (lf 97318457409680)) (lf 16309215443) (lf 3424567)) (node (node (lf 1220629) (lf 11812274184) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 1153055659521900632) (lf 35737953558553) (lf 35737953558553)) (lf 6510338135) (lf 6641530507245635469328)) (node (node (lf 101715094462613) (lf 8707691942095406694412) (lf 101715094462613) (lf 101715094462613)) (lf 12953575599) (lf 860233) (lf 7084324429206577840156))) (node (node (node (lf 13355786375) (lf 109962840309806) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577771) (lf 108863999754296) (lf 130304007577771) (lf 130304007577771)) (lf 128107668906121) (lf 3187075)) (node (node (lf 25840603750411) (lf 738675560569667598) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 7969876235535350530084) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 135804250415255) (lf 3293509)) (node (node (lf 810733705035423890) (lf 792724803009429512) (lf 810733705035423890) (lf 810733705035423890)) (lf 106115288719513) (lf 843877) (lf 100065222246416)) (node (node (lf 1286299) (lf 101165002326036) (lf 1286299) (lf 1286299)) (lf 106115691389105) (lf 130307833233612) (lf 105563585773596))) (node (node (node (lf 110511187370117) (lf 112162266251316) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707655931444491223180) (lf 118760544075846) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 59928820162573) (lf 3162383)) (node (node (lf 96217938911367) (lf 15838961772) (lf 96217938911367) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 8560118003799113007142) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5973286937) (lf 3408225)) (node (node (lf 100615985504407) (lf 882780299124572168) (lf 100615985504407) (lf 100615985504407)) (lf 1564851) (lf 6778560549) (lf 85772107743256)) (node (node (lf 87421510402190) (lf 9002893894868871446548) (lf 87421510402190) (lf 87421510402190)) (lf 125907840344261) (lf 16443662515) (lf 98966650126366))))) (node (node (node (node (node (lf 155659) (lf 7896071241543333707806) (lf 155659) (lf 155659)) (node (lf 10773348927599370608644) (lf 101165136543766) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 125357748953220) (lf 2007157)) (node (node (lf 900803497552822404) (lf 105565330604086) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049777679) (lf 14496235600) (lf 61026049777679) (lf 61026049777679)) (lf 130306960629957) (lf 3195157)) (node (node (lf 1187857) (lf 828752501791981604) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 1044936280431722552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123159866687688) (lf 3309923)) (node (node (lf 100615985488019) (lf 8560181037701221892104) (lf 100615985488019) (lf 100615985488019)) (lf 1400987) (lf 16443613413) (lf 94568200896536))) (node (node (node (lf 2483200005) (lf 7527082324569524437036) (lf 2483200005) (lf 2483200005)) (node (lf 126456052375686) (lf 118758262374436) (lf 126456052375686) (lf 126456052375686)) (lf 57729259987013) (lf 7986913385)) (node (node (lf 24740957888517) (lf 123158187999296) (lf 24740957888517) (lf 24740957888517)) (node (lf 8781505959783715651750) (lf 135255903092846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15973531790) (lf 3309861)) (node (node (lf 96766755192968) (lf 6789032397843495747592) (lf 96766755192968) (lf 96766755192968)) (node (lf 135802505322663) (lf 891820483728162884) (lf 135802505322663) (lf 135802505322663)) (lf 1810525) (lf 3416479)) (node (node (lf 48929945346069) (lf 9395896332) (lf 48929945346069) (lf 48929945346069)) (lf 12685058205) (lf 16577798375) (lf 1245208))) (node (node (node (lf 1543577607) (lf 1409068) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 13154779204) (lf 11745468587) (lf 11745468587)) (lf 57729796874249) (lf 17249001711)) (node (node (lf 112711552835717) (lf 10402988040) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 1044931881579905060) (lf 3691421747) (lf 3691421747)) (lf 48934106587207) (lf 3375425)) (node (node (lf 10182836931263069331474) (lf 118756383326216) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 35737953542169) (lf 12986944728738600517712) (lf 86871082516496)) (node (node (lf 101715094446217) (lf 9530114062) (lf 101715094446217) (lf 101715094446217)) (lf 1564855) (lf 15638249672) (lf 7527055294175667142684))) (node (node (node (lf 13355901063) (lf 1425454) (lf 13355901063) (lf 13355901063)) (node (lf 97318390243469) (lf 134152767569976) (lf 97318390243469) (lf 97318390243469)) (lf 1044953874296242312) (lf 3326211)) (node (node (lf 96216999387275) (lf 738675561106538518) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322573477) (lf 1153030367264423972) (lf 134702322573477) (lf 134702322573477)) (lf 1108004270019068054) (lf 3260743)) (node (node (lf 30238650343447) (lf 828759097586679816) (lf 30238650343447) (lf 30238650343447)) (lf 101717040857240) (lf 1925351) (lf 105562780467216)) (node (node (lf 10478164998020038606868) (lf 129752305074196) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 869299194305118384) (lf 201218077835366) (lf 1277980)))) (node (node (node (node (lf 1204357) (lf 112160789856286) (lf 1204357) (lf 1204357)) (node (lf 98967590576260) (lf 129752439291926) (lf 98967590576260) (lf 98967590576260)) (lf 1468220762355195910) (lf 134706416615604)) (node (node (lf 1006739467) (lf 7896125297933001785398) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510375) (lf 2097232) (lf 97318524510375) (lf 97318524510375)) (lf 990904631520952460) (lf 3424537)) (node (node (lf 44531361882121) (lf 1044926383417786406) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 134152230699088) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 123159866572952) (lf 3211631)) (node (node (lf 118208171532423) (lf 8560262102494514708488) (lf 118208171532423) (lf 118208171532423)) (lf 4362575901) (lf 16443547813) (lf 6715425574329711493144))) (node (node (node (lf 10000343173) (lf 7084369473998944649260) (lf 10000343173) (lf 10000343173)) (node (lf 7046750245) (lf 134151425392676) (lf 7046750245) (lf 7046750245)) (lf 44535120453641) (lf 7986683961)) (node (node (lf 95117487743115) (lf 112163608428616) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 17181884534) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 53331750395921) (lf 3424553)) (node (node (lf 10134659219) (lf 78074452492296) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8560262135479863541828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 761933) (lf 3539325)) (node (node (lf 31337759285257) (lf 17181016076) (lf 31337759285257) (lf 31337759285257)) (lf 4362592311) (lf 16040911047) (lf 6641539521041959993372))) (node (node (node (lf 2617368583) (lf 98967723868206) (lf 2617368583) (lf 2617368583)) (node (lf 1053937981860438154) (lf 15570698344) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 110514274869385) (lf 140753999085758)) (node (node (lf 7527046280383705464964) (lf 972862740790706184) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 140749300858916) (lf 12282388627) (lf 12282388627)) (lf 65426915254295) (lf 3506497)) (node (node (lf 99516071190675) (lf 17180983304) (lf 99516071190675) (lf 99516071190675)) (lf 3825639449) (lf 1585320401323098192) (lf 94567664025616)) (node (node (lf 828746454143238280) (lf 972874286065451022) (lf 828746454143238280) (lf 828746454143238280)) (lf 1581121) (lf 16040943787) (lf 98966515908636))) (node (node (node (lf 4899151881) (lf 105565196386356) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577741) (lf 13153992772) (lf 130304007577741) (lf 130304007577741)) (lf 1925323) (lf 3514795)) (node (node (lf 9731956871) (lf 1441947) (lf 9731956871) (lf 9731956871)) (node (lf 134702859493557) (lf 1153049058962374692) (lf 134702859493557) (lf 134702859493557)) (lf 53332287348809) (lf 3211601)) (node (node (lf 84023517438318590189256710) (lf 1098975075229401096) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 516147) (lf 1876069) (lf 112159850332176)) (node (node (lf 990895282651873428) (lf 7231862348601457147924) (lf 990895282651873428) (lf 990895282651873428)) (lf 1153027620096901296) (lf 16040943791) (lf 94568603549726)))) (node (node (node (node (lf 80273610948740) (lf 117658348077086) (lf 80273610948740) (lf 80273610948740)) (node (lf 1368103) (lf 828744800177422358) (lf 1368103) (lf 1368103)) (lf 14430052551) (lf 2023543)) (node (node (lf 11476787339) (lf 117659958689846) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 135254426697816) (lf 97318524477583) (lf 97318524477583)) (lf 1062970472097415308) (lf 3522845)) (node (node (lf 79724190736521) (lf 1044943975603830854) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015777091751) (lf 9002893914660080746552) (lf 105015777091751) (lf 105015777091751)) (lf 12765570287955020955674) (lf 3252619)) (node (node (lf 7895918115861830975622) (lf 78074720927756) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 499765) (lf 7986815079) (lf 7084369463003828371480))) (node (node (node (lf 11074117765) (lf 7527136367765052981292) (lf 11074117765) (lf 11074117765)) (node (lf 3825508361) (lf 101166210285606) (lf 3825508361) (lf 3825508361)) (lf 48933703852101) (lf 7047159865)) (node (node (lf 86321394720901) (lf 123158724870216) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751766673) (lf 7305658340891777351716) (lf 106114751766673) (lf 106114751766673)) (lf 1513262256791060496) (lf 3457327)) (node (node (lf 14161207443) (lf 675614716265152520) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 9002983994349209714758) (lf 1515577) (lf 1515577)) (lf 15101304989) (lf 7895891089861657165840)) (node (node (lf 10330573028832560988180) (lf 7969732107153134878732) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 4228309023) (lf 15503777959) (lf 86871887822876))) (node (node (node (lf 9597689991) (lf 105564793733166) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856059404) (lf 16510222454) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 128107668906181) (lf 17248821441)) (node (node (lf 1171471) (lf 10403020812) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 9076626836764408348708) (lf 64324987412501) (lf 64324987412501)) (lf 119311441748119) (lf 3195205)) (node (node (lf 99516071190661) (lf 8560027915313891016712) (lf 99516071190661) (lf 99516071190661)) (lf 466969) (lf 140752589652184) (lf 7527082309176361648144)) (node (node (lf 972878684850651272) (lf 675621313334919188) (lf 972878684850651272) (lf 972878684850651272)) (lf 175926223028284) (lf 13429720636300764741676) (lf 100066027552796))) (node (node (node (lf 110511187370119) (lf 109963242962996) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812884109) (lf 135253084520516) (lf 130304812884109) (lf 130304812884109)) (lf 51132727140421) (lf 3326217)) (node (node (lf 96217938911371) (lf 1269840) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996881045) (lf 1062946280223637542) (lf 103915996881045) (lf 103915996881045)) (lf 5973401625) (lf 3359067)) (node (node (lf 100615582834835) (lf 8707691939896383438856) (lf 100615582834835) (lf 100615582834835)) (lf 1548467) (lf 7315693637) (lf 1179664)) (node (node (lf 10551960982613777399830) (lf 96766956011540) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 11953940561512800755716) (lf 1958063) (lf 95668115193886)))) (node (node (node (node (lf 4630585349) (lf 6715398563727063498796) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 101166076067876) (lf 100617059360903) (lf 100617059360903)) (lf 1035945575462789254) (lf 16577781975)) (node (node (lf 24740957888523) (lf 109964048269376) (lf 24740957888523) (lf 24740957888523)) (node (lf 96218744414351) (lf 17181769832) (lf 96218744414351) (lf 96218744414351)) (lf 16040648847) (lf 3473695)) (node (node (lf 792713258540826760) (lf 1108013062084804712) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 135802102669479) (lf 1153040264211398712) (lf 135802102669479) (lf 135802102669479)) (lf 1728715) (lf 3187075)) (node (node (lf 7896026205551422750854) (lf 90169349013516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953559221) (lf 7986798663) (lf 7896107267041817853976))) (node (node (node (lf 13221798021) (lf 109962706092076) (lf 13221798021) (lf 13221798021)) (node (lf 1333122668064718856) (lf 127554489745446) (lf 1333122668064718856) (lf 1333122668064718856)) (lf 48933166948361) (lf 208914994790492)) (node (node (lf 112710479126669) (lf 123158993305676) (lf 112710479126669) (lf 112710479126669)) (node (lf 864788446912544912) (lf 1153012775078117412) (lf 864788446912544912) (lf 864788446912544912)) (lf 14430134419) (lf 3359035)) (node (node (lf 29139004465171) (lf 101164197019656) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543159) (lf 1153056759033544792) (lf 4362543159) (lf 4362543159)) (lf 6510338079) (lf 7084252365015470014480)) (node (node (lf 119307280507029) (lf 1153051256375050252) (lf 119307280507029) (lf 119307280507029)) (lf 12953575583) (lf 128108541542600) (lf 7527046286976412385308))) (node (node (node (lf 10134610055) (lf 112161863598126) (lf 10134610055) (lf 10134610055)) (node (lf 95119232770189) (lf 12348686392) (lf 95119232770189) (lf 95119232770189)) (lf 1044953874296258756) (lf 3195139)) (node (node (lf 9961376916589078724614) (lf 1044920335231418382) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 101716973740197) (lf 8560172045895129923620) (lf 101716973740197) (lf 101716973740197)) (lf 135804116164807) (lf 3342661)) (node (node (lf 810731505810817156) (lf 6789149491433807593480) (lf 810731505810817156) (lf 810731505810817156)) (lf 106115288703129) (lf 1594336947366314084) (lf 100065222246416)) (node (node (lf 1302683) (lf 107762072190996) (lf 1302683) (lf 1302683)) (lf 141300197744825) (lf 130307833233580) (lf 109961632350236))) (node (node (node (lf 110511187435657) (lf 117659824472116) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488486540) (lf 127556637229126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 59928551661581) (lf 3211535)) (node (node (lf 10671480967) (lf 16375832692) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 1153022670817132582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123709622509769) (lf 3440993)) (node (node (lf 118208171548823) (lf 7969876220142187741192) (lf 118208171548823) (lf 118208171548823)) (lf 1564843) (lf 15906709733) (lf 6420178589958019465240)) (node (node (lf 104464276209814) (lf 1098959680724140052) (lf 104464276209814) (lf 104464276209814)) (lf 112713432342661) (lf 16577880275) (lf 7527091324072197799966))))) (node (node (node (node (node (lf 1161938600137375748) (lf 105563719991326) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 99517413499013) (lf 108861718052886) (lf 99517413499013) (lf 99517413499013)) (lf 125358017388676) (lf 958579)) (node (node (lf 900803498022609030) (lf 105565330604086) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11142112669538808283150) (lf 15570108496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 130305886822541) (lf 3277077)) (node (node (lf 9346855575561) (lf 1044925283906158628) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 140749837828152) (lf 1499191) (lf 1499191)) (lf 123159866687640) (lf 3244397)) (node (node (lf 118208171532435) (lf 8707754990291166740488) (lf 118208171532435) (lf 118208171532435)) (lf 855787295240175770) (lf 15906676933) (lf 94568200896536))) (node (node (node (lf 4630683653) (lf 98967589650476) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 127554355527716) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 40136939708425) (lf 7986913369)) (node (node (lf 42334217805837) (lf 1572928) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781442908838841073806) (lf 17181818990) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 130855441318030) (lf 3326245)) (node (node (lf 96766755176584) (lf 7305541231908302716936) (lf 96766755176584) (lf 96766755176584)) (node (lf 135801968320663) (lf 8560181070686570725444) (lf 135801968320663) (lf 135801968320663)) (lf 6510321741) (lf 3441021)) (node (node (lf 31337759301641) (lf 127552744914956) (lf 31337759301641) (lf 31337759301641)) (lf 12684992669) (lf 15638257863) (lf 117657945423896))) (node (node (node (lf 2617319431) (lf 117659287601196) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 13288996934) (lf 11611234443) (lf 11611234443)) (lf 57730333745161) (lf 17249001663)) (node (node (lf 112711552966797) (lf 738675560167014408) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 1062946280089419812) (lf 12282405043) (lf 12282405043)) (lf 52232775721031) (lf 3408193)) (node (node (lf 10182836929063844724740) (lf 127552476479496) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 4362543157) (lf 1585320401457348696) (lf 6641602564839673528336)) (node (node (lf 119307280490633) (lf 127552879132686) (lf 119307280490633) (lf 119307280490633)) (lf 12819226783) (lf 15638233288) (lf 95667980976156))) (node (node (node (lf 13356032135) (lf 7084369478396991160372) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 135252279214136) (lf 130304007577765) (lf 130304007577765)) (lf 1679563) (lf 3350935)) (node (node (lf 9731956875) (lf 1044920335768289302) (lf 9731956875) (lf 9731956875)) (node (lf 134702322573461) (lf 8560262117887677497380) (lf 134702322573461) (lf 134702322573461)) (lf 1108004270018969750) (lf 3342663)) (node (node (lf 47830836387863) (lf 972874285662797832) (lf 47830836387863) (lf 47830836387863)) (lf 105565532897432) (lf 1990887) (lf 109960827043856)) (node (node (lf 10478164998020038606860) (lf 134150351650836) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1153027620231151800) (lf 1648378493627318318) (lf 117658213859356)))) (node (node (node (node (lf 1138823) (lf 7896125284738862252062) (lf 1138823) (lf 1138823)) (node (lf 125356406571173) (lf 135249997512726) (lf 125356406571173) (lf 125356406571173)) (lf 1468229558448218118) (lf 16443654324)) (node (node (lf 9597722763) (lf 8265060179407863906358) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 127557845188696) (lf 97318524510351) (lf 97318524510351)) (lf 1062962225558880396) (lf 3375389)) (node (node (lf 1224988445433233416) (lf 1071947981182058534) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957927) (lf 140751985311832) (lf 101717107957927) (lf 101717107957927)) (lf 778333) (lf 3244399)) (node (node (lf 118209782210711) (lf 8707908112678497615880) (lf 118209782210711) (lf 118209782210711)) (lf 532541) (lf 15369543845) (lf 7084360455804573614104))) (node (node (node (lf 11074084997) (lf 100067101294636) (lf 11074084997) (lf 11074084997)) (node (lf 3825524745) (lf 135250937036836) (lf 3825524745) (lf 3825524745)) (lf 57730333745223) (lf 7852597337)) (node (node (lf 112709673787531) (lf 117661166649416) (lf 112709673787531) (lf 112709673787531)) (node (lf 106114751783085) (lf 792724804888477732) (lf 106114751783085) (lf 106114751783085)) (lf 53331750363153) (lf 3457321)) (node (node (lf 12013707411) (lf 81372987424776) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 972886377069412422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241755165) (lf 3383707)) (node (node (lf 48929945329673) (lf 6125057699778824273932) (lf 48929945329673) (lf 48929945329673)) (lf 4362592303) (lf 16040911015) (lf 7526983236581629083676))) (node (node (node (lf 4764852231) (lf 98967723868206) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 15839133804) (lf 1417261) (lf 1417261)) (lf 128107668906183) (lf 17181884606)) (node (node (lf 7527046286980976582794) (lf 1044920334828765192) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308953267) (lf 7969822192339821985828) (lf 16308953267) (lf 16308953267)) (lf 65426780905495) (lf 3522881)) (node (node (lf 99516339626131) (lf 6125057697579801018376) (lf 99516339626131) (lf 99516339626131)) (lf 4362543129) (lf 141302345474265) (lf 6715398548333900709904)) (node (node (lf 972861642219094152) (lf 1044931880103510030) (lf 972861642219094152) (lf 972861642219094152)) (lf 1441187619047702584) (lf 1071986469458493610) (lf 98966515908636))) (node (node (node (lf 79791760533807327459983364) (lf 7896071253637961613364) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 118760409858116) (lf 103915460010125) (lf 103915460010125)) (lf 1663115) (lf 3547567)) (node (node (lf 96217938927759) (lf 12349300792) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973625493) (lf 828759099599945766) (lf 101716973625493) (lf 101716973625493)) (lf 6510288983) (lf 3244369)) (node (node (lf 84023517546404981246148614) (lf 140749300629512) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 516139) (lf 7315726437) (lf 112159850332176)) (node (node (lf 990895282651873420) (lf 7969732111551181389844) (lf 990895282651873420) (lf 990895282651873420)) (lf 1613893) (lf 1958119) (lf 94568603549726)))) (node (node (node (node (lf 1089541) (lf 1294366) (lf 1089541) (lf 1089541)) (node (lf 3691372583) (lf 8707908120375079010326) (lf 3691372583) (lf 3691372583)) (lf 15503794375) (lf 7986667575)) (node (node (lf 13624270987) (lf 123157516910646) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221927) (lf 17181638744) (lf 131403519221927) (lf 131403519221927)) (lf 16040681671) (lf 3359007)) (node (node (lf 97316511015053) (lf 127553751547984) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015777091735) (lf 891813886658396216) (lf 105015777091735) (lf 105015777091735)) (lf 1810643) (lf 3424633)) (node (node (lf 7896026205551489900690) (lf 6051198665889813790732) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4094009373) (lf 7047274567) (lf 100065759117336))) (node (node (node (lf 13221601413) (lf 105564659515436) (lf 13221601413) (lf 13221601413)) (node (lf 7046897701) (lf 107763280150566) (lf 7046897701) (lf 7046897701)) (lf 57729796874309) (lf 1693418338862694456)) (node (node (lf 95117487743109) (lf 117661435084876) (lf 95117487743109) (lf 95117487743109)) (node (lf 864788446912544912) (lf 7969741127546529169444) (lf 864788446912544912) (lf 864788446912544912)) (lf 1513262256791027728) (lf 3424565)) (node (node (lf 14161436819) (lf 90169080578056) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 1044953867785797712) (lf 35737953558581) (lf 35737953558581)) (lf 14832738461) (lf 83572547584016)) (node (node (lf 10330573028832560988168) (lf 8560027917512914272268) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 4228243487) (lf 1908841) (lf 6641602571436743295004))) (node (node (node (lf 10134560903) (lf 105564793733166) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292645) (lf 2097328) (lf 97318390292645) (lf 97318390292645)) (lf 119310502109321) (lf 17248813248)) (node (node (lf 17043571204107) (lf 1044920335097200652) (lf 17043571204107) (lf 17043571204107)) (node (lf 64325255864341) (lf 1153022670682914852) (lf 64325255864341) (lf 64325255864341)) (lf 135804250415303) (lf 3227973)) (node (node (lf 99516339626117) (lf 9002749773083725561864) (lf 99516339626117) (lf 99516339626117)) (lf 106115288719541) (lf 17181712604) (lf 98965710602256)) (node (node (lf 237595) (lf 90169885884436) (lf 237595) (lf 237595)) (lf 175926223028280) (lf 130307900154029) (lf 7527136358968959959068))) (node (node (node (lf 84122371432581) (lf 109963242962996) (lf 84122371432581) (lf 84122371432581)) (node (lf 6936768500368374268044) (lf 17181474884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 59928820162629) (lf 3244301)) (node (node (lf 10671480971) (lf 14496784472) (lf 10671480971) (lf 10671480971)) (node (lf 134702859460773) (lf 1098975077242667046) (lf 134702859460773) (lf 134702859460773)) (lf 6510288969) (lf 3318163)) (node (node (lf 118207768879251) (lf 1153022668803866632) (lf 118207768879251) (lf 118207768879251)) (lf 1548459) (lf 7852564549) (lf 8265105194513416765456)) (node (node (lf 10551960982613777399822) (lf 1044931880506163220) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1459221259681832964) (lf 16577896691) (lf 7084360459103108497438)))) (node (node (node (node (lf 1409392645) (lf 95669054717996) (lf 1409392645) (lf 1409392645)) (node (lf 100067236438150) (lf 107763145932836) (lf 100067236438150) (lf 100067236438150)) (lf 1646665) (lf 16577781943)) (node (node (lf 24740957921293) (lf 112163071557696) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971407) (lf 134156257230956) (lf 131403384971407) (lf 131403384971407)) (lf 15973564614) (lf 3522847)) (node (node (lf 79724123619464) (lf 1099009161364930670) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669463) (lf 8707908139066776682552) (lf 135802102669463) (lf 135802102669463)) (lf 1728667) (lf 3219847)) (node (node (lf 1253401) (lf 11812306956) (lf 1253401) (lf 1253401)) (lf 12953559213) (lf 7986798631) (lf 109961363914776))) (node (node (node (lf 7231862348606289805445) (lf 109962706092076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1333122668064702472) (lf 135251071254566) (lf 1333122668064702472) (lf 1333122668064702472)) (lf 57729259970569) (lf 208914994790460)) (node (node (lf 112711552868493) (lf 123159664394326) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995960976) (lf 828759099465728036) (lf 105564995960976) (lf 105564995960976)) (lf 16309182611) (lf 3391803)) (node (node (lf 29139004497941) (lf 107761266884616) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655833) (lf 1153055660595642472) (lf 3825655833) (lf 3825655833)) (lf 6376054815) (lf 85771570872336)) (node (node (lf 101715094462601) (lf 90169483231246) (lf 101715094462601) (lf 101715094462601)) (lf 1581247) (lf 15638249700) (lf 94568469331996))) (node (node (node (lf 11208351879) (lf 8265060175009817395246) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 118759604551736) (lf 130303739125925) (lf 130303739125925)) (lf 972888033719779464) (lf 3219847)) (node (node (lf 9961448974183116652550) (lf 10403086356) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740181) (lf 7969885242734605287460) (lf 101716973740181) (lf 101716973740181)) (lf 135804116066455) (lf 3162439)) (node (node (lf 810733704834072708) (lf 8560036922513145774088) (lf 810733704834072708) (lf 810733704834072708)) (lf 864792845495992472) (lf 1892581) (lf 7527136352371890192400)) (node (node (lf 1269907) (lf 108861583835156) (lf 1269907) (lf 1269907)) (lf 141300197744817) (lf 130307833036972) (lf 109961632350236))) (node (node (node (lf 684626317392527492) (lf 123157382692916) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707709974640019669132) (lf 134153707094086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 100344827939109294114947084) (lf 3244303)) (node (node (lf 11745222791) (lf 16510050422) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 1153040263003439142) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123709622509721) (lf 3490145)) (node (node (lf 100615582834823) (lf 8560172030501967134728) (lf 100615582834823) (lf 100615582834823)) (lf 1564827) (lf 16443580645) (lf 86871619387416)) (node (node (lf 104464276209806) (lf 90170020102166) (lf 104464276209806) (lf 104464276209806)) (lf 125358017413317) (lf 16577880243) (lf 100066161770526))))))
set_option maxRecDepth 524288 in
private def p21245 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x143420a8506985310440b6868b0dc9309e0e08057010930962d8833180b61072197c32f06f60cc2611c02b022a2ff2610c57f0b85307e1df8b768cff1c5433f4c1d801a00240c9471180120652345c7110d150c1622d808686030c141ba8300983710542704b9180ce2e425cdc3c9173530661c783991045305e015807f001e03320cdc19b13b606bc52f419b835a06cc4f04197833600440cb4c15982a305c513823514c1305e11c823b143930564a3893d046e24da609c035041930461d8853d178d184e1aa83510f1d183e23384a08bc3184c2b1860e8bbf17842b085de981f14b40518bcb0ba6095439486b18e261ac2606c4a5093e025c0814c0b84860a2a604c08f019107fe1bc837303fd301e07b8014980b0f0c1e3822698070f041944c01825a06525ffc08f02052ff604780cc97f70e1c5fcc5ff05a12dae0ee8b6b0a452fde2d9822697eb14cc2a94bc387762f0a5f9c55317e3146424f4bef8a66101a360c3710da21b0235dc7190d752fb62c5840697d709e4140824701952e761e38b9c83df076c0f74be9848e00525f3c8d10c4e233236fc3bb07c9196e32d86df081d2f962d0840e97b7014c2084a47858e0e1a522c30306d1269e01d8158912f16bc2b547d58b5e0164111472380aa2f5238bc6090ead1bc65f186ea8ccf1b7c38e86708b2b115c25ac0310809120e2a0865684c316142ed8261090a121c2ee824f08e2120c2a086550c8a2f6c2a986130c16159c2ca82670bea17ec15f810511f20b4c47a88d511d212d401085730de2199c10245fb88aa16f22cac38506f209dc178863d11fe23bc31588f88907121c06385850cae0efc1cf864517b60e142ca85fb07ca09dc241803d042517ee1f185fa8c7b168c2df45fb91fe23dc31688ee8b2b0e141c181df0cae0e7c1df85850c0a1744275861309060f9413382fb007605642028501037a0cb44778341112e1f5444a853b0c79120e1cf82f107c609da130c5850bb61774324848317b20984135825b070e12262fd860a84c316142ed848317b2192432282610bba093c2448377048a097c23385948cd30ebc1e8463d8a6218f439186690df6151a31ec5310c7919ae1c683d28c6f1c9c31b859f8cd61c5a2cac48d0a66195c309860b07ca0d5c16982f316ee159c11085bf0a0e1434261841f082a167c4ec8a45143629544cf8a47003e15c42ca8be48b3f269c53e8a3d144e29c454d859f004215ec5f2c20508161a845f1c71d0dbd2f7650d8a4d045a28ca5ecc51b0a421232244c4830c9216142ed85dd0912161413883870bf60b94306448984ee0e7c5d38656890716142ed85dd04da120c24488ed17b117e603384a084c3161432282610c16159c2df827591fe23dc31488f884c319242c285dd0bb62f7413684830912098413a85530a460e1c32b85f907ca0b843064bdd8c9219142c285db0bba2f742b385fb0d3e14cc32b839f070e096c2df8bde97c315c421b83f497bf292c526862914a92f762c2860a97b71614240848517b3182c5ebc5f90a452f56122809502052f4e096815881a70f2c32840cf819e002c0694b5987862d625e3cbc70a8d2f46310864e979f07641da816503e92f361d78bb097970e642e98642979315245e3c3d5178b1bfc38086cc83fb07740fe4bc3848a0abc15446f38caa13461df865082c31344379869a82b7056c006816087db00bc1f5c58d05e2084a044c3ed06e60faa043c0890012021a5e0c057010d197e01d84008cbb001c32f865c8d1b1c643464bbf8792194a5dec58107fd2eee18d8224977316a41114bb7812a0a740814bb5859e0e1a5d9c2c706552ec61c783d4975f004c0ca471f825a0662342c71f0d091c2e38e870a975b163c01e84028db71bdc36d46a38e3e1a8a5d5c5f70c451a9e09783868ccf199c353409983c202625d4c293051a0e1a5d3c5330d3f119c246466f8d3e152433787029743004c0ce469797421a5a5d2c2270b5e16cc3294ba38b660892340c5350d012e8639786f8973f127453c4b9d83ba04040ff4b8983b62e225cdc5f50ca12e662da8226972f0e7c1f346778e2a19da5c3c1db170d1a1e38886868e0f1c543834b958bee182a5c9c53309191b5638f86d4972316d41124b8f8e0e1c5436b4b8d8d221bea5c5cb510df51bce33586f2971314dc5c3c3a103dd031e29b80c6970b18241ca8640970709141524b818b4a16f22e3c5c70c5e18c452f45c794c218cc54745c58b8a157c2e34b7f94ca2a4c31a8a9896fb19b43954b7b80d624ea5bccb5116e30e4c5b84b7786ba1a4a5bac38105592dce06181ee96e314c4304864086130eb41844b6f8d8e1a46392869096db2d7c1e84b6b826a07f25b4c0c5040e09fa5b3c34114bd2d961638b63848a0e8c1c34b6183ae14c40f2463f868e18241e8863f16bf2d443634b5d874a054c0f64309858a0c225adc5310c812d660ee817b03f92d5e2c584048d9f19bc36746b58e261ad2359c72f0d652d56096801496a707740ff4b518e4a1c8a5a7c1d907620f540fb8b4d8d8a2d2e39786968d270e741f240c783b6031c340c3a703dd19b63368692822304441ecc6910e4a1a021ebc5690aca07740fe817d02f6188a0f6c1db03d90dae1ec836b07ad2d260eb852b071a07925a3c1d90a7a0ec40fa454d88d2122a2a5c54d0a1e152a19dc33b075a0f5a5a2c46d093d) (q (ReplayFast.packedGroup 6 0x334c0438085020a00ac01689ff009628644ce8a2b19ee0234142867d01bd330e1b98332997b198406f48af8ed214244574c5b8b021652457ca23197a016c38e8ccc8ed322bc3b485c50056316c6618cd098b7072c6784ad5874207b2457ccc715aa316c4574cc38236286a62dc05b184a1c7462d81cb19862872667c2c90271316e02d871d184a333a56aca2318b62b52668c0590105316e62d87690056183c2004cb7859a04e262dc7690056334256eccb7157d1da64ce8a2319d61da40e58ad515ba287c23c8c9d0d3e22aa56ec05b0e3a1c946784ad595aa28842108a1e95ab016c38e8a1f086e289a330c67f0cc11da64df8a230ed2338c6758add198e22be5108cf3115d196e0118ccb0b2e196a3b4cc5b038a288c6608ad519d62b7466384a50ed228740388123194a33b450c4c5b99d6331c62d4cf9852e1f5266dc6630dad2b566758cc7184a316c0e28ad498b727fc512804b144e275c50f899d0da204ac00f808d19b52b7662d805b0e3a2b7456d843715cd26664cc84cb136933de02689d7133a27fc095801f011a19723b4ccf50ed132ae655812299eb2884679ca25099627fa675cce519d533c650c8cef943a33b61188a2699d700c464e8405080233a62c38c9499cf289c31a8a1c99cb00c4668c05b19a1338e02d871c99c3168c2524cdf8b02101266ec3c303f11bd637a84a499b311ac04c4cd588f20fd22adc55b07e9331e6638cd8999315f42e04b7380ae2dca663ccc9198e00ac66a8a229993015c664871d198e00c40068a2318b607045b94cdb8cb21b4a664ccc919b3015c6638cd7801a2dca664ca23198e0034018802b1992335603b8767198326fc084899c95ab330456a4cc980ae2b74664872516e630a60df81c1159f2b3c6148ae699933324570843715b12b76220843515b9334e2d6841c99a310742af8404998f331c02b8085037e2872667ca27144a18a45174ccd944e11045124ad5959e2b543148ad0999711e45f04cc98856108456e4cc780ae288c0428c270372330438e84a5197a168c2e089d7066a15fc1808a2d05ae21d2662c47907e5330e513862b145d33065128635144d32fe28e84a0997b28942148a20997702ac00a472f825a1cbc6004cb98a6a07aa65bcac504622aba656cca90aa532ae2528ca5852e321e2d7822298b7316c56f842115b5316e21a842915b130a61188ab6981f0f2c5a94b7f8d0e001a5b9c1950e5f06641e18b528e4b16d420e471d8b4e107238ccc9d0aa51c560d28c5a8e27014461447058732303a130c5cb04c1171e2e38b7e8e03017c65646ff805632aa37bc05519491bd62d185c08ddf15f42df45fb8b0217ea0f2c1d703c907ce0ec81f283ef07640fb46e98a6e2dca0f3c1d703cd0c2619b830883eb07640fa46d18876321a34ac6d10d291b0e38086fe8ccb1b0c33246758d8619d233cc6f70cf11afe38986e88d5f1c4c35746838e261a0a35bc7190d6d1ab638c86ac86e31c941b845158e5e145235cc72f0d71198e38a86ee8cb31c7432c455d8e0a157228ac6f50a290dc635f8370800f198c00346618cc2001a32cc659000d19963328006996b15a42ee4c3d809e30f2619c1c9186532ce29a85529963072c182432588620c925f2c05317c92eee0318bba976f017c5db468183b61a0209cc1df027107a60ed81e883d7076c0f541fb83ba07ea0fcc1dd03f12d6e1cd8b5a864f018c1934c778b6231da621c0631885314602f8c5097a30f145e84b9980ce2e625e0c119178132be0b98014995b04640414cab823601fa071c0e300290a0602c8295044509ee13d8377050132a628c84a2994f162c25a4ca5823201fa651c1191871321e0138c869943004c0644c9f88a2135c6124c9d8a3212825b2c3c116c9326e02c8c4c8d531b0c3544c9987c60da264bc08d01b90c3e1878386992b119c2484ba38062115c6134327864e2e8a649c65d0dc1324628e84e8991f0c74646c5b30441322e233849e99130894111830f1751321e2b883f6990b2dbc1e742ed80ce16d45c88223061e2ea417685e099070c6c1b34bf780c60c9c5fb4c818b2e103a63fc0f900291046265841098fb0c6c5c84c4d8b66313263dc5f5177d31ce2998c7298f304ac0d2816e98db07146364c7780ca137c20e4c75800a037a639c4670a4531c60f881948cf71c7433d470f8e2a1c3a62bc1c318ad31be0e38c6d805a0212620c58118811af639786bd06e10c4e1d18302856f0c1c189835704360a0c15b4c6b98c230f2634cc6900dd156e2ad840e98d319d436186e70819319e0dc808498cb15fc31e4c63881e318606f867f0dc5317e2bf8c5d8b4a16fa62dc02702560fdc0b786d30d131c743444c598a3a138262bc4db05d70c7c0cb42df85d60b7c1c34c5588ce128a18cc5c90ba90c4e189831904d1314e2c085be98a30a545dc4c3d8b36103a192c04918790c861908325070d313e2d3844b0b02170a61fcc3f00dd313618e8224989700741fb471f83761c7a618cc310bb531260798124988f1a4434c4c4180763102622c5a90b7d310e2d48bba988311542024c3f8cea1b0c3738be4987b1674264841098770a5c5dc4c398396021a61bc3cb03f909a61348259070d30d636a86e09867002400882f302b9196e32d86d289ab13542914c318ad2182a617c57707ed12d622684b4985b17dc2c5856a9857) (ReplayFast.packedGroup 6 0x11fa662c0bb03dd330612485da8c1b161430685690bb51a4e1dc83570d2532ae01c820c99371fbc05387b49933160c1074c978a6a2e1a649c53503dd321e1dc835b07cd31c60dc8c00986b00bc1084c339852114c0c180849853114c6714b5580ba2d52097c12f05a10a8602f82a08b3b017c2ce4c178b0618f25f0c0331976057a573c019087a0fda560c03915811c4e2c7803d0e250be601c858d05f2084a571c03708012b862c7803d080d17362e6824c95bf163c01e840495b7134c2914ad9807a1d8a567c44b08092b2e24c85229583160c55fc2ef04252ade2bd83f4956b15ec66a4ab3858e0cb2516c41f0b8912de25b86709457019c64445c38b4e113e22785c29453018c3b14317862e0d9a510ca1f1912157c109821105ba095c5d48387062a087a50fc26305d208324ffc5b5044527c612b838685330a641ed82be93df010c61e866700dd27b602c8084936f116c0178c26936b163410949b1858e0f0419649af8abe08424ccc58308a6169c2e14997817e123a471c177027122be02b81bf01091e7601780590ec51dde2c18210896b160425a4769805e09ea3b1c5a90b061c4e112822304262d94108470f8b1e084a378c58f04211bb667c84a48dd700c420046e384ca0842356c057037e01fa355cc93082119fe017820c8cfb016c22980828ccb00c422c80828cbb054c1d2853703d9125632b83dd0ca5123e24785190929196601383f285430a842d782268bd304b40718c008b3b0a84643441180a210422adc35b07c9000600089be8967008c23c84b30dda1bac36a8be30ab50ade16382fa847f16cc11140058a3a128a000c001000a288c15b85e9193628bc11f845b144a189c28a8a2c847f013c20f8c9b145e167420786e10daa0164513823f144a115c0e58a1f01c2267437f8a1a8bd30adc02784090002001450e85e908b6289431686588bd3287402c841f144e165c315840f145e28c437185b30c8a1c3c51585e90506088a28ac57f1889131e29084a0898b30d461e44758aca176a239c5cd07df024412642b7800a0adc1f7423f847e289a15bc00500020adc5608453158a18d43148abf19362b2a15bc00100b2329415b84a5000a114c51342b7800216dc11fcce70c52326c51740dd89f213bc3d340d7877a2d4a026c5a30ddd000650d89bf14320014000845b144a001420f8a2301ba2f9437086d500021164026811b143e26740118cc4809b11cc002841f01ba2f9437086d500021164229845b0f3a0adc11f8a1f13fe33d402689d701ae28bc2d28a230b7e15b42be83f108ee28a206bc627145a28c41798c98809b1684026812b034a035a11fc79d000a1164229845b0b6e107c034823f143d11ce002800108b62894002807d033e107c06e8be50dc21684026800108b2114c22d85b700d219940df81c5143e08fc4eb89ff19ea04ac06bc0270cba035c389423f866a08fc27788af0d5908fe51184b108ea11cc11f86ab0cfa132c26384c511c6145233ec7190eed1996002800108a60ade15b86598de228c215bc62d0c4e2b4c63284a481bb001400084531441000633e800101ba196450c8a25144e001422b841f14462f9437086d5143e038415b811b13390ade002841f14462f9437086d5009e1b9c3548457143e03842d08231143a1994016807f186623a44ce8a2d0c4a28bc51883e3056d199651186d519ee275c0138be108e211dc4cb465b88ee2f8232cca19144a072c67743ef87de289206ec00501ba0fbe2288a2081bb19f451240db99b612ca000c67d000a107c511805718521bfc6608659009e19940008ab90cb626ba000c00507de013c51180570dfe330420f85a117ca1b8437186e70daa19fc35489b701b615c406e800107ed19963328ab708ae2aca332c04f00ae1bfc20f85a117ca1b8437186e70cfe1aa44db866508ae26c406d8c968ccb199456746598cb22ad42288ab68cb31da46148057009a1964228876315c119660268ae70cb226d23b4c99908a21da24cccadf089a2b6a33ec9ed0cfa27bc50c8a27009a288c00284eb07de117402d86ff198218d450e8999133927be50c8a270b3218a46738a2f1462071432289d714561b4414286d30e1617a24f6c409144e28c431486f195b2129233eca1f000a113457086290cfa2b8a258cbe50de212c24cbca2904da305a3cec0570f390ade1b382b706d104a61e2838681b71b5402681f1032a065c6008129060e086c06d865d13da26c4013899693db038400f89ec93670f8c15f47638cb226ca332c057037e1bfc4da808d01ba07c40ca8c01025219944f746ad8ec608fc35686c906d526de02b86ff136e023406e81f1032a300409489f10ccb007c3324551993a1542572c69116912b663228a2e86230c440cc4999811a038401184790da61b5c33d867701be02a4141824f057222be1f18a308cb3023407080230cb21b4a3ceccd700fd196633d865901ba04a4638476988ae2b6233ecae50cc71914252450b804e0fda25bcbe317c905c6299848a800b001402c8769010e02140158725195503860118cca800b17144df8bdd1432288c6638769115e19f40438105199a046c51084b700962f9437186e50cfe1a2c28580dd01c20014046821702e214244cc450b915e059c45944b78f3a132c50c8a2517ca1b8c28586630a8212da666ccc713fd19f63b48cc700b6))) (q (ReplayFast.packedGroup 6 0x79a465c03b1a19232629b81ee890b19bc0fb436d8142079a186c481090a148a185c30d06da0c2a44bcc0503f90fde014857b07ed1a2602b812d037206621bfc58518610c962c38037090e101a0c9c57107e9005e00b88ec81c300d4070401791f6064c1bf8325002e178c329467b91d208ac47543258afa317200bc04d0c1a005c2be85f9121e242448d8921045e099c4898d5f0c4e247a13ac03d1a4d005e00b857d0b7e159c3054017802e17e42be8c5d17ce234a0c9c8fb0bf2005c44b81930b12099c6af82751aee233c466862f11a109d647d8193112e349c004837f189a3294329419391fa005c46388c904ea002402f88db064a0414083819311ad0c962fc8897002e231c46588e51192246413a8067122a132c2188907003606a40228c6884eb17e444b8017118e232c47288c9120e006c48c81a9008a147c626891d09ca09d4192867100de107c218872512290c9626681a9008a2f8c33d8689064a24544ff8b9105060a5418388db18ea05ba13ac017118e2324082827511b6042c48b48cb83be147c0ee8063064e0c6c63e84e10339232611c88e8912f005c44b88c911aa2412464c8cb11b2233a44bc0171a4e225c0048ca51205225e47888cf119208c446545f9802e148444b85f90afa242a44bc5210a36349c1338035007a225a2fcc521118e35d46bd85210bf2231a0c9c1db03c2064a484c90f04562422485c5c318c5240e2908d750945239e01d8d6a918f240c46388ce91bb03cc019811e91b7237411c88da91cb239c11c88e491fb005c46248ef91de08ec47c48f191e223f2482c9110472241246ac23b11a9240e481890d0456241a481c2330472240a47ec9110466242a463c8c9045a231a479c58707fd23c611d822f1219236611b823b118d23564678235120d1a962d48cc884eb07840ee8295020509ce0dc807e832709b406440e18b1209cc10840178326005c30688ea802f005c477822901c1064e00b88ef11f208dc070c8e906f223b200bc017039603840c98c4d04ea18362be8c448327005c0df81cb0a3e18340c9857d08a62e04614460d9ada064a2e0c11911d9038602a805900b603840c9c8ed1b020de447440e18a42038200bc01711d9038602684a6802f0de400b81df03ba238402b819503260c7c18d88e901c236021bcc02f1a4d03862e2851f08a6116c27040179aca005c018802f005600b41bc85610aca236412785d711aa23a4478857b11ea11e430682050d4a1b6c55b80e1083e170447c460d91be0b4c16c860d11f9236646c8d6486f335941bc88d98a4200c428d802b112f12342ef43799aca0024476802d005e0de4522889707c63334111808711d22f6422d8d80912f021c20f8009005623b401682bf050623545ec845108b623cc47c8d7911ea01442cb88d90212225a5ecc8df11ee06943d24a458abe3594015803117b2176a1bccd65005623b401885210a360ad42468d65005a00bc1bc83830bb616145224d659aca016c47686f7098d3606475822d11f1349e1338d268eab1d1c0538754881f109c2074d7f8056020a6bec1df03c2019c00a4d7b994a128a6bcc52103c20774081829b093d122e29081db0a36078406780c9006e122a6bac29500be32946ba415f8076057a6bbc8eb046623e26bac52113fe127a6b9c10d11a935c61c6852b182135be298839b0c852dfe5a683d293ff019c4ff414796fe051a6b6c52118c7013424f43f38daa0fca5c0cb8109c916f62b285bc912f023463145cb8b96225a6b5c1df03b605626b4c1df03ba13640ca4d67840e09da6b2c1df03c200526b1c0db07e9352e29e8d4a89af135c1964d6187620f4a389c5b500ce1c4a6afc2f1041d357605381e68d770f4c35d86c89ab714ac673418d830e063400a4d598786063c0fe46118ace157c308417b878605ec0fc4d5782fa07ea6aac17d03f9354e1e1818b03f135462958d489a9f14ac6a48b8d0a8d35362958d49171a15226a5c1f70d2f1a5c2a34c919922129a6a4c397013e079a6a3cb2b1316109c5984d4595b61282155c5f5054f0aac1be82a69a530e946944d2f8c4234ba6a1c53516b9350605e81ea9a7f14a45c2470584861c1269ec4bd027134ee20d860e9a73145c2724d37873a0d741f34d3580be087a699c0a704a934c663b8725065534be0c1832c9a5b11bc04c4d2b87760acc1f24d2982a607a2693c589042133ce09d8cf29a330eec68c4d258bfa1302691c6550aad348629a85569a3f16241074d1d858a0ce416d4d1b817a2e2268cc2b316ed2f2e2968bca9a2f119c2454d15984e1b1a687c46f1a1d087610e8c028ab70ee42ad4cfb874e02ec0f4814b02a2331428c8071002a2fa467d81190131344605b8d109a27091415880f30bea0f241544d11815a0052687c0e7013134362c384049a170f44684cb5f0c85341e29a868103da00cc058814b002934160af81ce9a0708845cc85ef094934062d7822099fb0e9c67e4cff84562bca38dc6cf0e3533f629a8cc499f702ec0f4827d04ee054467bc589042533d60a982fe999b0e7c1578ccc99e7181417f455589fe1552678c4ff0aa533be02f801499db182443a4ceb89de152a673c13f03c9309e5a88b84983b30746134ce386060e0413c4cd786fa09e266ac3bf0caa0fa2666c3bb07d1332e1dd82a8998f14d456a46bf8b1a083a23fc7290d7e) (q (ReplayFast.packedGroup 6 0x190a45ec0fd155e00521b8c24307220dc2424c8bd1091394629b86e908ce2dac6d04e4f868a341c48b46bb866e1aea0b7c68b02dd18062b5861f0bde194a168c601097a0b42726c337079d392e167832a9c93004c00680ca9c8f004c0654e45871a0f526d9c38d1b65390e01580ca9c830e7c1f44b5b8a622d6a71fc62118f538f612886bc9b730f146dc4e3b8762385a16bc34707a50a7e1cd82d6812b0a7c04a4e398b06084a71bc23916092d862c1827a8d2b1a543968b7096b738dc5b842d78d222d445b082d716b51aee35d8308956f0ed455b470f807a1c3a71bc72b0cda245a71ac00d002201fa719c0351369383e7078a609c63042c49d4e2f87160952716c00902b138ae0078009019938a60158cd09c4f17b401782fa9223107c4884e258ace16fa711c2ad172237c24b1c23112c522f62e988bc9c43119c2fa84a2879f0eb41e74e1f8b0615fc1804e1d882a371270dc5690aca188a635c5b30c4524e61258d2c8bdb0bec2c68210831717b463541858316061400a45f38be624de03182a28be717cc1544149857a05222e6c947127208b449b4095812a173270cc4bd0a45385e1c583d48d371a6c34681b48b1b0bec2c682fe97030b1c5c04e1580aa01fa604c0371811384e5af83d49bdb2ffc0048c089bbf11dc4884d9386aa06da55ac9ff0949257e6c98ab492bb08dc579410f813e043a4a7c95d129e08dc4af4cff9bfa08fc1964ac59bbe24f451a823314c1168e2d18dec828f14fc0a34aaf82f207ea4a8c951158a33fc4b4495192a208cc11c8aae9c2310542714e0f845a28d22f9c5f3044a0a8a10ec17f043938364b78af904562b324a8c951045a256a705c3bd07cd3826328864f0bd6187a703c0b1013138161cd836c9c070e6c5b04e018bea0ab2152c5f518f616cc1524dff884a26026fec2c7065127061cd89c09bf707f402e8b529bf30e8c0ab80c103d137de03f8df3005a07a2528ca33127608ac50d42859466270c1428a509beb24ec4cf810d149137ce015807e9be3119c2534def8c7a16fc6f6c5a50ca52f565ea8bff04f937ae20a849e9bd300ac04048ef91de23126f3cd01191a194a326c5bf0c7a16943264de580aa020c6f1c00b02050f662608522821f23341ec810e9bc3378411a822f1431378649c8229126d377e6ef8231045e251a6efca3d047624e26eec2e3070d376e16483869b93085c6e44dd995fa258c11a8abc9b6f07f46db8b529baf08dc50c4dd58746081c0ab82fa9ba7015c0cc4dd1877e0f9a6e7c05d17a9373615482a30b5e372e02c82249b930d0451a45bd8afa16f42ed4dc78a5a11ec3214c9180c632426e2ccbf09c5370e6468b99043e018c27349c196c22d6c09d89c09b8337040cc4ba587962e926e0c2c9025a0bea6dfc381060536f606a828a9b770e3c3204db98c42194a6dbc17301f9173e23685eb0b9d36d620a845e9b6736241b64db18a7e2d3a6d7c61518f5044605081109b5b03645a74dab871a0db26d4c1c303f9052632b8a56828b105425240038292000c0a244938a2e14742494da796fa2332080c5f5020136961248386995f05e46574da380aa020a6d0c0fd16a5301e0828be681fb03f46034d9f876e07da6cecb510c8531fe07f8c7e9b37077c1648b6281f7195c46840f581f603d26ccc20702aa0c026cbc33f1b2930c606c83b71861340e69a8d029b2b085c51a4d9396fa2d6a6c8c0630445363e3678bcc9b1b182c17f4d8b829e055c00a4d8996de0f526c3c3b106a62dfc46b4d85969a07da6c1c18d03f92e965d2805f16a536061e286529af714dc64a4d77813623326bac38106ee0bf207ac0f5002935b616586029ad70bf417f88f180720842080c3c918e2091408088f1064e0ab26aec2c9002931761cc8531156a2df432149c78e422d2c0fb49c18c0a0c0a30fc61f18b90a961528d5d055111a6234846b0499122e28d8521091612424dfc9c1137e08b44e34d69806a1dda6b2c31f0ca5357e01a8c089abb017c1124d2f83de07b40198bfc9a0f2dbc1b54cfb933e292408489c299eb1cb4367836a99e70b2c1c34cef8ac6157c3114a45948a0c0a385c20904f5179638585e493e30e8c16e89f099d3004c0cc4cc98cae3322673c059043d2f9e32b8be699bb0af452b4cc98582295a662c09504992f9e5cd8be698eb0b741c34c718796194a635c5f10ad5318e16e827e98bb186c2b54c318a7e07da602c3b103ed2f9e15f8a5697b305940f94b8187860e1a371c0350dc52ade0b5853f03e92ad62988d488513178c1444a45870209fa515c3a503d9248646d8cfa89671084259491f8b6a28aa48ec04f18d523a623388e8881f0124207491b878a34ba48cc3a519e9245e1c98ce6922b008455a431182660c42481c397120523361cd88cc922714cc64a491180522ada487c0651ad124362c68d5e9217009c617490980ae31c2483c3a7198918fe1c7863e8dd3076c37446f1807a1bc2392c0670e4924161de8d54920714bc6ae48fd8a5e0f4c5b78d5c91f70e6c298869116a207946798b5a86db14bc1b648f1878e04040fc44dd8b62137420e48e999d21232472c3a71a0d236e05d8d2891b3195c5cd418f8a7614ac2a34161831e33720a3c16103e9007e046801f028d235e29f816703e92356078811e91a703c45a948d18796193a467c2a50552023c67748cd8a62) (ReplayFast.packedGroup 6 0x2504211893e90f710f42188a6a847f08fc196821e905720ac2e9887a9e4b01646374f23823630e21b8c3710d8d2dae0988b6b06e607b2790c1dd0a6a32cc26a81fc9e3f0ec41c6852b1b1336240f34345868a2d32465c49111961a7a78ec38106ee0bea48ec08d123902e605780b8997702d465d4f1b940a24f40d089da8e2300343884f198a560e345e344cf899e29ea1e7c38d079d3c5e077817a9da70d4c7578ed295cb2b9437d4f15878a1942789c0d505092bbe1dc8aee9e230d5c5d94de1877e194a5c1c3bb055e2e0a577c35715652b766f08a3092bb2b74577822912b93c3e07982a69deb13e42a34979885611144bc4b05838e07b2577caef045a2c1249ccef512713c3610982789e1711e423b89a88243035404d81209e070e347814cd5873e3352755ca6d1d562a22373c07d0249086e10d86e69e130e841f24e45876239125a6c8d7169a3582783c52b1e0d3a362948e8c9e0f0e345e44f05886625ea5e2cbc507a53c0e1d783d49e03141c54b4c27984e1bea77fc35707cd2d7e5af8d609df30e7477c4efd879635526a0c5371a813bee03e81d49df30b1c1ab82fe9def0b1c1ab83b906513bd65c6854a9bc325341158a40943b378450e4ef389922822213ca6f14f6109c4a24dff887e37fa75fcebf12053bc615986929ddf04ec7014a7388f629ca776c39b1dd71a445a88dc711993b862e8809b1b4f369c6b7430f862a0c3a636c05918d92d5e0188b56940f15d477044c98992281c2668a808993132c2648a0e916b16ec45a4d7d807a35f43894ee988aa2b7a5b6c39b16da35ba773c1cb010909ce02b82729dcb013c08484b29dc7013c6404ee180463b8255fc597081d1aa601c8abe84371aa410d44d79722135c3924c4b8ae210fc6254bfd806a099408b8bfc9dc311f41fa476f8ba61dba76fc3a103d13b762c18267041d17562e482530ba928662e68239046628625e4c3b10a7a2f22719c3c112e50f3e19e83ce8af300942bc82049bb30bc47194c6780ae00b463349599bb208bc11489589db709943784d6984ca35a25edc5a117b5287650e8a35045624f276cc02904093b5e6c48b489dab2114456c5d311711dae456876b09521dba456c4af095a22b26bfceb91afd38b60088e2c9da713e42a54d83877a360a768c165076a1a5a767c30318c70e8c1c08c629d9b0f4c5e2854a85af0e2416b4ecb8a7613bc2a34e2980be2ee26adc11b1c5124e61c98d5a81f303e449c46ab80a21aaa2f4c05d0bd134c60328d30990b0e346424ec989b23aea4bec97d086e2632763c3990c813b16251846f01a13b0e007800901a1321664281e691c705344714ec181b239f275fcb7d1795235e1d888d68cd70ec43354ebd97961d226cfc0d91b3d3aee032841c9d73003c00480c89d6f0c9c2704a45948a100275ac55f08393ace1cb81e49d630dec1b982fc9d5f2f141b54ead802600340664eab88fa2692754c13102b11b7e1ce86de946724ec526823314652ca621f8b28970307745c04ea795be09942474ea5871a079a70fc52710b9238e25e88e28bdb387c2f64ea3897e3632750cbad07fe197c2c583009d3f15fc2c182fc948b00f45224af189de205247ec39711f917b610885ec95872b0c578822b12cd0f66295873e85930b241ec4d6388ee15d46b143d985960f622f6c5ed09120c025fbc38f1ac1225e0b186968b6716cc5fb88969d3b02843d540b98172005274dc2c7078a0ca261ac5891869238e16488e28f6713bc3d94c7580be31d2707ce0f14393a6600580090205226625688989c2714a47094e4b9bc2290a718c3730ca5338e27b87dc965f2cbc59b8433131131d6681823f1b012bee1d18ce295a300b4181461b878a186c725492d925a2ae44d2810712852ae6084810b1245271602d802f010524b64e28995021a24b24e1c9c31c62292234bc53d0d2e07d23d7c0a3013e1eba558c3b11b0925ce30f865292ab0ba463a4129858e04a24a9ccef1729253e4aa897312a608b411c894e92e7255411d8231129d254e4a98233156125564aa8973045208d44a7497395f608ac4b9495595a22ae4117895495e705540a680fc8c17162c3054a45874600dc01d8a4492b73a645778af30476256a74cce9912d208c44b24e99846608bc5824e9789de228a2b3c41d0ace13026dfc14d02aa31fa5f5c5830afe2fac13d8279006636fa74ac2c9029a04e2749cae106051eee05087ba9a1334241ea4dbb8a5236ea748c3a503b63a3e6ae83869d1b14f4745c3b1071e2f223b3c4f70ecd3a2627c877e9d0f1814709c38f1c2636ea31dc5bb0c75232605e88c897632d2c3628bb09d0b2d445e54e83874a076c2b48cc519e53a0627c87989cff2dfc0fb4e7d876e352a73dc4f71135129e28e84a69cf30bfc2fb8d8c9cef13e431c4e758a762f1a6c6c58d1b1933a60078ce89ce703c46ab4b6f92062dbc70b4e7181e2303a737c36507cd39b61ad80889cd713d40b3869b11ad39a61de88d29ccf323c680864a9bc70d0c0db487f8c1221fa5dbcbb70641020602a8de30101399606086bb82a207a21d6c3ad0d7539061df8e409cc7160c3264dd39c6a374a730c02f00fd397e2808e109cbb01342474a238452288a72dc49d08b937461cf8dd09ca714dc0a88e529cb308cc57c4e57877a07f2184c163061139563628e169ca7030c0f54aaf871e)))) (q (q (ReplayFast.packedGroup 6 0x50c4a58a550b6e199200cc143129606cc00c8a55004a1bb451f40258532132a00cc299145e050c4a5802514aa006401d8055045a046451f807f038a15ba14cc01905320be45544299804a050c4a58457007906ce0a1894b096a11340128a9a828700640a18a9b053228bc5608a6711fe00ec0d98a0f1452112e1178a3e836700640a18a9b18822a5414c8a2f1582299c0d9806911fe058c0e9822f147e1d8c02f844b14a912de3198aa8853300640a18a9b0b0200ec14c8acf15010a6600d801902862a6c6208a9500d210c4115823514aa28fc5338c5118862724507848d035212dc32d4143828608e45708a2e8287009400c83fb047228bc3548142819308ac517403d8c5e2a52012c019007a299c0128a2f047208b44a58c6d147d00962c786a880330a6454d801914ce009401ec2370079009600c8a67004a0a6454d84570b2500f656f8a2e8033009452a8299153627a447f80c9147e15744a58573003228bc01e858f143e1c4c51086e304222a0402f80631356095c21989c9141e3ca408381a10ce115ce01280c9147e15744a5829904722a6a2aec03108ae072c4f640c985322a6c06484cb845a28ba064c58f004a0a6454d82330b2a252a012c02512960a6454d80c9028708ec53340c985322a6c54a8025129608e4517803d07d61572012ca9514aa0a6454d89e90062199c51785730d7e17ec54085970c6a299c55686ad07c61b8437286850d461a2c39a8025141e06fc641822d147d0096012812b00a206942658c790d560c1c045836706c201f416982050286093c04e81e3019226aa39aca9505322a6c3178b5715511ab614c8a9b0b2e00c452a8411141e1ab408c86f5951629144e445fb952a0a642fd8a9a8d7f0a6454d84411515199e14c8a9b152a3d841f6855c8bf7329c2aec62f15510a6652a82990aba199c67085fa8ce327bc55246678b02170a2aec2990aba252c332c4b50b02116437a455d952a0a644f48019035e15744e4806915161234221865b189e2a0232dc04300de19c45f18be513de28fc61d8aa48abb27a454a81af00320a644e4804300d21574507806500c62a0451f8431091a30fa2aec9e9152a06bc00c829900d2058c0e78a95089628bc25b822b147d12de4e4804300d2019c54084c9091a10c4634444b80d22a544e48d691356041c22584e70992047c39a429993d212dc004805d00aa018402f8a0f12962a0451f81a1003215745178a550eee38e43038a951ebe10c414c866717b5181e22a85c4896f181c51784b71dd22a5225bc8ff0c0e28bc2258a8115b228fc01e89e90cb6252c00c81af086229543bb8e39096e0a6602388ff045e01bc5338105053227c2225c44b15bd196e22c8ade8c0f157451f85e598a229522aeca550aba16de02a81190cc91576115894a85ef113404142e58b6e1574554890d0d7e0bdc1728a671c4e164e11d894a8abb164c2b886070ab916de17c8cab15520bbc3188a6687e311dc2c984370ae20fc42e485e50da515be67c8aa514ce08dc517802f06f22a842db845714ea2a2c23b863115520be44da82f705ca27a47138027049e196c5c7856e8b6f18d454a42ed952a23fc31a862f14ce2aa41f68a2f045a28fc17685b708b93d8631a8a669ebf017403084c88c6f14a4304863717093d76006800903313c461a38bc49e0f0e3436286c716961a445a381a503c9030e29b80c2868b0e241a243f9804e0fe22b7c56f063137fe21b8dfe84e700b41394ee387723c4276cc45b1e4929162158ee28af315ec76c42d985b215e21f9c02707e50a961e482a4870723cc52242c987060b22753c2671d4d0eb61c483ac8c030f143004e09878a3822301cf410c9d0b3e1678602978b2f142a34d85871a0ec429e8f0707aa04246c24f5b87920e1a76bc38d1dad3d661c58dac9c5f0e4c1b64dab89fa154a088c1111b552e2e1c48bc896bf0e3429781e4969f0f8c52044ed89da063a57bceaf1d952b262948ab1871e0d1c5af8b84933f14a46dd893197163b2a3b7c93113521dbc4cf4a1996a234fa50ac53d09f21c6e29485468d3713d434d46398e3618e243dcac915ee08ac4b6436f8e521cb435886cf1c5e0dbc1e8442790f6109a2e6ca190b9a28f41158a268d3714fc0b3869a93f318241608a5293ab2ac41b5493587162d3a498ca4f0edf094c50d45cb8ede1d32154c2a9126a28540d689d485530aa449881a713f10aa60d181a112e10a8e15485cb0545032e007800901953d5e20a860e96ff2dfc0fa4f47801e00247a34f558a5e02846424f5394ce297c3148a609ea3059c27886969e9f03c40fd41f9878e03bc0fc4f4d8a4e0ec42e98d089e971c0c3678e16979312b42938bc89e93058c0f94f47995e03a40fd4bc38bea2f0a7a2c52709f2151c742ce850df53d0e27885469e7f0e8429a8c931e7e07b27a0c61d0c3215aa79fce571e5e035a6cfc53d1b3d34261c78d089e7b0ef47284f3b8caa0efc3274f3996962d1a34dc3b10d3607d279bc3531e6b0e3c5a64f338bde17ac2b54ce78636339a138c25f04e20e1a798c07b00ea0052797c08f00662d526a4cb5306e607ba61ac6f1186a123a683cd071a91123654589c90216252a00fce03003e2332061c3fd01861232796c5330aad3cae23685eb09453ca62d78297061e0882311c1290c453c9e21c8dde8ec700e43b1487b90f6) (q (ReplayFast.packedGroup 6 0x29d40018a9b004610dc5454023807a2a840128023129500960138a3f00062a6c47f823b047229545338025145d008e01e8aa1004e28fc01180031536006453a8059007228bc11b8a5514ce0bb422881cb15022a2c37f89ab122a3b9436989c917c60a546408ce700a2283a01cc03d0071009e0018a9b046608b44a58027145d00f652a8023003229d40018a9b0ae200f451f8233045a08c44a58a2f14ce0bb401781cb08a21bdc5408a8b139211dc5228ee50dc226ac36a826518260fe417789e8807b006453a8003153600f45178239129633e455283f1151500f60118043003229d40018a9b0ae223fc01e8ca5154a172451080351356281c23e86d70db61c1c18c824f05c9010e0018a9b14ce15bc2c9403d80062a6c00c8a7511fe003c004805f00b2019c4e4894b150208ec5338a1f007a099412b89ab1e52010c503403d943e083410882dd0abe15845d48221049a0c3a012c58904ce349c107800b00120ba416e8c8917521594126830f043d008e011894b00062a6c00c8a75004a1b5462540258046252c0018a9b003229d4370870d14aa08ec11982390b72299c51f8a2f004a23fc4ff891f05060a5c13182e9154a347c2f385c9154100962078a808047008c5408025147e000c54d801914ea0114517823714aa299c6ad89ab008e2a54651803c808f009451f800315360114517823714ce31b44f48a5519f22a940118a810b2e006453a86d10da62f8c2088c3d141e27240df8bc0808b008c5408025147e2954017801914ea356c38089ab007b27247728a8a804729540128a3f0e4a130c2da8059003229d40018a9b0ae2356c1408b9113fe272418380f900462a5401e89e9008a00bc517823714ce31f4507804b0e29011602c89ed002a060c1668d3c807b00b4633801502621392011cd5b13fe03e41498283172216d414089c90e4a01640018a9b1e4a13644f48a0f0256012c0118a6709ae0b3400a802f046e28ba011cd5b1356023400c8a75004630e40828cbc804b000c54d8025145e00bc1188a6707da2aa40228a8100b602140e5803c808b006453a8025145e000c54d8a5506f22a8402289ab140e1b4c5f1802f0462299c4578a0f0b32104454a8ca30de901160128a2f00062a6c1188a6707da2aa452a8f23007900e6550802786f22952012c003045a2a6a001c025147e009c5178a2d0006252c00c8a7507ee1b4c5f185c508a600e2021c4c51549009e001894b004e2a54014c45b0b89009e01489e91582009a014ca8b0006252c4cc8a81145a009451f801914ea2f9437086d501161962013ca6705f212da001c01914ea009c52a8025147e00a4533800315820322001c025147e010c00c8a7500062a842ba89e915ce011c1158a2f1ad226ac00e81af0dba19d4037810d1515000e021802914ce009451f8047003229d400e822b145e295456080e11dba099c4f489ab05a60bc40d78aa912161b6436e86870cea000c037809f020a1e141ae82c08087009451f80c9152a160c2e18a8114aa009451f8047003229d46b489ab15160434259403997ca2a02014c0250895009e21c8a8a804b295401289e9003229d401c894b151610e4022802914ce08d45178049004e31446b489c91356010c23c806f07e619ca022c5e5091900a601c894b1886283c022801914ea10e4024802513d2009c03786730daa242c55480a9135637640148a2e8153006453a8915145e0bc42f040498072252c01289e9035a06845338c43141d00e600c8a75004a27a401388ff0f3a01645178bb9050600e44d585e51392023454584790212295467c8aa5009202a41298aa10d4a107c229891d1501012623c857b0cf219dc38486d70baa2454550841f0d4900e600c8a7511fe1e74517857b00b22ee42d48dcb07820c1c01289e9005600e4628859d053a0454467867d19a201fc540841f08b605d454a8a0f00a2036a01cc9c900562a2c01c80491502114c2e24049941e012c00c8a7511fe1e74517857b0b52372c1838059004a27a4204842101b62a5422d8ee70092021206dc4c90e29012601289e90b520744024845b18422aa201cc02b003229d447f879d145e15ec2d48dcb00b200944f48c331502108401c850a8093006453a8421121600e63698be314aa30f467c8aa4804b16a401284c30072252c76c80591b9600b46148a9517720f0426481b904e624242f48b5280732a2c00c8a7511fe01a400e84390072283c0228049145e2b043b182f914ce017c55481a7091a15dc03786730daa0fd4045c47708f22a8407089aa807316a46218d910072299a014cf270285009600c8a75004a2b0451780291886283c045894b18da107c2298a8100a2103437086d5185e1454554408b804a2b04517804985322a2c085801914ea10e40a1847701b6377a012c5c5004a252c5338049150200e44ff4049883e006453a80251296007453385a90092022c7148d91141e069c2468c688117299c012894b007323fc11a8a2f14aa00e43bb8e3905260b8c5b1402580b200b45dc8283004a319c0968273083e114c00a810501ca2a0404589c9009e3184206402580b22ee42d48dcb078223fc3ce8a2f141e26c41968025083e114c5458a8100a206ca14cc5e5139106ce00c8a75081a1b8436a8ddf028718345504025805a01642d48dcb059a00541c08cd117c2343a00cc0191536) (ReplayFast.packedGroup 6 0xe7c1ef8a3d0f1a0f744e1885b07be003c20a8df5011e2924519839f14ce168c22a85bf0dde160c13c89090ae6031468b86451b06145c6e784e887bf270c42d878d07c60f7c33c485b9a6a356442d49c38f1a003c20a84a5144e14044e1845b14ea015c6f98e6119f60f8c67c823094eb105451649c3882a32fc25289c3125a0f8c13286450bde13a4539cd911439299e20a84631b6a168c6294a55877a24146ac836507c9216e4ff859d00be3032007c78d001e283c0078a450b8a216c5194a458b3a31d2007c78d073e216c522808719f600ac041800f00ae016c3078c9d1b8a2c147214a4590b6270a507cde5120a021a42dc78d07be0f8c42d8a451bca29542e28a0e94ab17141f18a5d150e08ec4a14a0f941e1daa522c5c50f1a24146fd8d59010e087c5624a3f8c56000a42dc78d0b8a0f8c06b8a3f10b627c44dfccf91569216e2e284af0ed6202c42d860f01b23a9c4ff89be947f17141f1892d04ca305251ec3bf07c91f0e5c287c2945f36e431087131e6528b62528cbf144128a620a8c9c944f1294250864518b1288632284e892ef2be4588822d15991a1622c805517fe123a118ce0f0d0a08c46eb4685944e08a451e405180622fb2023c04700a208c411b8abc845f08bc342897704662bf2028c05115d904364a689ad021a2a3250fc087169e2a74119894c941f3a9c60a4a07872a1f3a4f8ca8714ba08c451c419b833624bc49e81b1128911d62af847493df147c16846a783be1a9a4f6cb991a6a340410f8c8d192127a6686869e939309f42c4827685a30b441c34665848e19924dac4ad10c125ee223843b12f526c61d18b689357245463f49a397fe09fa1c1c3ff0b160e0a385c54111b117662f78f330bb21c2a4ccc50d1509258e6c7870292b314ac3ec459b95be09ea206cd5906c60644534440b82b623fc4f542a1895a19ba027c40d17ca102c0278a410b36272c1508aa69297125c56d49318ed62a3248ec4af116124560ef8e18921b00c401d81ce9217119c24f88e91e650fc60c183f085b31b54351890b05b229dc5708a30921312b445c48ff8e7e1ccc09f8756919f09147ad45798e2e299200dc2d3049e15b41048a31040a15e400d8a7708ae2532242c53d090906460c888668f1b15045f34319970a1fda0c8c3190f1906260c88189002922fe2f08541113222be32b8aaa8f1b0d4c1a3878c914316743b1486786321e541a68866913318244364875895a2282423c5e10e2e2cea3eec4f90e651e762f0871715551d8e16383328bb317642eb856a8d0b1a1411747359a8e37fc7828b248e2b12bc44c44e38a320262253c4a709c51c4e25d8c1a84e30e247264177830205da0aec3a70a2e12f413881ed01820572386cd01191a37820bbc17700291c2613b827b0afa33022b0c0d7030e1582383c01100120572380c0dd117d1bd66048d168dcb004420e46dd81ba3c0236dc38d1b111a2e34580068db303742838b0e8d5709143554321864217fc63546d78726079a369c56319691b4675f88468d7f0f2c6db86bb874e3992356c53d10311aae2fa82a517051aa62948e850a911a961f18e67169d1a1e6238d508d0b08ec4b14679943a19e4562466f8a7a19bc6cf46798b0637ba33bc15303a119d60a880c11dbd19ce09c801485cb0e9c172467199420652045c08b1d55199e571865f197119962378e068333366c5b281988cb70ebc70b46598bc22a4a311c4f9069a18da306ccf30c4517ee6c28f1e8bcf03742838a4a8bcb39e457745d581b20edc27c8d4a8b93114425243c38a6a348a172c535192607b401983c305ca023c5a9437b9bf22d7469481530a2e02c465781fd06f604e445e45c38d8e0f3a2dcc5331a4516de36286f90e420f4c38d86331b7516a632a8b9a8b3332ec35d45978d1e1be439088cd1b8e15222c9c3c50c4215722c7c62115dd15ee2f586028aef0e340b5853f16fd15d61d78db28ae7105464545718a6e076c2338f570186148c07380ed097a005228ac51513a915be61385468acb18846dc849709d115866fc80fc8abb195c32740458a520d1c022451581aa3d5a0c3c4bd030e053c667450b82ea05fc65d44e581c607ea074cd4901c703a407144d7877a36da265c0e91aa513162948931170912de02d8cd2896b0ad434944b38caa1562246c18d03f5112e72983cb1b6d104620083ff00123ad2207cb71068e33d21fcc2c706b2246a1fbc51709c50fd628b8e1087e737ac3228c1a87e3188427343ed873a291a1a1c25d12a908be5908993045e2c0a196cb8d1c5d0c6619e834306721e3a064ca5914c2109452d408b8116032217cc14b19750bb6018845919bd0ba60198e4702b10b960c281fc85c70b4c30485e114c90a76233853701fa0a660ed8b6b0a450a4e1d08f3c850725bc1178af88503092c04c4271874e07ba10dc37b16e9014e029821b17c9098e1148ae884a721d43cd813f0fb9088608a8df2842309c410841b386e607f20d6c4511939050e1c6852b09de39d2084c4f9178d036e1d288c881933c2c4d140a9817a35ea045ceab1e1629ca037c95915fa2b5c115897680b328c454e822d148101461148b0280930d2c309404796422bf41168ad6808b34541b54043874604a201ec5030aa500e62948d08804f0e3c29484f9182100965c88eb68047081c6ae40198096023465e40038032))) (q (ReplayFast.packedGroup 6 0x6343ef81bb111106360c688d08073003c3a980390e9906361e5841501e212840fd846f09b6063403c8a6683773bb42e141098a520422037c52900dd04261c78108836b28541cd8eeb0df5057634b8d4b02c6035453a410d836a04340ae853d1c3e3a2a0aec529036a043429e89630a9104360da810d02ba3b4c3be415d836a04343bf83af02b900e61d78038836b15042c981bb036908165e5882c837714a429e85490df22d2c3cc8bcf110906d60868802830f1aa45e585d30a2611fa086ce710219029e05387488073174c01c415d871e13e41a98ecc825f04bc2064157871619a2097c187025e02d405580e3091904be0c3812f09ca063407180c4825f0e940ab81e8821b003c083c2bd0906295a062cb5306fa138c6a440b1872a3062037c38f1789003e3c68495001d006e22f8a32801f1e3403783bf003634dc007879c80df1e3400d806f07e21c340838db90a2e147428f859d1a8901be3c6801b120a0efc1cf806f082a140405883e50cf201d40868231018a09942338a3c821b168c2df85830afa289c39189a2818b1e341df839f01620f94007823104ce0994570808b0ed902c600d878d001e0f8c1ae85e10e2e294a037c78d001e006c1df839f0b8a1d9c03783e50cf208c4507802f15be099c13289c5010606040588df109262882058c76b13e101be1f18a4b039628ca023c283160d00861dc8efe80370084007878d073e006c4f683b907ce01bc1ab815d0815006e010800f098615043ee8a41152e1434615841f15062f6c37086a3004224043c683bf17a2390432880470162006c1b2406f93da27fc647831b09d1016639b875d1da21d12023c00f00421e341cf8bd10c9e194402c80b11c6a0314023806e818b095c1048bfa80df1f744238aff163a0824131402180de27fc007878d0e1a36e431085af1b22288457785e102ba0082037c78d077e003c1cf87dd021a0f940378087149632c45ee8e6100aa015c53a406f8f1a0efc1cf800f0fba04341f28a330b8a168c37784150b7e160c13085810afe21ec09780c70ae601bc68b80c50c8a2bec28b8bd309d104be2bf85830b8a0cd400785290fba1e341cf87170d262fac57d856102761d0c29e85470df21bf45a5868d025e058c53a80d51a960ed41db874e825f07d40da83b70e6104361df83e30cf2021c20a810d08b608c4730805500ae28b2086c087082a297c51d8a27045238540178a24820f27b44ff8db90b5e364451040cb88aa123a060cb850eb101be063800f004323fc0ad871713cd003e3c6800f199a0082027c9cd0216259a010c021009d01665e8870d045e398c0374021818200842b98f57082a1e340078059120a140408380cb08ba0fec05840cb809a1a1202cc0c1004215cc7ab859d001e032c70a80c507fa00bc247804d00b1032e06080210ae63d5c2ce800f021a099456e40c1801e1e341df839f07ce1e34060800f17a217141ae86a5153a17845558233129a072c3178a968183003c2a080c10a52143454b891d07bd03063c683bd001e0e7c06b83e70f1a17140078a1f1ab234d2010c78d0042003c268404182ee397a010c78d0042003c720402180821274007878d073e008448280cb141e01543918d791ba20d6c1ae83db037e0302065c041093a008406581078a02025a010c0210f1a003c6e840cb801e24c2010c78d07b601042ce800f073e2f4432780b106ca15b41048021009a317c56e80550dee1bfc0168ece8043003c1b282d30b9a015437f802081630efc2bd40418082013e0078e410f1901063c68041009e003c1cf83bf17a2193c2f586191e8202c40658e491a6e24045fd40cb9a5a003c5e8878d077e0e7c065820b041205dc48080c11261032e696800f17a21e341df839f04fe161c1f38d37120224c40dd80c185a2397a058c39f03b619d41c38d370cca05dc168812f0bc2397c76f85c508020994136859080470264011827e80831e34007839f077e2f44327870d0bd63d040208e6f041202c40658df3001e2b72058c00f0bd61e341df864f1e820e7c5e88e6f041215b416980208083003c3c683bf17a21c34027839f049e130c0ed83870d56030405881071d1e010420d83e703b62d3c16f82e1150624c455585a113d6104c20f82d90dc1041e3c6800f17a20efc1cf8e6e809f0df40278259048e0e0408341bb837e06ec01f8176820f003c3c6839f07ce26b449889cb020e25340e281bf1a7a3cc2027c30505a6095c12c824906fa003c5e886030ada008612784c3135a28c44988021083e10541028a830d422f8c02746ab8f1a003c5c38a2912610c161be878d001e0e7c5e88e6e808f01bc18280468c7b0abc355400f8f1a003c24ac2af1c7e1aaa22fce6117b90f7e27c83de87e327fc1f88dc287bf3a24337878884c315f45b04103870204e45f4409788c6117c2c0863c801f270c007878d07be025c0818055073e241403d872317fe2f5413b8c1f19ed040e04b89c307be01543c6839f0a82088403f8e611d3200b413d8277077a29541c0824907ca0c0c2c28f4104c2125204bc9c307be015442d800f082a1e341f189b5120a14045ff8103181a025c5118909147b10541f98517097712ec4854a2393e2305c51149b580aa216c110807f1cc23a6401882311ab2288c4da8e5d0ae526d625687a3136a365c4484a239472288c52e43df8f1a) (q (ReplayFast.packedGroup 6 0x1a440238917105635ba023cb511a7e1f3a00dc3fd0182006c023876080d3095c78e404782020f2c293802d09f2011c1588ba506ce22a429d85470dfa221c3468169067e06dc0348678808f04041e581dd005a011c12280ef033207ea023c101174a00b42a0865711a2034c70d8cef0b5615ac07885f70bfe07ec1d1836705fe1a240234101805a344c29384a9115101661b38a0480370e8c0168541077e006c0ed810100b2303c6fc8c371bf633a45aa8d5d03d209a42f34101805a117a00dc02d07da0164080802d07da0164293877109e214ec2a386fd0b3e1a3437c86b90eba05a400d88d10c2a0cfc185840d036d006e5d283bf00360f8c61b8dd30cf1006e5d2801a896b386c638401b877e12d46fd801a896b0e8c2d186ef17d616fa206c2331ced0166293877109e201621f6ce691a260fb420687ff02d200b415a819714050fb6734802d07da206223fced11125103629384f1035610321f6c53d07d90ff606083fd07c21d845b282b111d90ff6060802d08fe12d445187610a4e0ff425444b588fe030401688a90a4e13c429d85470df60b1c1d184b5094e1f645a88691138112d629384a990ae06ac40344a787462e0412383c5058e07746d28209040e187c0c28c71114207ea23fc0c1058e0e8c1e28357094e12d40ed848d1baa0e1c123847f09521d1225ac0c1094e12d41d183570a4e13c429d85470df60b1c47d87408953149c0d58752894f030401684b50ee1123615a8f0888ff061461b40c1805a030423f84f10a82226428386588633149c29d84f10a8e1bec5a8831903561314425447f8ee221bc23f8e71100911fe27c85270a7a15ba060c02d08fe117c29384f10a76151c37d8b510181117e2a0845e88ff15043b8845f856a179a22ec5ab0c1906c612581b087fb02ec1d38df903d2132c0a78be91701066649b819887db22545e78b4b07fa1f9a1b7c6d10fcd07e607785f303f10cee076833a85b32f2c69f882883570edc7a841a3871a14ac29e83b10356151c5e281a30d2d00b60a287a3005a2e740a28813028a00b427c85291da238fc4484145805a2e7416c81450efd0cee039812485b3051419d82d90a7a1aa40078784867705141b7853d08ba0cea1b7c02d095211fc3cf433b8a4e152437d8b5107cd0aae25686a8830f174c3f74145867612b40c38145001e0aac3f6433b855605143a242ab855600b4293853d095a152471f845e8557051429e800f0a4e3bd4136c6fb16a2104a0d8c3c1148d051601681b104da0dbc0a2426d8e061b3c136848d0676224a136c2ab100606c6293853d1dea123429e845e83570e340d8826d1ac21a3c0d58f3883632d241c6826d036235820a2c0f30bea152c0a283ec88ff17d423f44959c761eda249c02b01090bd61a4861285570bd4246802d05660eec784854101e631ec2fa82ab0c3a11fc5c88bbb0a1a129a246ce3f005911fe079814488bf1be45a58bcf11251176689802c87fb0e6c293859687c30d5c0dd42f5805a344c27c82b305ea152c50a836f895203cc2fa814510150bd637c86fb16961a445a88bcb1a7e0bd43d587b70a7a2f3c34987b885eb23346b78c9b105614f45e78693112506d60918125005603420aec3e1070d014e25484f70a8900e604a8b45198900b645c8053095a1dd4016803902ba1e2c5e58e690e561fd43618a1482bb00b4029803917961cac3618721169639a42548527036a057440b41b5901628543cf415d8a7a0edc0fb81f50a8e03541fe402d80a612b422e8527007200b4410878b056a39a43fa84f9142a0bd437d8b511a7e1a4c427402d80a600e473484a9036a00b441f87870fde13e41db815c805b39a429382b5120e02ec76f85170246049c06a80e7005a2d541b78e7d102d0dbe2758e1106dd06d640b83b7036a1e9427c815d8a4e05747688bd1112506d6254879f036a1f7a029c47f00a6061e0518527030d014e23f805308bd11fe23f8053001e207a23fc05308fe1c140078844890b13e43c2447f88ba117e5e5872b0d861f742a5445d801e1d2a209cbcb0e99102e0518e9c80a7014c01c8a491cd23a2415a854b0df62d441efcbcb0fdd0c6e06a81631c39014e205805309f21e22029c40b0a4e14f42a486fb16a200e452482b500a62f2c40e8ed10f05014e01c840b0a4e14f42a486fb16a20c6c20f8307082a36e42f783df1b2229e40298a38881b149c0f882f50f150f7e5e886211b722bbc51083df0a2e12f41d081ef15aa1c1c65d440b8636102c293853d0a921be45a583b7090a03540fa83fd82c60ff2205c527076e0c6c0ae8a8c87fb13ac70e43f18736281a1f6c4f710110c6e170831a87cf2f2c3c343df8a4e1e2c3e18939109d0f6e2f78d9086df12a427c879e863715044cc43058e82240c3a642f58fea3b4442842e189f213dc3cd42d9895a1cda01cc8a700720b8409782d90a5213e41a9838f178a14f440642e19ce21e3216cc0390f41068e0d18ae485a30ed42bb4283801a1662108c589042109b62958f06807311c401c426385ea3772130c51d0ac9093e1ae867680a71684029422f87720fb2114c00f118108862268ce48417015411041bb855e1b7a0c6c38b06dd05861d88b7e825f0ebc1d887f0807300e43d285410b2613e429388931da2205a086c3af07621fd201cc10d095a12a445385410cae00e4078812f02c2) (ReplayFast.packedGroup 6 0x14f46a586970a8e2e3400f414991b608a2054c537015202f44f44109811e005206dc52b0f6101be4608865030a052406d88a700de1f941c681a3076e14f427b88b10f4a16dc5a581f7168e03540b183fc80df0edc29e8f1900de042419e877b07f2224a11fc0e709410616034881681b708fc0c280db11b6006c3d3418591b6061211fc5410cae0ae452b418581b600b20bdc4671eae10542918ded097505262a088c1001e0522083c2c7074a054c694850b0ae1040603e835d02023d5c280815501ce138a080c5011df5007e025801f03c903de1ae839d03ea07dc0b180d5039a15c40388077070233646ae40f183b608bc6dc84731711034e11f8ef680d301a443240cb8142027c412406991020f2c4698068812b303c1e58cc5012a0f5c638406981ee0f2c2a08efd01960e8c069835d16b22ddc607837b09ae2bcc1038d9900d20bec2448cef0b0a31c44d8849b056d034e06580f101ee3bf4460837b12b2150476586f90d660e8c1e581dd0cae157406985ef0c1a0e04080817b06b22bcc73c4101879607741d1855d01a617bc30682410bc622141d98dbd181d032e07b83cb01960aec5bb40cb81ee03c45ac85411dfa040415e8e97079607742a0855d0cae386c67780d3161e17745ca8f33181e14146d48b130bfa2bcc24d8b070602148c3188d5f0a72032c588410187960e945ac845c81ef39c41418107049a03dc007839d045204041638357021d040661b800f174a374c1e585410a0e03740808a4b07c619e207bcc0f01ee0f2c6fd8c37001e0e742a08df91b1637dc28380dd1d22061476f8ba504b20974561424d981e03dc1e58dfb186e003c1ce824d06ae0a9c1ed856d04e616cc562424d986e303c2a08f5d1ba62d54283819b02020f8c2f3410f8a76037429485470df623ec3bc41078eea1e941418107181e03543f2884500d6043a0bcc39d05760fa2083cc0f01ee0f2c6fd839d020e39446c5817906ae093215bc53905910a0e0788283001e1504332428385060af42a085e6850730dc15e83cb0a823a0452584db0ab90816102888282f30ef4784839d01ae07f46fd80f71b163b7c5fe82b71b81041e79e802c81e339c408340c581e2234c7a7837302e605e465d8283018a22f2188c8d306fa3d3c46a8d0f0aed09361e58dfb186e3d746ae8c0f074a3a0c1268d8c848f091c66c417d8af605542bd817d00ee073a083c311109a0c4408383cf06f619a21e7c7c9020e08a427783a303ba0f2c1e685410cae034c2f7855d001e18340c786fb0e061b3c1e781010d0a0d64428468587020e8c47d43118622041a33bc4ef0e3519ce27788c088bb157432b8e1b08b90c4611483af0a5214ec1884669801e0f342a08657057e1b62188c38f0621199632b8100820f0f34083431189de2f1a126c1dd062209341c346598a6239545b68e3d1909193e03b81c50ce5184e68786038a96047a165c537059508b6116895715d608cc55d45af8b9e16ba02fc05f094917fe1ba8cc28bef0034004819c8be70464607422d8be608b411c89608be72c0411589908b9f173c4bd826c8b9f10d4220844312fd06a64f089d3035224ba2e1c98b165e10bc4c045af92fa26222d5c9ff148a12922d1c07900e600522d0c119193e12922ccc12d134d0ca611f83288b2f2b8404544f5833e13d22c8c1d1039a01f4282455b856a156a2bdcd5711c6038a2bbc077195d15c671381cc8adf245405c456d86ae0b1c74f85bf188a1694771456b8572048a27ac4f50e0115960798e208ac30d4c34d42cb817a119c2b888ca85470e0416582a288bb077460783cb11a2034c662845c83f30ac412281f88a9703b400a451381e61b9a274c8d31e9e0df40b98179195e344468744e58a5e1b6a271cb5503a5132e08b8ca8896b09242e741f99e2e0f1c0fc44a9871e14b4685445f80e200521edc3c517662acc1ed8652887b03547a481ce829b05340aa8014881b091c68743fd8a023872168c33d05a10fb620a8bf11b550f866548cd319390dc66888769024d07be6d584fd0a2e14641f98558829f0e94515814f197607ba19bc3af066e0b141b8815682db1a2c0b6436f8a5e3a9218cc4fd1b6909b65958b37087a262a095c3671b29007e095801e849b09b4126430b8c2e18da17fc16902ce1ff200dc01b1171051e1da8617028d0b66101899c81df14ec7a1401b8036149c060835315ed006e00d84ad005a150406084f101dd0a9e1cf84a704d30d5c15b419980d6364a077c5071509011e1f0863c8037006c01680470332011c00d802d01de13c4293853b0a8e1bec5a88bcb1075011e00d804704d213c401685410bbe141c5488e690b9509b604a84b484d300b47348770808f011c00d80c10a4e13c429d85470df62d441ef84f1005a15040b385071412065c1ab835514bd04062a086dc818300b44604047803600b402380c1020206660cc85270a7613c42a386fb16a239c475e41999ce21dc2080c1010036011c060854111b20c62080c01b008e030401680ef900a20e429e8f44818300b42a080c10bbe03742838a911ce2172a060c02d01821dc4293853b09e209b42a340c18742030407782b31a5617d40798c7b054e0c741b240ef8a4e14ec27885470df62d441ef81ab098a213a060c02d0d5a13e429385470df62d4416c40478036149c016836f09e214ec2a386fb16a2))))) (q (q (q (ReplayFast.packedGroup 6 0x130c0238541031e1a5c37c86fb0e06058c0b586b30d221b3c759865b027608744428359078a3a6c10a865705121942060c2d3004a219407b80c1076e06c2060c1e305a6009407b84c301d6030437d869110ca0edc295869702c6061402385411dde08761ae85908363130c075853b1e3220da0c2c2d3004a03dc29d84c300d2061457881b11a9e1d0a0d8c2d3004a01a43f641858a560b4c01280f70986219402383b7030a0b1c1ac81b1043a19cc0c786970df61c0c0b186910d9e3acc32d813b0ec20e742f2421d8d0e30c20d8c52b098603ac760874a830b0edc29584c3030a19cc34b816b0eb506ae27781a2830b14ac2778ec0803f1a445a5801f03ed060607981b082f70f7c40940e583aa07342758896804b011c0728024820f0d6408340eb89de210a072cd190e15033641b85fb0f7d03060c787be804b011c06081810356054c07280eb09d605ec3b387610ce601ec1dd8b5d0cba3b7c12780cd0a2e308c012824b1c01060607280eb0182011c3b382250ce5039607584eb01822e740238181074a054c0d5870b06ba0eec5ae865d1dbe093c71385171846039401283811c01060606080eb030a08ec0c082510776011c1ae853d055619cc471821d1afe338c126895f18ba18142e8848f186a00c46ba85f518fe388a128c04709de230411282de8303011c0c080c0847703ac0bd80c1008e3a5c73d822591c6087603d8f3101f231fc7ab80ce81d705ec06080eb043a1d84023815316ba197476f8e2b0bbe308c01585cb010606b4548421d81d60f640bd80470ec20e741ae821d0a7a151c37d87030e7e1a444668b5103b20e6c47d8d6f05860b1c3a582510d820ed43ad421d973a1d0c075c0c101d61c2c023815316ba197476f8c23036317d465441ab82a60e9416383591c4d06061ae839d030103ae0c2853d0a52151c37c8b4b02f603040d880eb156e2304075804706ba0e740d58e27038e2d9a0d5c381060e14a41da8d4b01aa0eec0d58dcb1c0103ae023835d073a14f429485470df62d4410e8d4f1d8e18143e980eb1df108760238181105d06c641b8d4f0fb106165ce881683030b1c0758e2682f70f34385410188161ebc3f540c1808e03041ae870a81d70b1c10e80eb0299030602380c103aa05540e983c90e160e7408085f518f636fc19382ad0702092c0bb8cef172a35aa080c047058e0874075814d1cf231ea060c70b073a0eec0238b7702022e7406081ab0a0219e411285c5051a060460a81cd11de098a060c047018205540c28777143a0a5c0bd8c44830b305456288f1052e05ee6778bbe8183073406085f70bd9040602382c7043a0f04080839d16ee03ac0a682c7073a16341e08e791b1a2ecc2b482971c6504062a08cc881d707840d840e59a5219747568e2b0339030660a8ac500c60674112800d135d011e16980ef1736120c06082d3008e03ba057c0c105a603bc00d80af045213c4007854101ca2d9428388f6815f0f246cd83a3056202bc47688ce81cb0b4c077854101ca2362057c3a3048a0ac405f80af020209f44e480eb0029039606082d30c7a03ba060c185003614a4060817b1d9502be12580e508d602bc04c40eb81d60a8a0c2c2d301de15940c241ab8be218746f0418585a603bc5cd82d301de0a0c0c281ab01b9061616980ef18f617d42a0828307920b041ce83e30476119c0c285070946127c47b828f0b62183211dc5410a1a021c2e28a5f128a08ec547428385a603bc15080dd05060b82150c2d301de17d42a085e7149615cc28642838bea15ca0d5c2e1030b3d5c14d857282f3119c4d54149885a2cca027c04f161105160178ad0821f25bc72c8b1082030ac412283a31acd03be43280f701de04040a48069028a0d5c163839d0986043a0a2c17906ae0ee468d848d028a05ee37d8b5107ce1e8a0bcc1450df22d2c3bf8c310e65052608080f710ca01a43bf83b70291051e55b816b16961be46758ecb0a22150c0a3414989860374294869702d61e5a0a2c53b0986037438d4021873a0082080c0f710ca01a4080881681df03dc432806901de1e94080c529035503be3c0852901de1c0c3678bcd100d03de46080f190ca03c42938101054201bc238814506ba0efc1fc80f702922ddc6f382b502f23afc6e4883282f311c42ef87c11126174c1a08a628293003c2098b7d0609040603780f110ca01a42388283028903de03780f108e205140a4835d057605e2078c06f01e20614432817b11720d741ce83bf07ca0ad41fc8de7076e14a408085c5059203dc27b88b085bf13dc41e40f791c614f46a5854701aa1be437d8d3b16961a4405c8eef01ed0b26080835d057614a41ce83bf07ca0ad44718ce31a96035469d80b9023e30d411842bb91c6054c69480ab016a32ec0bb807103990ade00f81f482f701bc078800f02f30d741ce83bf05760f92078c18501e201bc432802d076e14f40bc84eb05c23d5c2b980d50bc607dc34e86b51816121415a80bf0bb2186438941798a521a5c0b1858f08fe1e92078c06f10ca01a401683bf001e0edc1ce852902f2076c29b8b8901e207b415d870d07ca0b7c23985731e260b846a54179801e00b429483bf02f20edc0bd82e11d821dd20bdc467001e3d5c0bd80d507e613ac6a542a780ee117a141c35d07f21c346e487fe82f7145c28f817a849b13dc45541a38736) (q (ReplayFast.packedGroup 6 0x1be0038d1300de0104295819f09ee029406d804100de0334052c007077e0ad45bb80a5030a1fea052c04109ee18245b887270b3e0292037c0410a56067c27b80ad05a601bc43284ed0e061b3c0ab80eb800e0b4c0c288031e060102056c4f7008239c40568d7110e60104066c52b09ee0332056c807021a02b43fd40cd8a7a033206dc15710c902b60b682d680a70d1c73f4041800e036c15a839f023a001c06d81b111260e7c15a8529077e2ddc3e783f1058a03ac3048d3f0fce1c84393872b120a1adc36187b51a3a076429e83b504021af412089ef04ee02fc05b80ad0fc6010402987de823b248405d81e90cea04740a58205835a152a06dc0db000e02ec1d381e902961aec49081ad0c0503c6076811e81b71f6406d8ac91ce21ec206dc7cd01b6150410280f70cae14a400383a3076203c416383591c12082474382fc81e30ec45d88ab70fa5036e00381850f5a081407b886501e214ec1d780db071e1ecc5e342059a26001a101c4eb0b9d07e61d08d2a81e3130c07841d781da34ea0d8c39f0ab502be0cf80ae81df0b4c07740f785a603da059c0b3048d06b6056840c8037067c00d40238702008a0d1c381064106160fc806880c7018c5dc417b8b7e1192003c0071089041e0838d2a814b0d2c31d4007800e00944408529170a131439380a5118105be2fb81cc820f0ddc08340a58d6e18241cc82030696029416d889305860d6c48d4157876e068a083c0f3199503362a38b790df503161598c48800f001c01288be814b0e441018d1c800f02940038ac902ad029605287ef000f001c7a6817a8183164c1b04007804a0294003880d159221e2054c53b015102c63ba8dad10c902a62778f10800f229c422817b0a7a0ec40038e3b0d8a2d2c0fb80d50d9a1b0c012871b1c263a3427784af11823d5c676400782f6001c0128185016202a43b3853d0eae0d1c28a40b18ce602a629e871a800f001c00cc8c906ee35040a58e53017a343c3098f310151001e0608019014a001c40180250ec222644af80cc800f030400c8007018a14f4079852b01aa0094058889910aa19041db89c6818b00640d840c18fb2006608380c1003214f400380d5076207dc5a586c50bf6031401282d70e8d041e00c853d000e035449a4019814a1fb405280c50182009400c8742818b001c062853d01aa0ec40fb8b4b0d8a03cc08382d702af009441341078cb62192062c0c1014a041c3f680a5018a05bc1a386c702ae1fca0b7c38d03ae1a4414f8b490fe60ebc1028e12820f03cc00340c1800e035401281070a7a0ec40fb8b4b0d8a0302083c0a5004a01143d640c185ae1252003c0a5004a06b400381070a5605bc10c87e90e9220d4411853d095a030210cc0a5035a001c083816f019e009410c853d044a027c6a689950e2a12b455c886b00f6083416c42259d7e1d7a10ccebf100105be0038837020e001c0d6816f0a7a1d846a78d4d095e22747ab867282df001c0d84107800e1f6204ece3f1181001e08380070bf6029401287ed003317ec2958d07068e1fea003c1ad0e9a001c0d68219020e0ec45b7876c800f06b43a5819f035a041c10c821d076214f41c6852b03ae304476b83d5028204f436286c718aa2d2c34885f5168e07dc7528cdd0096027432280030032001c266833702dd08760128756843306b410c4107814a0094083821d0f6a08941c58bc915921f2a112c7b717161ef210ec0a5035a009439c8ac90e75041e10e81070f7e14f41c58dad1c421f2210ec1ad0e8108660528742840b0b5432c41e782ea00520d8c0a5100506b6453884502f606b43f281b1076222e41a388fc8363009444041ad908a05ec3f2838d0a5638ec363869103ce026c2b2856a831f13bc43e418587623d2a0bdc0a5102d054e1e28332820f02943d840c5814a00943fc40c1865a1522052c0a51dfa2d642258529018a230429d80c1020e34fc39586c30eea12b43398544820f03ac44540c5818a02960128e71173a01a40528153020e24143ec88370d2a3542083cb9d028e01a2052cb9d00d239c40cf8107014a05ec20787be82f701a40bd852b068e341a0bdc0690f8e196c0b6ca190d8d029660780d5098601a40f883d90e961cfc3a88347075e196c1218c851dae1b14052809d027a1acc14582870bc631c46dc86150eb60eb410c816c820f2e74460853b00d2041c33b41538eae1d844828147898a2302083c3471d5d03ae2778339061503962fb8ec317420342060cb9d00d10096169802500d2011c07b853b018203943d8865d0a52130c57885470df62d440bd40e585a6009407b852909de03ac07282d3004a21941db80c101ee14ec02385470d2e1bec381816b16a21b3c0a381531a82041c102865b105d051e3df865b0fb103ae169802501ee130c294867305a6011c012886501ee03940758359058e0304760873f0ec22464302899e81cb0b4c01280f709de039416980470a52009443283b7018203dc26185411a961a5c06a816302d608740a987d3073a321c5778ef713fe198a072c2d30a52009407b80e5098619ca072c2d3008e0d740128865076e030407b84c30a82352c760869701aa1cfc0b1815316ba093c07281ad0a0903ae29d80eb028e1d6c7ac888481d7051c41740c185a60094034881705a6009407b84ef01820b4c012886504860edc0c2852b01ee) (ReplayFast.packedGroup 6 0xe346c387a483d3009c3bd41d783ae0766738881683af04140f1802700331f9400d81410f4a33f4440801907623b5431f41419a861e92013c1d7004e3cdc0a0402783ae1dd40ec835319fa14d40f488c903da324c09d809b0ac21fbc0c38027102507a61d28881068a205a0eccf370f69075e738877481bf0e9464980df181e3cbc61b41518a7e0ada074cf470a6a0be40a880e8836323cc2cd40f583ba0a3c6ed80f480c738e40318a1c835714cc37a8912834714cc68b41999042174c4304187830e204a0b4c16702d21ffa0c8c8df118a0684470418f9e7e006a0c6c121008b0d4c0224185897a34f4081837504f105d60df864e82e73a8c74a416d8872358a003c0071169058600384b082af001c25c4147800e22ea0a1c00710210506003881a827b001c4384121800e1ea208ec00710bd03f6486840081f725340d089ea811f023c08a8e42806b14d45ae8034818713f45fa40659966112c284844b08ce14d4061829d03f607fc30780650e5e07b207bc2991a8a0dcc37480fc81df0e345a640eb89322b6a06fc5351455037626484cf0005031e03e85c4816302fc48940af815e02c41a387e716e21cb4367866b10322d641388894816302bc3f28b710e421ae40588b59112630dc30b830881630d1c3f28b710e5a1b3c3358816815f21f43e68e710ff214fc0cf809d86a2007e1d88531071a19ac0b0801f0d8901be00788c11aae01bc6aa4035806a001c43f85e1115d02562d78203012a09b421c8b2c812b1114594405f9732017c113408d804a01a65f380358a6a003c67888c0801f001c0078d431185003e440800f004b0f0c00d400f8036178401289f90986076c1d388e50d76233c008800e804f06345e54025804e006c0128d431099009600d83c30036009c0128b591a8630dc60783cb174a1afc0b982bd1b42112c0a885df105632e457a8c23006a25ac1158ac6804b006c0138069011a0e3c6a180250ff1023600d80271a8621b2034c01b1a86009c3ab4045800e2292013c04500d2009a037c3731a5d01a679f8b5905a6303c1e58ba50d7e0af42258db702a232e461180350bc2182443d4027800e218c003804505a6076c5ac8c37079605cc0138c0705260e8403486bf012a21242ef838717f2185c5504069800e223c38286bf1061011640b80410a7e0e54058404180360f0c4534027800e1dca012c53f1b59006e00388c2801f31fc00d4007800e003c385401b98f617d406f4007803601a4012804101de1fe400d8007004a0104077802700821e4a012c01b00d203ac05787fb01d6009c003c007008203bc00d800f10d9001e00d800f000e02bc439400780362194034800f000e00940468802800f006c00780f70452001c3c74025804a003c3ed801b018e04f2012c00f003601a42948024805b0b2c6a040258eca201c42b88750cdd006e00d800f0a82188c30a80fb023a006e00d8045001e1e6200dc0410242001c007854105a61314460859306c60644171400f803600b4012801b001e0abc1cf8c7b0bea2e0c47681a3119d009606e806f027a0874294802500361fec27c8a151da21bf4434868d0332059c04e413d800e00943c9406f80de03765ce801a80df037400d84f9069a01ba06ec7a50036001c12282af073e2f0c63d85f517060a944768bb6803703740cf80ef1102006c734813c8037037400d814100d20a4c5ad87e4828304f443280dd033e03bc29487590baa1fe209ec0dd023b34fc39586c3142a205a06ec0dd1cd203ae06e80690242047206ec13d0f1204f407785290f2234fc390872b16961b0c3bf853d0a8e03ac06e413d823a21942948041001e230409e84ef1d82205a09ec0410ee904860078146811b0edc262808c823b001c3d240eb8a7a0edc2a381f703ea13ac18d82e081bf068c10d40db8f7620d2066ceb91bd1030602b81948153304c65581ea814b119c0eb856e808f05d465b402d8aca010400d802d0f4e0104023801b098a1e42037cdaf0c6d014e16786008097192420c8e8e8083001c03780410562144a020c06f00fa0104003886500a60edc02582b50dce0354052404b8096219402983b7008214ac0cf80a9035603da054c0530096219443683b70a7a0104037838d1e320f543628b4b168e07dc0b180d507fa063a052c53d03ee1a643488d77024d023629581aa80a7012c003818500a60ad41df8b770ff5014e0258865000e0614020852b00a61fdc07b8ecb0e061b3c075405390ca001c0c2805301ee1fe2029c3af02860102025c06f00fa01042958007014a14f402583b7011a0ad4029408d814a0b4c2a086570bc22b24304834b098a2c8c06088a280a702a45b8404b800e010403e852b0096215415a812701361a5436b404b8a7a01041c9852b020a0ec41a3805302c23214046804b1dae037c0a0813d0cc102a6390872b169619b40fb81210dad02960528e69102d0296738806f05a601f402080a90fe620544018501082a36d41d784630b023b5c517813b014902a67388041072614ac3f98803075e02a2056c4e9016e0c42052c36103a901be0038d1300dd014e29e83b100a501be052804100de001c05682b5077e2ddc43b8007056a14f4020852b10b20edc5b887210e562d2c33681f70dae035404d8122815b02b444e8d7109de03dc43b401f803e1b1a056cac9113502960378e711011))) (q (ReplayFast.packedGroup 6 0x16c197808509b21c42025c7a505ea0da40828a59146a296c06489a100962972014c15b012e094c4ee89e3125e277c00e8abf0dc208e436a89d703263a9c014409782ee1cd46ff897880a7006c04e80b1012e014c12c8059811622e2029c0230036016404e805300021e9400383a319fa09fc08d80b7022e02b417980bb025103be50680ef129102ee263890f032102b616383a306060f14353815880a7095c10482f1096a010c30f851f00a5025e00d809d01622b8400d809d0162008c16383a30002025c05b8259015a239c0944097812e02ec32280bb000e1684011805901760c7400386070b9902ee04e83a304fe0e141be8007012e000400d854f00460b1c73882b1017503be0d089e4817f282c0d089e28177194c05d811f137e2e8c0a940bb81da291424d81530a46135409a8194813b096c0038023058e0e8c04e85f9070d02761e28022812f008c1d1801b0aae146c04b825b0251025e00d8f2d1172006c7968557000e2a8c546847708f629dc4d683830892045c64e405980b2008c00d8cfd1ce20004158809714d20b1c1d183c507b612d4310861f0c8a16342d58e2d180237f204bc09700460b1c1d1826706fe0bf204bc01b00460ac405f89130a6623a42eb861f07b5016600083550f49012e23c8160807f046464e84b7195100a613282670b2d008e003804b00520ad400083670562340c118804b000e0ad4000803f00460ac46818367023600a402c845706f2022a02cc23106f22eb4045404b856a00041b382b11a062874003803f0562340c15a800106ce012c011826504ce022a025c60715c2253a022cadb0acd00fe1588d03017e001c00082b500362e9c489836704ce287462d82308047222c01f82b113da0ad400087a500460114095811c808b001c738803f056227b415a800109fa0d9c2e2880d0f4a008c0b28a05183a2b1201fc2b500021e940118e71032e00fc0258cfd008a22343e880ef0ff9012e0a18f35028d01160008e71056a1e9402581970089012e17f8165101d01163d2802300b100fe00087a51ce20ac415a8853110620040b282171a062802011c34f067e220a003c2b5114e001c08c801b0e32016c2a9852500ee2fd467e811b00020ac401f8045071e04bc1ea86c50d8e2d2c5a887e10f4a393c43c880d0746235c5578641116e174430281ef00460514042404597ea1e943f2838d1c9e0d3c1b586c70d222d445af813b1dda2abc3208a5d110217443028c6307463a4c045403f8be6001e00087a5007e000415880970096027400385531c5a01142e28ac505de1732022c9ff194a2fc2003c03f0b8a0ad4158804b012e00fc00382ef008a173410f8c8f194a0c543294045809602740008e2c800f17140228657000e2c8204ec0bb009606b404b80f11b15012e025819b013a025a086c5c5012902761d18001056a02741328257040e0b7408f820503be0c5c1c3409d807e000415a85c51906173204bc001056a006c67e8096807f000415a803f003633f43d2809782b60da40cd404b8352012c0d081af1411012e4a281a5126500fe00082b5007e063432b83a30562012c12c826515ba2404534830f1a05012e0c68657023e29a41b38f15093a025a01fc0010aa615643d281ef1ce2043420c804b023e127401f819718020f146b2819a807f154c2ac82b500962fd4086841702f60ac44ff841900021e9428d8517074602740cd8367058e04a40a983030492040c616803e813b154c2ac82b500962fd4086841702f610641d181ad000202740b9827f00761bbc232404b816e012a04ecbf50aa6043420b817b056227fc15a8e7103de00043d28cfd04b2027408f410d812e2fc204ec37d0276105c24e865302fa0cd404e810d114639ac401410d90aa0edc401409d821a0e3c1e886c70d22380c04e417d9d362eac6ba41738a360e8c0218e8f06ce19245f8841703d5012e28d83a3035a096408b84cb00963272056cbed0605000605682b5114e006c67e82b502fa05cc00082b1021a02741c685530a4a0f5436286c716961a440eb881682fb006c0f7817c83d705ec13f837f1d6105ee570820902f505f615a88a702fa07a600c88c082fb07a400d8cfd02e60004158817d17ea22e41c1810d116221943f284e5084e0e3429789ff07aa0fe4363889316a2190c10b847d146d07a600d8cfd02e6000415880af110239cc1c48bf5021a22e440b87e507aa14bc36286c716961a440ebc3b11d4a079404d813b087a047a0b9c1730036140c2e280010562075c2dd817283af251c543842d087229f453889ff15be17320b9c01b0a0613fc0b982b50036140c44d41778e6a05dc21c8421130905de4bf842d164d05ce00c88b2816702bc44c40778a32154a000c01b0232046c03e807105620ad42e2817719e2154c0e581d703d207ac1bc800100ee178444c8a99046e299203bc2b500fa046c08c801b02ee154c0e581c703ae0ac403885c503d207ac13581c102e602cc03b41eb891e022c44f41e995be16542af82230461075e00d81770aa607040e381cb19e2248405783a3035a01da0b9c37906fe0c0203bc07700e20a9c6ae817282ef01f408c801b03ae01dc038854f193a32b40d6864519a605dc69c41d780fa01c42ac855709fe0f8204ec7db0fce00660f4819f03b2075c00c84c3015e0b4c29f809c83d307640eb810503d2) (q (ReplayFast.packedGroup 6 0x407b841d033a16c407381e7065d03de030820280bb0004096871c803f06f42858cb8801703dc3d2805d0016006c27f8001021a087400f85d30f7e210c7388001102e0b44417401f8f4a006c00584ff00ba03dc086821d1ce202bc1698335116e205c29f801f0fc1043600d84ff0386140c0ec810d039e06640008173110a05ac2ef85c5142d073e0cc88a2821b0cd41d88b6d076212a43f040f780ba006c0cc814106c1002e113805d0f4a073c0cc8e7101ee002c200810c839f1e940dfc199003606fc0a4400b801600242fb81cf029a0d820b7c41d0b62192a096c00901da067201fc01b007e154a02ec7a5044e017403e819902921714375817b184a31ea02ec7a5044e006c02e850302de1714738812d025505be0cc81490f4a01740b788dd033205243d2801b044e01742818001040a03cc690819c840b1e94113805d0332052400d85030e4a1714000854f01e606740a080a9129d067608f82051d8905be00d8503039a3b2463b85ad177d04b6200865f02dd01763d2822700ba0396659801a80bb074c7388147025a067402e800101ca047a113c7a5044b06640a4801b030233c20afc1d3028e0254096815e844705cc70b83510c71087e0cd8942843b0664000821b915a20ea10cc1d51285085e375894283ef07dc4c741898b8a05420bacae30dd6049a0a8c17502a105ee0c4821714e205ec53e421783520634535421386b20b1c2b883730651062653c8a6d03122a1a0ebc69f11d21654093418b98fe31cc64584bf0315000e0018f530c5a18ac547400f801e23020eaca8703ae29b20ccc20d1172066400d82130486174c1cc8bcb0e521ac40ea82550136325c3f2421380022112106c5b9003508162d6849d083a080e761811e840332a42ab41998036195400d8f2d056600042ef8199154507fe29981ab1a2e112430741f7931611ec49441f58e223ae433841eb88d20fbc24841e98de205c40708b9283ab0e5c69941bf8a0606042a941938ad233120bec17314c100d60e5801b096600d207bc01b03962fd401a801b0caa072c01a835d0dd617140be85e10b8a309407b4035837e30dc01a881682fb064c53e8a8f02fa29c201ac01b006a072c5fa86eb0b8a054400d803503962fd4375817582ea06a40ea8a8482eb29bc0ba8a6c82a32a3c5388151150d064e0f4819303aa29aa0f4ca7b031229ba01ac07d0eea229c19a81cb003600d40f488c103d62fd41d88f55117107ae29f87d90aa6156428c89d501aa128c64e86450bea114c0a48bde83d3006c0df81cb038b0fd42a9404b9452154a01ac01b006a071429a81ed06ea32e40e580ab0046012a0abc41f02ad075e21f88b083ab10ec45841b1895622c20d7c4fb116106b621c88b0835310dc45841a589e622c20cdc4331161064e21788b0832310b4458418d885622c20c4c425116105f621188b082f710844584177888a22c20bac441116105ce2dd88b081a70d5c069416d88aa2ef20b0cae30361007600e816c8297067c17a40e9829603a20acc00111d9054e1c78b6d07a61f14363852d1b39054621a88b082930ae400082be81bb037477940eb939e25a40858b0a819703ac20e40a38196028a0a3c1d503361e9204ac09508ca22c2086c10d116105160758566828707a4453413f81d6142209ec5870b2904be1aa835106821e52036c06d116100a62318029116104ae2308097812e22c2090c655003503fe23385f518f6322c25180ff09b904761ea86c50a62103c363869116963cdc0a88db081ef047459f80f71685047608e86250c5e2cf208ecb410c4e2ce207bc62916750196659853503b6047423380f700c904762338f2100c9028e39d80a30f95032e0658754813f028c3f0809f1081043e1a78349027903d607a828f17023d72034ccfd00d1041e5a586c51c89034e16383b901a503c61ce826881b71824440406389fe073a029c46f03120982025c07102e900a601480530096018c4c140c585660eec1f4837701920eec15980f31b9a0312064c5a90566036c04480db18f6333415986211de20c7473680c90cfe25dc2e2845b024213d458740db98f60acc32280db063a3c3a06dcc7b0566191408340c9821e3264706402f841a304c01781268177028c06d809f0fad02de440813f0fc9028e05080a30f7d02b6193859d0ca5027658f8b1908f626e2031c05308562632029c0290096110421489848097111422181488053170c597844708622cc2011c5170aa5001e1e28972800300043d28053056a00041b4801b004639c400382b100c600a408d8119137e027464e84a50096155c3228ba3065d00a60318053003633f415a800102b60bd4014855f06d20ac478d8d911589018e029801b19fa0ad4000815b05ea00a42af8369000e0ac42e2845b0b0629cc78d402980a60ad400083690036008c7388007056200a42e2845b0b7e311427e85a5065e1c44031402980a60ad4000801b19fa008c7388007056202b405b80bb08c200a205dc2b50002014c00d87a50562001c738802319fa02b44ff82f506d2056c78d894f09b21c4410940b7856a0ac400080071ce2008c00d8cfd00a602b41b480bb016202dc2eb89ff0c36180205dc3690f4a0ffc17a84fd02b6101c3888f1a816f322c307859d0e1e0da44a740ad86d2046c08c89bf013a183c025803108ae100a04ec451193e) (ReplayFast.packedGroup 6 0x23cc04c84750bbe171402880530122032c08d833102a1032e02980910b8a014408588f500be3cac2ed8587010e086202fc0610195014e090840900a2042c2e88001028e23b40d98d13024604940158331005a327c26985231296194c02983ab00be04bc142815310ad06de06d80b713f906ce07680ca82a323cc10c405191e616f40a8404b82360602016c11b00a2008c01a81b30096114c2708c5f14f600b452d41b382360624028c0510236031c0d1803514b50146176811b018e068c53e86350236031c0d182ed166603bc02886311669068e018805b05ed055e0ab8cdb1221007e13d801e8097046c025401b8346006a005c00b0035018e031801a8363071400d41af83d2006a0d6c551003506ae100801a8317062c00d41a983fe006a061c0c3003505c60b8801a833b2fcc00d419b98e6006a0ccc1ab003502c6058801a8047008c00d407780ee006a0c1c55500350606259801a82ff0c6400d417d83de006a01ec03d003505ae2d4801a82bf3cec00d41559e5a006a0a6ccd50035052e663801a8293348c00d414799fa006a0a0ccad003504b65f7801a82531bcc00d411f974e006a08dc4ff0035046627e801a822f140c00d410f8ab2006a086c5530035042e2a7801a81f314d400d40f78a66006a063c0c700362fd403e800102ea0542077cbf5003503a60008a50812b006c233809501d102d600d8bf501662e9c05a811519a63152074c01b0a6636ac5c9849100de343206fc01b000202f40938d410a661a7c5fa82cb016502fe22b8451016b006c299869f022a183a059c01b0a660004110860f022a075a057c60f0536322a055c9130035012e025801a8153155c00d40a588ea1bba04ecbdd11da0d0a04dc00114ad01be000803100dd025e4e8810b1619025629980a4812300fc3ba408b8fca229c2ba8864803f1dbc00f406f806e049a035c3b517b101a60b281af1bc5019616683288097012c72d83ec80af006c032818f00ae006c034853500de03a465c81ed016a02ac65781b280af006c06f87a5012a0244035810500ae063c49d809705ca022a04bc35f127a0d3c4334091831e025404887a5021e025c1af806b127a082c60740978f4a063c0878095020a024404b809b00d624f204dc20b1aa637ca04bc18f06d1024604880959ce21e940c785e106d2052c2bc409180361a0473880570f4a063c1608b7a8117063c16040578116015c1398df31971022e0fd81fd00aa0dcc6fb405d822a01662478058808f0004093403f836222e2016c63314fd007e045884080330dcc66b400b858e344c1d18001078a23b409381230252369402a800b0412081c003861f17d20f6c79983eb097e35b2005c0010746048c689800b0e122914008c00117b9002e000853303ae2fd2000c00100222302000c0010036154c0cc81810291000600583550016067c0cc8019005a05244538367071e0b1c1e0801b09fa05cc005806d09d639c40008817108a35841d886cb0d921abc346823d003e08540b183330c2a088a016c01b09fa17140be4019803200b4005819f02b602dc005819f03320da44ed401980160d5400085df003100a610c8029127e06a44a34019808e00640ed800b033e066401f83a506ce36e40948291029100fe023800b033e06641b4402982ee00a200cc8b9007e022c04d800100320dac363869116a20dbc5e587be807f22e400d84fd11e6197c57186eb177a002c01f806d042d00fe00d84fd001600fc0bb818d00ba1364491847b01dd0176493847b130d00fe00d84fd001600fc0fb4047803613f40058047177a1bac32f88f315c622e404e809112e20aa40cd805c812305dc492847b12e9011e45c801b09fa024449e804714b9024608d8a5d14b211e44d0405d89b22c5a023c1ad14b100fe54380bf0322136453e402994e206b40ea401f86aa01b40db40198332229a008c1990032229a005c00b033215940a4400b8f4a002c0238011003e0394000803f0236025401b80d1002600a40c18d048053039400f803f023600046098095006e02a41e0805d01a202440f0802903320ea45da860b123e025a054c1990291025e0cc80f8807f06640a480f3023e01f4112803e80bb046c0af401f837e1712008c7a5008e002c008801b09fe007c0e180970a0600042e2805d02561c9475d855f041e253a02ec01b0a060172008c7a50016011c04b801b0a0600442e2812b0cce01761ff88f30b16006c27f8199016602bc10e8a9e8023006c28185c50036017429a81db0a0613fc39281990152072465c81ed022e0dcc1bb85ff0b6210740088d250a46125c15681488153006c02e8535000202a428184ff0e4a025c4a7405d8036140c27f8725012e066400080f700ba10742af8611041e03e6059822c812f00d403881c1012e03e41e2832881f3046c1c082cd1a1e0a9a04bc11b012e0b3407c82a6812f006c28184ff0232070401a812d0dda300a023c00b00361e9400082c706b2025c03e8071008e13fc0e081c70dd6084c09680998b8a05ea023c0710236046400d8001004601dc04c82a7029a011a04cc359058e0264140837d06ee389c0dc8cfe812f1e94005801b0282025c1ac801b03a605fc0a3814d00ee08fc1ac81d3028e05540c181bf0219025e3d2800b06b2006c28184ff1d420b1c0cc85c50292025c096c3c10e4a34c4601410d8e4a)))) (q (q (ReplayFast.packedGroup 6 0x24013403d89be0baa01ac0fb142100be00787a4805b04dc49d402b816e281200ac0050a11003600a802b189e03dc0068449021900360068015005600bc23380f7021a00b42848adf118e2b6a016c05b006100ae00a80f70d3e00b402d802b006a11440864035810a0024041402d806a00bc01685cc806b03dc00d80150b4e15f4227810c802b322c00680150036013401e4015801a183c0aa802f01de01243038035064a011c00a80af04ea26cc4a740158c1e0034077804902aa00d46458607002a00bc233895b12a21c3c0d7825f0c92255201ac0ef0c0e183c0068049005e119c01a8001016206bc4a8403581ee325401b860f001a03bc024802f0096101402a80351db6253a02ac155002a03bc07b8c95006e012c307818b001a012401789b31465012e307800d01de01240aa802f01ee0fec02f8509129e05e44d98950809303dc105813d1929005e002810c802b03dc30780170ba232540ef81e1003600dc00a810d00aa00bc46288eb008a19ec119845507f61b8c526403d8c1e03dc34f820b025500d6002802f01ee325400d820b08aa256a017c035005e27fc0338c4d18f500be01a802f189e00bc01a85b5003615f422780ee805f012c024803500ce03dc01780310d3e00ac030807f007a020a030c0f7006a019c018869f005600240778451010900c60d1844d00620024042404b806a35f4016402f805e286c11a823712d1012601a89ff00ce329414a8c54805f00bc50d40358c1e1674645402f9c6e2592016c01b01c2047a011c583003d003600280ee8013002400781428013001400c807700460fcc0874005822e17140168117000a046c00680290822002447a8177118900b608b800502362a1c030809111f200340048028800b07040174003805a01ec0178005009606c446080030cfa067432280dc800700b401781b1006a074403a804b0006171c32286470bc20b9c4a981411b7e0ca2016c005005e03bc0488a850092102401681a5118101262e2802f01de03f40bd402f800a045c08d8049005e024c01882211b46183a017c11702f6016c08b811b000a072c041802b023e024406040058096031c03e8071023602d40178cd3000900be03e80c70b8a00bc0bd404b9736012c03080c6809702a461b804b021e03dc08b80930189012e08d802d030610241fb400f8096060408b800f00e6048404c809f0382395c062c09f0b8a37940bd83310b5a06aa04cc181022e04840cf81550131030652e8c29184a28fc543409f8b8a00a204cc16d012603040064073830201cc01a820d0131003e0c0804b013e003c0a581c903f1027e106809f0242031204fc09f055e053204fc181022e02442ef80cf1512269404f85ca8197158c71240c98c121f32019c1311d52269c019811e817b000452140b381a23b0c5d740a7814e1cf204bc3b10239022604b896c801b003405e40458b8a183c645800d150e087c5cf400d811206440bb8a7c801303dc065830d1a1a02cc0068009008902f653c821f150d02de0b4889502ca2062059c48111e502264a3818d128101be00081250246016c249401f891e007a030c06100de01ce0008121011100be08b802e80c3000408b807302ea072c092811b0b8a04ac030849d000a05ba04cc001022e05d409285c5012b04ac24e812880e70834037c11b0285012608b85c4805f1bac04a80b2804f0254284401d81da22041a6811702320074076814301b6178422b80730132009c1b2802f11723b540a3815b016e06dc23b89fa805f03241dc80f7091e265c0b8854d017205540f58521059a0572013c001020a2c5458d810308ee2b4c45c8997005d007608b87a5013204640008047024a00740ad80330bd223040a380bd022e056c02b85e101b6061c0b38a12803b012408b87a5013204640828027016e01bc00e800113e6115438789f70472286a024c11700920004090896e809300041b4804912c904de50181a113b1009e08281e31182052c0a38d41004e086a081c47702ad03b608b87a481c7006c23380f715b6032e055819b006e10142b1855f0dca1302060c7a50236104204cc001149d024e22b86ea80df00044fa405f95be160c095405186d21d8c1b34019831200040778174800b00642528001024a016c2518123012600ac00a800500a2017c068806f0f4a046c0e381c1083a04e474a81030abe0dd4786406f894a0004092805b024600ac0cf808480bf000400c84a5024a016c64f8c6f0195006600c85c502f6017603784008033042c000801911da2b2a00cc0990032039c076810b0002014428f84dd00be157c060800d0806032c068805d024d032e0858e3103d90306085851f01da051204cc0ed0216026428e851f0262011424f40998cbe042c028805d0cbe039c0768047006600540ef80988033039c076810b00a2056406080150196006432f813101332b2c09b401980a203b406580c10132039c00a81590216000400c80e315c204fc09bc5c50255038e0c285088033014406580c102b2042c000811b039a100407180190b8a04ac56584dd0ca5038e2e2804704de0974085812b159604dc1c383dd0285032e000811504f62b8402c40c1800200341b8409981da0564073810b00a2005409a8acb01321714000816102550266000811504f626dc570817a80a7070429184d5026a2dcc07180c080a3) (q (ReplayFast.packedGroup 5 0x38fc2fa83c9000603541568b910949000e1d88c0503e6143c0b1803f071a391436386cb0d221a0c0f28039027601b400187a480e301cc01f8077006e01c445c40778762016c42e407380ea05f446040558c1e03bc04f8055090e01cc0714075871a025a039c8c500da1e92004c1db01860022014c089005101c60888028807f00fc0144001800206a2037c00103e9019e00080cc80cb03ac01440638002028a030c0010331013e027802880bf0404014405d80020ba202dcdb300510166702802880ab24b401440538002374a028c0011b9d0136000848a809730c4014404986da00a2023cd73005100f600080868073044c014403781b200a2019c0a1005100c600080ce805b000415e402b805203dc45c80f90115002600480ee805300043ba400980020054233800501ee066c56d8d4501fe020400440278986002a011ca270359000e0018062803f0464708401d8002023200cc3c701e9004e00080bb014e1db2008cb5b05a603242f081211555002e05b8a10801304640224007806e0422000c09b005a00243d28e7102420044000812f06ce00aa000c0070016000409280f3148a0f146f7858301d100460168001000e04940798a450016049c090801d001200a400c833b1ce2065c3888c01032a02cc1e281331bde15fc2c1831306d2392a005c001000e04940798a451465001e0908009000e0f141b38010800f007c009801901e6291407385a3022a001c090800900520004011836706d2002c2ef805915c22f72011c01900020cec0328010803f004c00c81150052000422d845308b20294065819d00463cca009c0070242002401385f50c9219143ea8051065e0046004812f0179001e00c802d02420074004802900020cec7388197180206541e282cd0026077c0038123004e06d42fa86450faa0cac1b483430626319404e4007805a002400c8001067639c40ca81df032e0f1403c8115015a0044085845b08ae014c236849b000e360402c858918ae2572008c019005a39c40048197078a02b408a8001067606540ef82cd00f200440188453093a360401e8059042208c2008c019005a39c40048197078a02b408a80f300020cec0ca81df059a0484014819d0c8a0cac1b4800b0bbe00e44aa801108b2007a008c02d1ce200240cb83c5015a0042016c17d00310076014801900020cec07c814701ca053c2ef801c8053000406f80190012011c01980ef009200a419d80f703ae02e409a802c808f00040234049817e0062023c8ed033500a60768018804f000409280190b92050200cc5c5003200a404d810b002a009c004817b00de134c2e08aca805300a4013c05d0032) (ReplayFast.packedGroup 4 0x15c3f288a706a60e6c1b586c70d22012400688b88003000400187a5003a1f92001c0010fca07c402083531e6e2fdc46086cb0d921a0c346800300da01a444980091c7e00fc43280370071000e1a98bf70d8e2d443628b4b1e6e23040ed81f1082a046400488b90a5a2f2c55888451102000c449806b01aa008a001c043082a046431084e1197e014427340018006078c000800f000a0054077800e800b03bc23380f7122a0014009809f008a106c56d8055118a23d40038046802703dc0338c95027a047a007c00f03c600c409088b9006626b2007c00f0762016c45c400f8bbe078c0098031043626a2000c00303c6003c01e803101ee119c02580610002013400d860f18aa0fec2268c4f0bea3ccc0168bd7009e0194317802880973b8401ec03d015622e40198ed5135100f636985df01ee047c485844901dd003e01e80f7001e078c0f8812109a205f408785eb118200bc00085dd02ce23a40378a10807b22e40198ed51b4d000e0f8800d007a000c007839f0f4a01645ad816b0242057c0be88c110ba21e40b3804b14221a640cb8323063e23ea02cc0590d1e05ac5a5817d1182012c4324003801a000a01ec00d007a000e00188a6807b003c3d2806d007a01c62e28173128d00f6007803c8007000c03a88c0800701cc0838071048a))) (q (ReplayFast.packedGroup 3 0xc0008d591cae035c0ee8009033e0e741ab80f1058e1a4c1178019094e064c6c640018002205a004c0030242067c004815b004a000a004c003004a002400588c100060d5c0cf8e2d0e3e395c013400b82aa067c001839d1c1600247168c01001a06ec069800a801b00240cf805d00060e747058e2d18020004003805f030e177c4cd892b034e26ea004c00900da001c2e2817313250026003819f001216640bf4009800e002401d817e8013067c754801e800f000440b8003077a395c06b818f033e04840af800509b602a407b808f0022014c010831f172e04840c7820d0bbe20ac03189bc800b0604001c001102e) (q (ReplayFast.packedGroup 2 0x1e92002c02f0007001c002800d0232000c00483bd0016003c085815f19de1932003c0030012035c00380950006002472b800b033e001400681191eba003c0968cef02bd003e0a480028013000c090800f0012001c01a400f800a002c0cf819702320036036800700e1002e00580030012052c00888808017) (ReplayFast.packedGroup 0 0xc00b8001000a2e7401540038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21245 : (runProg 6 (evenMask 217) (s21245,get4 s21245 0) p21245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h84 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4657 u42 42) u56 56) u106 106) u120 120)
  have u81 := (R (R (R (R Z4658 u42 42) u56 56) u106 106) u120 120)
  have u33 := (R (R (R (R Z4659 u42 42) u56 56) u106 106) u120 120)
  have u97 := (R (R (R (R Z4660 u42 42) u56 56) u106 106) u120 120)
  have u20 := (R (R (R (R (R Z5399 u42 42) u56 56) u84 84) u106 106) u120 120)
  have good : Claims4 f s21245 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5259,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,(R (R Z7294 u16 16) u80 80),Z883,Z883⟩,(R (R Z1760 u97 97) u106 106),(R u113 Z2939 113)⟩,⟨⟨Z189,(R (R (R (R Z5634 u42 42) u56 56) u106 106) u120 120),Z189,Z189⟩,⟨Z1147,(R (R Z7459 u16 16) u80 80),Z1147,Z1147⟩,Z1956,Z3393⟩,⟨⟨(R u103 Z346 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1357,Z7620,Z1357,Z1357⟩,Z2277,Z3763⟩,⟨⟨Z547,(R Z6848 u104 104),Z547,Z547⟩,(R u93 Z1493 93),(R u113 Z2551 113),(R (R Z4933 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5427 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z7402 u16 16) u80 80),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z1819,(R u127 Z3044 127)⟩,⟨⟨Z262,(R (R Z5721 u56 56) u120 120),Z262,Z262⟩,⟨Z1193,(R (R Z7481 u16 16) u80 80),Z1193,Z1193⟩,(R (R (R u103 Z2025 103) u104 104) u111 111),Z3488⟩,⟨⟨(R Z402 u104 104),Z6694,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1401,(R Z7722 u64 64),Z1401,Z1401⟩,(R u109 Z2326 109),Z3873⟩,⟨⟨Z567,(R (R Z6935 u16 16) u80 80),Z567,Z567⟩,(R u93 Z1529 93),(R u49 Z2591 49),(R (R Z5022 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5474 u42 42) u106 106),Z88,Z88⟩,⟨Z1042,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1042,Z1042⟩,Z1835,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z290,(R (R (R (R Z5839 u42 42) u56 56) u106 106) u120 120),Z290,Z290⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z7503 u24 24),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,(R (R Z2133 u97 97) u106 106),Z3596⟩,⟨⟨Z476,(R (R Z6784 u16 16) u80 80),Z476,Z476⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z7842 u64 64),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,Z2435,(R (R Z4764 u56 56) u120 120)⟩,⟨⟨Z600,(R (R Z7069 u16 16) u80 80),Z600,Z600⟩,(R u93 Z1590 93),(R (R Z2677 u84 84) u120 120),(R (R Z5098 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5555 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,(R (R Z7438 u16 16) u80 80),Z1131,Z1131⟩,(R Z1867 u104 104),Z3321⟩,⟨⟨(R Z325 u39 39),(R (R Z6234 u16 16) u80 80),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1337,Z7533,Z1337,Z1337⟩,(R Z2236 u111 111),Z3644⟩,⟨⟨(R Z511 u106 106),Z6815,(R Z511 u106 106),(R Z511 u106 106)⟩,(R (R Z1461 u84 84) u124 124),(R u113 Z2507 113),(R (R Z4852 u42 42) u106 106)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z7195 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1645,(R (R Z2786 u120 120) u126 126),(R (R Z5158 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5270 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,(R (R Z7300 u16 16) u80 80),Z927,Z927⟩,Z1765,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R Z193 u84 84),(R (R Z5668 u56 56) u120 120),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1170 u24 24),(R (R (R Z7463 u16 16) u80 80) u104 104),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1970,Z3422⟩,⟨⟨Z357,Z6386,Z357,Z357⟩,⟨Z1383,(R (R Z7660 u24 24) u104 104),Z1383,Z1383⟩,(R (R Z2292 u106 106) u124 124),Z3816⟩,⟨⟨Z554,(R Z6856 u104 104),Z554,Z554⟩,(R u29 Z1501 29),(R u113 Z2555 113),(R (R Z4972 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5437,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z991 20),(R (R Z7406 u16 16) u80 80),(R u20 Z991 20),(R u20 Z991 20)⟩,Z1823,(R u60 Z3060 60)⟩,⟨⟨Z270,(R (R Z5739 u56 56) u120 120),Z270,Z270⟩,⟨Z1198,(R (R Z7486 u16 16) u80 80),Z1198,Z1198⟩,Z2041,Z3506⟩,⟨⟨Z406,Z6725,Z406,Z406⟩,⟨Z1407,(R Z7741 u104 104),Z1407,Z1407⟩,(R u62 (R u45 Z2332 45) 62),Z3877⟩,⟨⟨Z574,(R (R Z6941 u16 16) u80 80),Z574,Z574⟩,(R Z1552 u126 126),(R u113 Z2605 113),(R (R Z5047 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5499 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1846,(R u127 Z3246 127)⟩,⟨⟨Z294,Z5978,Z294,Z294⟩,⟨(R u93 Z1286 93),(R Z7509 u24 24),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2197,Z3616⟩,⟨⟨(R Z485 u42 42),(R (R Z6788 u16 16) u80 80),(R Z485 u42 42),(R Z485 u42 42)⟩,(R u20 Z1427 20),(R (R Z2459 u16 16) u64 64),Z4802⟩,⟨⟨Z607,(R (R Z7080 u16 16) u80 80),Z607,Z607⟩,(R u127 (R u93 Z1594 93) 127),(R u49 Z2682 49),(R (R Z5111 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5594 u56 56) u120 120),Z141,Z141⟩,⟨Z1135,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1135,Z1135⟩,(R u109 Z1905 109),Z3331⟩,⟨⟨Z331,(R (R Z6294 u16 16) u80 80),Z331,Z331⟩,⟨Z1344,(R Z7551 u64 64),Z1344,Z1344⟩,(R Z2241 u111 111),Z3675⟩,⟨⟨Z522,(R Z6823 u24 24),Z522,Z522⟩,(R (R Z1465 u84 84) u124 124),(R u113 Z2515 113),Z4862⟩,⟨⟨(R Z718 u80 80),(R (R Z7200 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1656 u80 80),(R (R (R Z2812 u39 39) u56 56) u63 63),Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5280,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,(R Z1789 u33 33),(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u65 Z226 65),(R (R Z5676 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1178,(R (R Z7469 u16 16) u80 80),Z1178,Z1178⟩,(R Z1974 u104 104),Z3452⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z6510,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1389,(R (R Z7677 u24 24) u64 64),Z1389,Z1389⟩,(R u45 Z2298 45),Z3823⟩,⟨⟨Z558,Z6871,Z558,Z558⟩,(R u29 Z1505 29),Z2574,(R (R Z4984 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5449,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z998 20),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u20 Z998 20),(R u20 Z998 20)⟩,Z1827,(R u60 Z3067 60)⟩,⟨⟨Z281,(R (R (R (R Z5770 u42 42) u56 56) u106 106) u120 120),Z281,Z281⟩,⟨Z1230,Z7490,Z1230,Z1230⟩,(R Z2052 u39 39),Z3531⟩,⟨⟨(R u65 Z441 65),(R Z6756 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,(R Z7770 u104 104),Z1411,Z1411⟩,(R u62 (R u45 Z2339 45) 62),Z4737⟩,⟨⟨Z581,Z6949,Z581,Z581⟩,(R u29 Z1556 29),(R u113 Z2615 113),(R (R Z5066 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5528 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1105,(R (R (R Z7430 u16 16) u24 24) u80 80),Z1105,Z1105⟩,Z1853,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z298,Z6018,Z298,Z298⟩,⟨(R Z1304 u81 81),Z7516,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2212,Z3620⟩,⟨⟨Z496,(R Z6794 u24 24),Z496,Z496⟩,(R u60 (R u20 Z1431 20) 60),(R (R Z2482 u104 104) u111 111),(R (R Z4819 u42 42) u106 106)⟩,⟨⟨(R Z614 u80 80),(R Z7115 u24 24),(R Z614 u80 80),(R Z614 u80 80)⟩,(R (R Z1628 u24 24) u64 64),Z2734,Z5129⟩⟩,⟨⟨⟨Z172,Z5603,Z172,Z172⟩,⟨Z1139,(R (R Z7447 u16 16) u80 80),Z1139,Z1139⟩,Z1924,Z3351⟩,⟨⟨(R u103 Z335 103),(R (R Z6310 u16 16) u80 80),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1348,(R Z7571 u24 24),Z1348,Z1348⟩,Z2249,Z3696⟩,⟨⟨Z538,(R Z6831 u104 104),Z538,Z538⟩,(R (R u29 Z1483 29) u61 61),(R u49 Z2525 49),(R (R Z4883 u42 42) u106 106)⟩,⟨⟨Z724,Z7209,Z724,Z724⟩,(R (R Z1733 u33 33) u42 42),(R u127 Z2831 127),Z5226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5299 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z953,(R (R Z7398 u16 16) u80 80),Z953,Z953⟩,(R u103 Z1798 103),(R u127 Z3037 127)⟩,⟨⟨Z244,Z5708,Z244,Z244⟩,⟨Z1182,(R (R Z7476 u16 16) u80 80),Z1182,Z1182⟩,(R u103 Z2016 103),Z3462⟩,⟨⟨Z385,Z6630,Z385,Z385⟩,⟨Z1393,(R Z7706 u104 104),Z1393,Z1393⟩,(R u109 Z2315 109),Z3861⟩,⟨⟨Z562,Z6918,Z562,Z562⟩,(R u62 (R u29 Z1509 29) 62),(R u49 Z2579 49),(R (R Z5005 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5458,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1005 20),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1831,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z286,(R (R (R (R Z5798 u42 42) u56 56) u106 106) u120 120),Z286,Z286⟩,⟨(R (R Z1249 u84 84) u120 120),Z7495,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,(R Z2056 u56 56),Z3572⟩,⟨⟨Z455,(R (R Z6780 u16 16) u80 80),Z455,Z455⟩,⟨(R u60 Z1417 60),(R Z7822 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R (R Z2381 u106 106) u126 126),Z4751⟩,⟨⟨Z593,Z6986,Z593,Z593⟩,(R u93 Z1580 93),(R u60 (R u20 Z2637 20) 60),Z5090⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5544 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1124,(R (R Z7434 u16 16) u80 80),Z1124,Z1124⟩,Z1860,Z3317⟩,⟨⟨Z308,(R (R Z6110 u16 16) u80 80),Z308,Z308⟩,⟨Z1327,Z7522,Z1327,Z1327⟩,Z2224,Z3637⟩,⟨⟨(R Z507 u106 106),(R Z6805 u64 64),(R Z507 u106 106),(R Z507 u106 106)⟩,Z1442,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2779,(R (R Z5141 u42 42) u106 106)⟩⟩,⟨⟨⟨Z180,(R (R Z5618 u42 42) u106 106),Z180,Z180⟩,⟨Z1143,(R (R (R Z7453 u16 16) u80 80) u104 104),Z1143,Z1143⟩,Z1937,Z3378⟩,⟨⟨(R u103 Z342 103),(R (R Z6326 u16 16) u80 80),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1353,(R (R Z7577 u24 24) u64 64),Z1353,Z1353⟩,(R u60 Z2261 60),Z3758⟩,⟨⟨Z543,Z6839,Z543,Z543⟩,(R u93 Z1487 93),(R u49 Z2531 49),(R (R Z4914 u42 42) u106 106)⟩,⟨⟨(R Z771 u80 80),(R Z7240 u104 104),(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1737 u33 33) u42 42),(R u113 Z2927 113),(R (R Z5240 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5261 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z894 20),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u20 Z894 20),(R u20 Z894 20)⟩,(R Z1761 u97 97),(R Z2942 u125 125)⟩,⟨⟨(R Z190 u84 84),Z5654,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1148,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1148,Z1148⟩,Z1960,Z3395⟩,⟨⟨Z347,Z6350,Z347,Z347⟩,⟨Z1358,(R Z7622 u64 64),Z1358,Z1358⟩,Z2286,Z3764⟩,⟨⟨Z548,Z6849,Z548,Z548⟩,(R u93 Z1494 93),(R u113 Z2552 113),Z4952⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5432,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,Z1820,(R Z3049 u124 124)⟩,⟨⟨Z263,(R (R Z5732 u42 42) u106 106),Z263,Z263⟩,⟨Z1195,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1195,Z1195⟩,(R (R (R u103 Z2027 103) u104 104) u111 111),Z3489⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z6716 u16 16) u80 80),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1402,(R Z7731 u64 64),Z1402,Z1402⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3874⟩,⟨⟨Z568,(R (R Z6936 u16 16) u80 80),Z568,Z568⟩,(R u93 Z1531 93),(R u113 Z2602 113),(R (R Z5025 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5488 u42 42) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1836,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z291,(R (R (R (R Z5843 u42 42) u56 56) u106 106) u120 120),Z291,Z291⟩,⟨Z1254,(R Z7505 u24 24),Z1254,Z1254⟩,Z2189,Z3613⟩,⟨⟨Z480,(R (R (R Z6785 u16 16) u80 80) u104 104),Z480,Z480⟩,⟨(R u60 Z1423 60),(R Z7852 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2446,(R (R Z4777 u42 42) u106 106)⟩,⟨⟨Z601,(R (R (R Z7070 u16 16) u24 24) u80 80),Z601,Z601⟩,(R u93 Z1591 93),(R (R Z2678 u84 84) u124 124),Z5102⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5567 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1132,(R (R Z7439 u16 16) u80 80),Z1132,Z1132⟩,(R Z1869 u104 104),Z3323⟩,⟨⟨Z328,Z6237,Z328,Z328⟩,⟨Z1341,Z7537,Z1341,Z1341⟩,(R Z2237 u111 111),Z3645⟩,⟨⟨Z512,(R Z6817 u64 64),Z512,Z512⟩,(R Z1462 u124 124),(R u113 Z2508 113),Z4853⟩,⟨⟨Z671,(R (R Z7196 u16 16) u80 80),Z671,Z671⟩,Z1650,Z2787,(R (R Z5161 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5273 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z928,(R (R Z7301 u16 16) u80 80),Z928,Z928⟩,(R (R Z1786 u33 33) u39 39),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z194,(R (R Z5673 u42 42) u106 106),Z194,Z194⟩,⟨(R Z1172 u24 24),(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1971 u104 104),Z3427⟩,⟨⟨Z360,Z6406,Z360,Z360⟩,⟨Z1384,(R (R Z7661 u24 24) u104 104),Z1384,Z1384⟩,(R Z2293 u124 124),Z3818⟩,⟨⟨Z555,(R Z6857 u104 104),Z555,Z555⟩,(R u29 Z1502 29),(R u113 Z2556 113),(R (R Z4975 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5439 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z992 20),(R (R Z7407 u16 16) u80 80),(R u20 Z992 20),(R u20 Z992 20)⟩,Z1824,(R u60 Z3061 60)⟩,⟨⟨Z275,(R (R Z5754 u42 42) u106 106),Z275,Z275⟩,⟨Z1199,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1199,Z1199⟩,Z2043,Z3508⟩,⟨⟨(R u1 Z408 1),Z6726,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,(R Z7742 u104 104),Z1408,Z1408⟩,(R u45 Z2333 45),Z3878⟩,⟨⟨Z575,(R (R Z6944 u16 16) u80 80),Z575,Z575⟩,Z1553,(R u113 Z2612 113),Z5058⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5510,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1847,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z295,Z5986,Z295,Z295⟩,⟨(R u93 Z1287 93),(R Z7510 u24 24),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2198,Z3617⟩,⟨⟨Z486,(R (R Z6791 u16 16) u80 80),Z486,Z486⟩,(R u60 (R u20 Z1428 20) 60),(R (R Z2460 u16 16) u64 64),(R (R Z4806 u42 42) u106 106)⟩,⟨⟨Z611,(R (R (R Z7081 u16 16) u64 64) u80 80),Z611,Z611⟩,(R u127 (R u93 Z1595 93) 127),(R u113 Z2708 113),Z5118⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5599,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1136,(R (R Z7444 u16 16) u80 80),Z1136,Z1136⟩,(R u109 Z1906 109),Z3333⟩,⟨⟨Z332,(R (R Z6298 u16 16) u80 80),Z332,Z332⟩,⟨Z1345,Z7554,Z1345,Z1345⟩,Z2242,Z3689⟩,⟨⟨Z531,(R Z6824 u24 24),Z531,Z531⟩,(R u29 Z1468 29),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4864 u56 56) u120 120)⟩,⟨⟨(R Z719 u80 80),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1657 u80 80),(R u127 (R u103 Z2827 103) 127),Z5213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5281 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R Z7340 u24 24),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R (R Z1791 u33 33) u39 39),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5689 u42 42) u56 56) u106 106) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1179,(R (R Z7471 u16 16) u80 80),Z1179,Z1179⟩,Z1975,Z3456⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6518,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1390,(R (R Z7686 u24 24) u64 64),Z1390,Z1390⟩,(R u45 Z2303 45),Z3830⟩,⟨⟨Z559,(R Z6873 u64 64),Z559,Z559⟩,(R u29 Z1506 29),(R u49 Z2576 49),(R (R Z4987 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5450 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z999 20),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u20 Z999 20),(R u20 Z999 20)⟩,Z1828,(R u60 Z3068 60)⟩,⟨⟨Z283,(R (R Z5775 u56 56) u120 120),Z283,Z283⟩,⟨Z1235,Z7491,Z1235,Z1235⟩,(R (R Z2053 u39 39) u56 56),Z3536⟩,⟨⟨(R u65 Z446 65),(R (R Z6764 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z7776,Z1412,Z1412⟩,(R u109 Z2357 109),(R (R Z4744 u42 42) u106 106)⟩,⟨⟨Z585,Z6950,Z585,Z585⟩,(R u29 Z1564 29),(R u113 Z2616 113),Z5067⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5533,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,(R (R (R Z7431 u16 16) u24 24) u80 80),Z1114,Z1114⟩,Z1854,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z299,Z6022,Z299,Z299⟩,⟨Z1307,Z7519,Z1307,Z1307⟩,Z2217,Z3632⟩,⟨⟨Z497,Z6795,Z497,Z497⟩,(R u60 Z1432 60),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R Z616 u80 80),(R (R Z7173 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R Z1629 u16 16) u64 64),(R u62 Z2754 62),(R (R Z5131 u42 42) u106 106)⟩⟩,⟨⟨⟨Z174,(R (R Z5604 u56 56) u120 120),Z174,Z174⟩,⟨Z1140,(R (R Z7448 u16 16) u80 80),Z1140,Z1140⟩,Z1925,Z3352⟩,⟨⟨(R u103 Z336 103),(R (R Z6314 u16 16) u80 80),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1349,(R Z7572 u24 24),Z1349,Z1349⟩,(R u60 Z2250 60),Z3719⟩,⟨⟨Z539,Z6833,Z539,Z539⟩,(R u93 Z1484 93),(R u49 Z2526 49),(R (R Z4884 u42 42) u106 106)⟩,⟨⟨(R Z745 u16 16),(R Z7228 u24 24),(R Z745 u16 16),(R Z745 u16 16)⟩,(R (R Z1734 u33 33) u42 42),(R u103 Z2832 103),(R (R Z5228 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5303 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z962 u17 17),(R (R (R Z7399 u16 16) u24 24) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,(R u103 Z1809 103),(R u127 Z3038 127)⟩,⟨⟨Z247,(R (R Z5710 u42 42) u106 106),Z247,Z247⟩,⟨Z1184,(R (R Z7477 u16 16) u80 80),Z1184,Z1184⟩,(R u103 Z2019 103),Z3463⟩,⟨⟨Z391,Z6638,Z391,Z391⟩,⟨Z1394,(R Z7709 u104 104),Z1394,Z1394⟩,(R u109 Z2317 109),Z3864⟩,⟨⟨Z563,Z6927,Z563,Z563⟩,(R u62 (R u29 Z1510 29) 62),(R u49 Z2587 49),(R (R Z5014 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5460 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1009 20),(R (R Z7416 u16 16) u80 80),(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1832,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z287,Z5802,Z287,Z287⟩,⟨(R (R Z1250 u84 84) u120 120),Z7498,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,(R u109 Z2121 109),Z3575⟩,⟨⟨Z459,(R (R (R Z6781 u16 16) u24 24) u80 80),Z459,Z459⟩,⟨Z1419,(R Z7831 u64 64),Z1419,Z1419⟩,(R u45 Z2383 45),Z4755⟩,⟨⟨Z594,Z6987,Z594,Z594⟩,(R u93 Z1581 93),(R u60 (R u20 Z2648 20) 60),Z5091⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5547 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1125,(R (R Z7435 u16 16) u80 80),Z1125,Z1125⟩,Z1864,Z3318⟩,⟨⟨Z314,Z6114,Z314,Z314⟩,⟨Z1329,Z7524,Z1329,Z1329⟩,Z2225,Z3639⟩,⟨⟨(R Z508 u106 106),(R Z6806 u24 24),(R Z508 u106 106),(R Z508 u106 106)⟩,Z1445,(R u49 Z2490 49),(R (R Z4842 u42 42) u106 106)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z7191 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1637,(R (R Z2781 u120 120) u126 126),(R (R Z5144 u56 56) u120 120)⟩⟩,⟨⟨⟨Z182,(R (R Z5621 u56 56) u120 120),Z182,Z182⟩,⟨Z1144,(R (R Z7454 u16 16) u80 80),Z1144,Z1144⟩,Z1940,Z3382⟩,⟨⟨Z343,(R (R Z6330 u16 16) u80 80),Z343,Z343⟩,⟨Z1354,Z7582,Z1354,Z1354⟩,(R u60 Z2262 60),Z3759⟩,⟨⟨Z544,(R Z6840 u104 104),Z544,Z544⟩,(R u93 Z1489 93),(R u49 Z2532 49),(R (R Z4917 u56 56) u120 120)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7254,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1750,(R u113 Z2928 113),(R (R Z5243 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5262,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z908 u17 17),(R (R Z7296 u16 16) u80 80),(R Z908 u17 17),(R Z908 u17 17)⟩,(R (R Z1762 u97 97) u106 106),Z2946⟩,⟨⟨(R Z191 u84 84),(R (R Z5656 u42 42) u106 106),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1167,(R (R (R Z7461 u16 16) u80 80) u104 104),Z1167,Z1167⟩,Z1967,Z3413⟩,⟨⟨Z353,Z6358,Z353,Z353⟩,⟨Z1359,(R Z7637 u24 24),Z1359,Z1359⟩,(R (R Z2289 u106 106) u124 124),Z3773⟩,⟨⟨Z550,Z6850,Z550,Z550⟩,(R u93 Z1496 93),(R u113 Z2553 113),(R (R Z4959 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5434,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z7404 u16 16) u80 80),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1821,(R u60 Z3054 60)⟩,⟨⟨Z264,(R (R Z5733 u42 42) u106 106),Z264,Z264⟩,⟨Z1196,(R (R Z7484 u16 16) u80 80),Z1196,Z1196⟩,(R (R (R u103 Z2028 103) u104 104) u111 111),Z3495⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z6720,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1404,(R Z7733 u104 104),Z1404,Z1404⟩,Z2329,Z3875⟩,⟨⟨Z569,(R (R (R Z6938 u16 16) u80 80) u104 104),Z569,Z569⟩,(R u93 Z1532 93),(R u113 Z2603 113),(R (R (R (R Z5038 u42 42) u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z5490 u42 42) u56 56) u106 106) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1837,(R u127 Z3242 127)⟩,⟨⟨Z292,(R (R Z5970 u16 16) u80 80),Z292,Z292⟩,⟨(R u29 Z1255 29),(R Z7506 u24 24),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2191,Z3614⟩,⟨⟨(R Z482 u42 42),(R (R Z6786 u16 16) u80 80),(R Z482 u42 42),(R Z482 u42 42)⟩,Z1425,(R Z2456 u64 64),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨Z605,(R (R (R Z7074 u16 16) u80 80) u104 104),Z605,Z605⟩,(R u127 (R u93 Z1592 93) 127),(R (R (R Z2679 u84 84) u120 120) u124 124),Z5106⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5568 u42 42) u56 56) u106 106) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1133,(R (R Z7441 u16 16) u80 80),Z1133,Z1133⟩,(R Z1870 u104 104),Z3327⟩,⟨⟨Z329,Z6238,Z329,Z329⟩,⟨Z1342,(R Z7538 u64 64),Z1342,Z1342⟩,(R Z2238 u111 111),Z3647⟩,⟨⟨Z518,(R Z6818 u24 24),Z518,Z518⟩,(R (R Z1463 u84 84) u124 124),(R u113 Z2511 113),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨(R Z694 u16 16),(R (R Z7197 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1653 u80 80),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R (R Z5174 u42 42) u56 56) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5278 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z7302 u16 16) u80 80),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,(R (R Z1787 u33 33) u39 39),(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u1 Z195 1),Z5674,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1175,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z1175,Z1175⟩,(R Z1972 u104 104),Z3434⟩,⟨⟨Z366,Z6426,Z366,Z366⟩,⟨Z1385,(R (R Z7664 u24 24) u104 104),Z1385,Z1385⟩,(R (R Z2294 u106 106) u124 124),Z3820⟩,⟨⟨Z556,Z6863,Z556,Z556⟩,(R u29 Z1503 29),(R u113 Z2557 113),Z4979⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5443,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z993 20),(R (R Z7408 u16 16) u80 80),(R u20 Z993 20),(R u20 Z993 20)⟩,Z1825,(R u60 Z3062 60)⟩,⟨⟨Z276,(R (R Z5757 u56 56) u120 120),Z276,Z276⟩,⟨Z1200,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1200,Z1200⟩,Z2045,Z3510⟩,⟨⟨(R u65 Z434 65),(R (R Z6733 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z7748,Z1409,Z1409⟩,(R u62 (R u45 Z2337 45) 62),Z3879⟩,⟨⟨Z579,(R (R (R Z6945 u16 16) u64 64) u80 80),Z579,Z579⟩,(R u29 Z1554 29),(R u113 Z2613 113),Z5060⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5514 u42 42) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1091 u81 81),(R (R (R Z7428 u16 16) u24 24) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1848,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z296,Z6002,Z296,Z296⟩,⟨(R u93 Z1292 93),(R (R Z7511 u24 24) u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2199,Z3618⟩,⟨⟨Z488,(R (R (R Z6792 u16 16) u64 64) u80 80),Z488,Z488⟩,(R u60 Z1429 60),(R (R Z2461 u16 16) u64 64),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨(R Z612 u80 80),(R Z7111 u24 24),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1606,(R u113 Z2720 113),(R (R Z5120 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5601 u42 42) u106 106),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1137,(R (R (R Z7445 u16 16) u80 80) u104 104),Z1137,Z1137⟩,(R u109 (R u103 Z1911 103) 109),Z3337⟩,⟨⟨(R u103 Z333 103),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1346,(R Z7556 u64 64),Z1346,Z1346⟩,Z2247,Z3690⟩,⟨⟨Z534,(R Z6826 u24 24),Z534,Z534⟩,(R u29 Z1473 29),Z2522,(R (R Z4869 u42 42) u106 106)⟩,⟨⟨(R Z720 u80 80),Z7205,(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1658 u80 80),(R u103 Z2829 103),(R (R Z5215 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5292 u42 42) u106 106),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z936,(R Z7345 u104 104),Z936,Z936⟩,(R u103 Z1796 103),Z2999⟩,⟨⟨(R u65 Z232 65),(R (R Z5694 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1180,(R (R Z7472 u16 16) u80 80),Z1180,Z1180⟩,(R Z1976 u104 104),Z3458⟩,⟨⟨Z380,Z6578,Z380,Z380⟩,⟨Z1391,Z7694,Z1391,Z1391⟩,(R (R u45 Z2312 45) u61 61),Z3854⟩,⟨⟨Z560,(R (R Z6886 u16 16) u80 80),Z560,Z560⟩,(R u62 (R u29 Z1507 29) 62),(R u49 Z2577 49),Z4991⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5455,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1003 20),(R (R Z7412 u16 16) u80 80),(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1829,(R u60 Z3072 60)⟩,⟨⟨Z284,(R (R Z5779 u56 56) u120 120),Z284,Z284⟩,⟨Z1241,Z7492,Z1241,Z1241⟩,(R (R Z2054 u39 39) u56 56),Z3540⟩,⟨⟨(R u65 Z447 65),(R Z6771 u104 104),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z7779,Z1413,Z1413⟩,(R u109 Z2359 109),Z4745⟩,⟨⟨(R Z588 u16 16),Z6952,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u29 Z1565 29),(R u113 Z2617 113),(R (R Z5069 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5535 u42 42) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z7432 u16 16) u24 24) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1858,(R u127 Z3300 127)⟩,⟨⟨Z300,(R (R Z6042 u16 16) u80 80),Z300,Z300⟩,⟨Z1317,Z7520,Z1317,Z1317⟩,Z2219,Z3633⟩,⟨⟨Z499,Z6800,Z499,Z499⟩,(R u60 (R u20 Z1433 20) 60),(R (R Z2484 u80 80) u111 111),Z4829⟩,⟨⟨(R Z617 u80 80),(R Z7180 u104 104),(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z2757 u56 56),(R (R Z5134 u56 56) u120 120)⟩⟩,⟨⟨⟨Z176,(R (R Z5610 u42 42) u106 106),Z176,Z176⟩,⟨Z1141,(R (R Z7451 u16 16) u80 80),Z1141,Z1141⟩,Z1935,Z3359⟩,⟨⟨Z340,(R (R (R Z6318 u16 16) u80 80) u104 104),Z340,Z340⟩,⟨Z1350,(R Z7573 u24 24),Z1350,Z1350⟩,(R u60 Z2252 60),Z3733⟩,⟨⟨Z541,Z6834,Z541,Z541⟩,(R u93 Z1485 93),(R u49 Z2528 49),(R (R (R (R Z4885 u42 42) u56 56) u106 106) u120 120)⟩,⟨⟨(R Z747 u16 16),(R (R Z7230 u24 24) u104 104),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1735 u33 33),(R u127 (R u103 Z2833 103) 127),(R (R Z5231 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5419,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R (R Z7400 u16 16) u80 80),Z979,Z979⟩,(R Z1815 u97 97),(R u127 Z3042 127)⟩,⟨⟨Z255,(R (R Z5713 u56 56) u120 120),Z255,Z255⟩,⟨Z1186,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1186,Z1186⟩,(R u103 Z2022 103),Z3464⟩,⟨⟨(R Z400 u80 80),Z6666,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1395,(R Z7717 u64 64),Z1395,Z1395⟩,(R u109 Z2322 109),Z3866⟩,⟨⟨Z564,(R (R Z6932 u16 16) u80 80),Z564,Z564⟩,(R u93 Z1527 93),(R u49 Z2589 49),Z5015⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5466 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u20 Z1014 20) u24 24),(R (R Z7417 u16 16) u80 80),(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,Z1833,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z288,(R (R Z5807 u56 56) u120 120),Z288,Z288⟩,⟨(R Z1251 u120 120),(R Z7500 u64 64),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u109 Z2122 109),Z3589⟩,⟨⟨Z465,(R (R Z6782 u16 16) u80 80),Z465,Z465⟩,⟨(R u60 Z1420 60),(R Z7832 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2386 45),Z4757⟩,⟨⟨Z595,(R Z7030 u64 64),Z595,Z595⟩,(R u93 Z1582 93),(R (R Z2675 u120 120) u124 124),Z5093⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5552 u42 42) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1127,(R (R (R Z7436 u16 16) u80 80) u104 104),Z1127,Z1127⟩,(R Z1865 u104 104),Z3319⟩,⟨⟨(R Z322 u39 39),Z6146,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1335,Z7525,Z1335,Z1335⟩,Z2229,Z3641⟩,⟨⟨(R Z509 u106 106),Z6807,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1451,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4845 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z7192 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1639,(R (R Z2782 u120 120) u126 126),(R (R Z5150 u42 42) u106 106)⟩⟩,⟨⟨⟨Z185,(R (R Z5632 u42 42) u106 106),Z185,Z185⟩,⟨Z1145,(R (R Z7455 u16 16) u80 80),Z1145,Z1145⟩,Z1943,Z3384⟩,⟨⟨(R u103 Z344 103),(R (R Z6338 u16 16) u80 80),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1355,(R Z7587 u64 64),Z1355,Z1355⟩,Z2273,Z3760⟩,⟨⟨Z545,Z6841,Z545,Z545⟩,(R u93 Z1490 93),(R u113 Z2549 113),Z4923⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z7269 u104 104),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z1751,(R u113 Z2933 113),Z5249⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5264 u56 56) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z926,(R (R Z7298 u16 16) u80 80),Z926,Z926⟩,(R (R Z1763 u97 97) u106 106),(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R Z192 u84 84),(R (R Z5659 u56 56) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1169 u24 24),(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1969,Z3417⟩,⟨⟨Z354,Z6378,Z354,Z354⟩,⟨Z1360,(R (R Z7642 u24 24) u64 64),Z1360,Z1360⟩,(R (R Z2291 u106 106) u124 124),Z3813⟩,⟨⟨Z551,Z6851,Z551,Z551⟩,(R (R u93 Z1499 93) u125 125),(R u113 Z2554 113),(R (R Z4962 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5436 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z988 u81 81),(R (R Z7405 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1822,(R u60 Z3055 60)⟩,⟨⟨Z267,(R (R (R (R Z5734 u42 42) u56 56) u106 106) u120 120),Z267,Z267⟩,⟨Z1197,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1197,Z1197⟩,(R (R u103 Z2029 103) u111 111),Z3496⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z6722,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1406,Z7735,Z1406,Z1406⟩,(R u45 Z2331 45),Z3876⟩,⟨⟨Z573,(R (R Z6940 u16 16) u80 80),Z573,Z573⟩,(R u93 Z1534 93),(R u113 Z2604 113),(R (R Z5043 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5495 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1838,(R u127 Z3244 127)⟩,⟨⟨Z293,Z5974,Z293,Z293⟩,⟨(R u93 Z1281 93),(R Z7507 u24 24),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2194,Z3615⟩,⟨⟨(R Z483 u42 42),(R (R Z6787 u16 16) u80 80),(R Z483 u42 42),(R Z483 u42 42)⟩,(R u60 Z1426 60),(R (R Z2458 u16 16) u64 64),Z4800⟩,⟨⟨Z606,(R (R Z7076 u16 16) u80 80),Z606,Z606⟩,(R u93 Z1593 93),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z5108 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5587,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,(R (R Z7442 u16 16) u80 80),Z1134,Z1134⟩,(R u109 (R u103 Z1899 103) 109),Z3328⟩,⟨⟨(R u103 Z330 103),Z6270,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1343,Z7546,Z1343,Z1343⟩,(R Z2240 u111 111),Z3651⟩,⟨⟨Z519,(R Z6822 u24 24),Z519,Z519⟩,(R (R Z1464 u84 84) u124 124),(R u113 Z2512 113),(R (R Z4861 u42 42) u106 106)⟩,⟨⟨(R Z695 u16 16),(R (R Z7199 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1655 u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z5179 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5279,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z7305 u16 16) u80 80),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,(R (R Z1788 u33 33) u39 39),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨(R u65 Z221 65),Z5675,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1177,(R (R Z7468 u16 16) u80 80),Z1177,Z1177⟩,(R Z1973 u104 104),Z3451⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z6434,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1388,(R (R Z7672 u24 24) u64 64),Z1388,Z1388⟩,(R u45 Z2297 45),Z3821⟩,⟨⟨Z557,Z6869,Z557,Z557⟩,(R u62 (R u29 Z1504 29) 62),(R u113 Z2558 113),Z4980⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5447 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z997 20),(R (R Z7409 u16 16) u80 80),(R u20 Z997 20),(R u20 Z997 20)⟩,Z1826,(R u60 Z3066 60)⟩,⟨⟨Z277,(R (R Z5768 u42 42) u106 106),Z277,Z277⟩,⟨Z1229,(R Z7489 u24 24),Z1229,Z1229⟩,Z2048,Z3512⟩,⟨⟨(R u65 Z440 65),(R (R Z6749 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R Z7769 u104 104),Z1410,Z1410⟩,(R u45 Z2338 45),Z3881⟩,⟨⟨Z580,Z6946,Z580,Z580⟩,(R u29 Z1555 29),(R u113 Z2614 113),Z5064⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5517 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,(R (R (R Z7429 u16 16) u24 24) u80 80),Z1095,Z1095⟩,Z1852,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z297,Z6006,Z297,Z297⟩,⟨(R u93 Z1293 93),Z7515,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2209,Z3619⟩,⟨⟨Z491,Z6793,Z491,Z491⟩,(R u20 Z1430 20),Z2473,Z4814⟩,⟨⟨(R Z613 u80 80),(R Z7112 u24 24),(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R Z1627 u16 16) u24 24),(R Z2731 u125 125),(R (R Z5123 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,Z5602,Z163,Z163⟩,⟨Z1138,(R (R Z7446 u16 16) u80 80),Z1138,Z1138⟩,(R u109 (R u103 Z1912 103) 109),Z3339⟩,⟨⟨Z334,(R (R Z6306 u16 16) u80 80),Z334,Z334⟩,⟨Z1347,(R Z7567 u24 24),Z1347,Z1347⟩,(R u60 Z2248 60),Z3691⟩,⟨⟨Z536,(R (R Z6828 u24 24) u64 64),Z536,Z536⟩,(R u29 Z1474 29),(R u49 Z2523 49),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨(R Z721 u80 80),Z7208,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1712,(R u127 (R u103 Z2830 103) 127),(R (R Z5218 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5294 u42 42) u56 56) u106 106) u120 120),Z35,Z35⟩,⟨(R u20 Z941 20),Z7383,(R u20 Z941 20),(R u20 Z941 20)⟩,(R u103 Z1797 103),(R u60 Z3009 60)⟩,⟨⟨(R u65 Z233 65),(R (R Z5698 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1181,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1181,Z1181⟩,(R u103 Z2015 103),Z3460⟩,⟨⟨Z382,(R Z6606 u104 104),Z382,Z382⟩,⟨Z1392,(R Z7697 u104 104),Z1392,Z1392⟩,(R u109 Z2314 109),Z3860⟩,⟨⟨Z561,Z6903,Z561,Z561⟩,(R u29 Z1508 29),(R u49 Z2578 49),(R (R Z4995 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5457 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1004 20),(R (R Z7413 u16 16) u80 80),(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1830,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z285,(R (R Z5796 u42 42) u106 106),Z285,Z285⟩,⟨(R Z1248 u84 84),Z7494,(R Z1248 u84 84),(R Z1248 u84 84)⟩,(R (R Z2055 u39 39) u56 56),Z3566⟩,⟨⟨(R u65 Z452 65),(R (R Z6779 u16 16) u80 80),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1414,(R Z7797 u104 104),Z1414,Z1414⟩,(R u109 Z2364 109),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨(R Z590 u16 16),Z6953,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u29 Z1567 29),Z2628,Z5089⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5538 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1122,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z1122,Z1122⟩,Z1859,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z302,Z6078,Z302,Z302⟩,⟨Z1323,(R Z7521 u64 64),Z1323,Z1323⟩,Z2223,Z3635⟩,⟨⟨Z502,Z6803,Z502,Z502⟩,Z1440,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R Z4831 u42 42) u106 106)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z7188 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2770,Z5139⟩⟩,⟨⟨⟨Z178,(R (R Z5613 u56 56) u120 120),Z178,Z178⟩,⟨Z1142,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1142,Z1142⟩,Z1936,Z3375⟩,⟨⟨(R u103 Z341 103),(R (R Z6322 u16 16) u80 80),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1351,(R Z7575 u24 24),Z1351,Z1351⟩,(R u60 Z2259 60),Z3756⟩,⟨⟨Z542,(R Z6838 u64 64),Z542,Z542⟩,(R u93 Z1486 93),(R u49 Z2530 49),Z4889⟩,⟨⟨(R Z748 u16 16),(R Z7232 u24 24),(R Z748 u16 16),(R Z748 u16 16)⟩,(R (R Z1736 u33 33) u42 42),(R u113 Z2921 113),Z5236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5424 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z7401 u16 16) u80 80),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1818,(R u127 Z3043 127)⟩,⟨⟨Z261,(R (R Z5718 u42 42) u106 106),Z261,Z261⟩,⟨Z1190,(R (R Z7480 u16 16) u80 80),Z1190,Z1190⟩,(R (R (R u103 Z2024 103) u104 104) u111 111),Z3467⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6690,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1396,Z7718,Z1396,Z1396⟩,(R u109 Z2324 109),Z3868⟩,⟨⟨Z565,(R (R (R Z6934 u16 16) u24 24) u80 80),Z565,Z565⟩,(R u93 Z1528 93),(R u49 Z2590 49),(R (R Z5017 u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,(R (R Z5469 u56 56) u120 120),Z87,Z87⟩,⟨(R (R u20 Z1015 20) u24 24),(R (R Z7421 u16 16) u80 80),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,Z1834,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z289,(R (R Z5838 u42 42) u106 106),Z289,Z289⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z7501 u24 24),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,(R u109 Z2128 109),Z3591⟩,⟨⟨Z471,(R (R Z6783 u16 16) u80 80),Z471,Z471⟩,⟨(R u20 Z1421 20),(R Z7841 u64 64),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u45 Z2395 45),(R (R Z4761 u42 42) u106 106)⟩,⟨⟨Z599,(R (R Z7068 u16 16) u80 80),Z599,Z599⟩,(R u127 (R u93 Z1583 93) 127),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z5095 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5554,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R (R Z7437 u16 16) u80 80),Z1128,Z1128⟩,(R Z1866 u104 104),Z3320⟩,⟨⟨(R Z323 u39 39),(R (R Z6174 u16 16) u80 80),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1336,Z7532,Z1336,Z1336⟩,Z2235,Z3642⟩,⟨⟨(R Z510 u106 106),Z6812,(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1460 u84 84),(R u113 Z2506 113),Z4850⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z7193 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1641,(R (R Z2784 u120 120) u126 126),(R (R Z5153 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5633 u42 42) u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1146,(R (R Z7458 u16 16) u80 80),Z1146,Z1146⟩,Z1948,Z3385⟩,⟨⟨(R u103 Z345 103),(R (R Z6342 u16 16) u80 80),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1356,(R Z7617 u64 64),Z1356,Z1356⟩,Z2275,Z3762⟩,⟨⟨Z546,Z6842,Z546,Z546⟩,(R u93 Z1491 93),(R u113 Z2550 113),(R (R Z4930 u42 42) u106 106)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z7293 u16 16) u80 80),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R (R Z1759 u97 97) u106 106),(R u113 Z2934 113),(R (R Z5254 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21245 ok21245)
