import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s34242 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 9002893895968383074326) (lf 57349)) (node (lf 6509797401) (lf 11678122030) (lf 9003083079038570184784) (lf 6509797401)) (node (lf 4362543153) (lf 7084360466799689891884) (lf 4362543153) (lf 4362543153)) (node (lf 1153045214430691536) (lf 1044926383417786406) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 80396297311661228071944203) (lf 3318163) (lf 1153040262869221412) (lf 80396297311661228071944203)) (node (lf 26941055131685) (lf 6715398552731947221016) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832771269) (lf 138550545711156) (lf 14832771269) (lf 14832771269)) (node (lf 15638249700) (lf 1130522267014070342) (lf 15638249700) (lf 15638249700))) (node (node (lf 14161207443) (lf 819744752580083736) (lf 1071971067906097200) (lf 14161207443)) (node (lf 64324987297813) (lf 7896017197248293535772) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 129752774959212) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706483601589) (lf 1153003977374351372) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782145159) (lf 14228676692) (lf 8560226106682844512324) (lf 118209782145159)) (node (lf 101717107875993) (lf 7822284265248361283614) (lf 101717107875993) (lf 101717107875993)) (node (lf 761883) (lf 1130522263658627092) (lf 761883) (lf 761883)) (node (lf 3227907) (lf 9076870019049658892302) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3506491) (lf 1153040261929697302) (lf 1597575)) (node (lf 10773348923200854310916) (lf 123154966773832) (lf 1153052360986968152) (lf 10773348923200854310916)) (node (lf 1663171) (lf 11543314476) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 114359611818032) (lf 1925283) (lf 1925283))) (node (node (lf 9731940491) (lf 3195245) (lf 8560172046994641551398) (lf 9731940491)) (node (lf 8707709974640019669132) (lf 83570400493592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806791) (lf 954868679756595264) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722712109) (lf 1130531063778312272) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 99516071190675) (lf 85769423708188) (lf 140753326932016) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 10469621788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 972862741059141644) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928259766) (lf 8707836057283482812428) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5972893717) (lf 83572547977240) (lf 1153049061109858372) (lf 5972893717)) (node (lf 2056381) (lf 9298167906335885885470) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 882790749182656534) (lf 1826971) (lf 1826971)) (node (lf 3522827) (lf 7305793440084505690132) (lf 3522827) (lf 3522827)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 891802890870849572) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 6346382606463792283672) (lf 1153056760375722092) (lf 10847144912192639614982)) (node (lf 126458200121538) (lf 100067235512366) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638241445) (lf 1130511270958104632) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789794827) (lf 3187075) (lf 9002983976757023670310) (lf 43432789794827)) (node (lf 855780147877691534) (lf 6346391615862070296604) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206673) (lf 639048) (lf 15101206673) (lf 15101206673)) (node (lf 16040902830) (lf 1108004265991782488) (lf 16040902830) (lf 16040902830))) (node (node (lf 7822122132367603810436) (lf 11275624520) (lf 9002902921859335503928) (lf 7822122132367603810436)) (node (lf 93696104703966975552176150) (lf 92369580523550) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061472918) (lf 747682759824424974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693418338862825528) (lf 7674584203072756809742) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 221195) (lf 810734804009386014) (lf 8707836089169320017990) (lf 221195)) (node (lf 8389140541) (lf 819754099502661684) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 747687708499165220) (lf 15101304989) (lf 15101304989)) (node (lf 3359007) (lf 8781695095570539806740) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 7969885242734605287460) (lf 4765048839)) (node (lf 128105521160357) (lf 7822131139562495524888) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047028805) (lf 100067638165556) (lf 7047028805) (lf 7047028805)) (node (lf 7986798631) (lf 972885282054144068) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206245908614) (lf 94567664214060) (lf 1044942872669356080) (lf 783713206245908614)) (node (lf 3557187603) (lf 92369446633500) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632852) (lf 117661971955796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 1108015258624950299) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84023517546404981246148614) (lf 13087719478) (lf 1153049060304551992) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 8264925058224903012382) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972287513) (lf 1098963530759962638) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304224719037) (lf 7969876223440722624526) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1302559) (lf 1376400) (lf 9076897071433748742214) (lf 1302559)) (node (lf 16980091037) (lf 1376328) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 1062939682415673380) (lf 14967038111) (lf 14967038111)) (node (lf 3260711) (lf 7969741119849947774998) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548869) (lf 3522869) (lf 7969885235038023893014) (lf 548869)) (node (lf 1297089471254331416) (lf 1008905282241953844) (lf 1153055658985029712) (lf 1297089471254331416)) (node (lf 106115624304824) (lf 98967589650476) (lf 106115624304824) (lf 106115624304824)) (node (lf 106994141370981130044981282) (lf 1071947981182058534) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3473761) (lf 1153049058962374692) (lf 11476787339)) (node (lf 59926672416781) (lf 8264952076524132401176) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906513037) (lf 105565330604086) (lf 15906513037) (lf 15906513037)) (node (lf 15638249640) (lf 1130533262130511942) (lf 15638249640) (lf 15638249640))) (node (node (lf 29139004465171) (lf 107212584845336) (lf 1044953867785797680) (lf 29139004465171)) (node (lf 93091568025196665124454420) (lf 98966515908636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834291348) (lf 698140415009931276) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980628) (lf 7969732107153134878732) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7896026202252887867526) (lf 15033172035) (lf 9076734940747651481668) (lf 7896026202252887867526)) (node (lf 106115288604825) (lf 105563719991326) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007699) (lf 1071941933398343700) (lf 1007699) (lf 1007699)) (node (lf 3482023) (lf 8707538824106122330132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 1153049058022850582) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 9664593998) (lf 8781713156148537688168) (lf 125905692598437)) (node (lf 11953940559313576148996) (lf 116559775957036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 127553751547952) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743109) (lf 3408241) (lf 7674737338654227218470) (lf 95117487743109)) (node (lf 26941189316623) (lf 10201186328) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 12885540928) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484325) (lf 1130534362313244752) (lf 16980484325) (lf 16980484325))) (node (node (lf 117110136283283) (lf 13087506460) (lf 140753863868464) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 8265105201110486532124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 1130533258238197772) (lf 135804250415303) (lf 135804250415303)) (node (lf 1112522164304265398) (lf 9003056020057410568204) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462613) (lf 83572548304920) (lf 1153051260133146692) (lf 101715094462613)) (node (lf 2056383) (lf 138549069316126) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 936833944711200790) (lf 2056395) (lf 2056395)) (node (lf 3260685) (lf 8560181044298291658772) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3375433) (lf 1062939679261065252) (lf 13221798021)) (node (lf 100616656707719) (lf 702645109988229144) (lf 1153056760912593012) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 105564793733166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 1130522266074546232) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593105863866925062) (lf 3416479) (lf 9076861025044543668262) (lf 9961593105863866925062)) (node (lf 1071961176664227982) (lf 711654507863588892) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 14227767368) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 1130533264412213352) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230220957885309060) (lf 878297596391964716) (lf 8781587028970692018232) (lf 7822230220957885309060)) (node (lf 101717107859607) (lf 6420241643651337650206) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 882790748645785614) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056315) (lf 7674593210272011567118) (lf 2056315) (lf 2056315))) (node (node (lf 1269899) (lf 954849992085504030) (lf 1153040265150922822) (lf 1269899)) (node (lf 4094009373) (lf 12080971828) (lf 4094009373) (lf 4094009373)) (node (lf 2072797) (lf 828752501791981604) (lf 2072797) (lf 2072797)) (node (lf 3211553) (lf 9076861015148939018260) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11208417415) (lf 3490133) (lf 9076689887159191650340) (lf 11208417415)) (node (lf 1044936279962468516) (lf 783718704340123672) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047159881) (lf 864790092018352180) (lf 7047159881) (lf 7047159881)) (node (lf 15638257863) (lf 1062957274601717828) (lf 15638257863) (lf 15638257863))) (node (node (lf 114358941237388) (lf 117657408553027) (lf 1107993268392067120) (lf 114358941237388)) (node (lf 12148170899) (lf 7084324429206577840156) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 1135023662652325972) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 140754334613612) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879251) (lf 12885450816) (lf 9076897063737167347768) (lf 118207768879251)) (node (lf 4362543159) (lf 7084360459103108497438) (lf 4362543159) (lf 4362543159)) (node (lf 5973286937) (lf 1130485979774369812) (lf 5973286937) (lf 5973286937)) (node (lf 9335178535360133824700) (lf 7969930266636251168782) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 855771350710796430) (lf 864785696119324716) (lf 8707836094666878156880) (lf 855771350710796430)) (node (lf 4362592287) (lf 116559507750996) (lf 4362592287) (lf 4362592287)) (node (lf 123710025179345) (lf 1107975678689460260) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391789) (lf 972859988790083606) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 7969930271034297679894) (lf 1106053)) (node (lf 1351843) (lf 12214992950) (lf 9003056061838852423768) (lf 1351843)) (node (lf 140750441922744) (lf 7822284272944942678060) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876163) (lf 1130538757541249062) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3195235) (lf 1153056755543883812) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 864774696171208728) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472298791108) (lf 116560447045686) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7315742795) (lf 1130537660177088582) (lf 7315742795) (lf 7315742795))) (node (node (lf 46732801155093) (lf 878288799225069596) (lf 140751984590896) (lf 46732801155093)) (node (lf 103916265447589) (lf 8265006121918684200988) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1130494775330652172) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298262528114529304756) (lf 1071933684510490636) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1677910037) (lf 16913031292) (lf 8781623064364780814404) (lf 1677910037)) (node (lf 864792845495894168) (lf 1134993975838097438) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827037) (lf 1130538756333289492) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 7969732111551181389844) (lf 3211529) (lf 3211529)))) (node (node (node (lf 303109) (lf 3522881) (lf 1153052356557783062) (lf 303109)) (node (lf 6641602578041397330052) (lf 14228258900) (lf 9076870068527682142312) (lf 6641602578041397330052)) (node (lf 14295801989) (lf 11543642156) (lf 14295801989) (lf 14295801989)) (node (lf 7315693637) (lf 130852286480432) (lf 7315693637) (lf 7315693637))) (node (node (lf 11611021453) (lf 3506545) (lf 8781541983078813581350) (lf 11611021453)) (node (lf 34637770711055) (lf 116558433779736) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 963875880890449984) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 1130538760359821392) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516071190661) (lf 86866250981406) (lf 7969876246530466807864) (lf 99516071190661)) (node (lf 31339772698647) (lf 9298167905236374257692) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 1130537656284774412) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986815065) (lf 1153052355886694412) (lf 7986815065) (lf 7986815065))) (node (node (lf 101165338640532) (lf 774704907478728732) (lf 7969930297422576746566) (lf 101165338640532)) (node (lf 1400987) (lf 963864889532268588) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 1130531059885998102) (lf 8389402717) (lf 8389402717)) (node (lf 3424531) (lf 8707800032884510294036) (lf 3424531) (lf 3424531)))) (node (node (node (lf 188423) (lf 3359055) (lf 7674674287159932289060) (lf 188423)) (node (lf 127005875298439) (lf 9297861658262689251352) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874311) (lf 8265105211006091182126) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 1107986673805738040) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 3539325) (lf 972878680487821360) (lf 87420906365063)) (node (lf 62126769446959) (lf 86871887822876) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 917576) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 1130537662458789992) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47832447000599) (lf 95665028186147) (lf 8560262128882793775160) (lf 47832447000599)) (node (lf 135801968320663) (lf 7822194193255813709854) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 936833944174329870) (lf 6510288983) (lf 6510288983)) (node (lf 2056427) (lf 882783596853985294) (lf 2056427) (lf 2056427))) (node (node (lf 4093878285) (lf 94569275457580) (lf 9076843028238220197958) (lf 4093878285)) (node (lf 12953559213) (lf 12215189558) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 1130512369127571492) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 738672805482364950) (lf 3195173) (lf 3195173)))) (node (node (node (lf 145137145528324) (lf 3473751) (lf 8707800041680603316260) (lf 145137145528324)) (node (lf 3154468875) (lf 92369177919512) (lf 3154468875) (lf 3154468875)) (node (lf 1925323) (lf 12080234548) (lf 1925323) (lf 1925323)) (node (lf 16040911015) (lf 1130537660042870852) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 1179715) (lf 1044943972181000240) (lf 1204243)) (node (lf 16308920467) (lf 94568469331996) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 123159664394326) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679221) (lf 1130538762373087342) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615582834823) (lf 589891) (lf 7969885260326791331908) (lf 100615582834823)) (node (lf 3825639449) (lf 810734801861902366) (lf 3825639449) (lf 3825639449)) (node (lf 123709622493337) (lf 1130494775867523092) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304157438144) (lf 8707836058382994440206) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8191210140077751713934) (lf 94567664582700) (lf 8781695128555888640080) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 14362673238) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474265) (lf 137999849750566) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408175) (lf 7674674279463350894614) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 9076734915458884042774) (lf 1597573)) (node (lf 1351717) (lf 1008911879311720512) (lf 9003074076237361938520) (lf 1351717)) (node (lf 614467) (lf 105564659515436) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 107762541953072) (lf 1892547) (lf 1892547))) (node (node (lf 1206988891270258698) (lf 3211625) (lf 972868784883105830) (lf 1206988891270258698)) (node (lf 846771849111306380) (lf 864774698855563288) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970471896088716) (lf 12214730806) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906726059) (lf 140750777180230) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371656237074) (lf 85767142006812) (lf 1108013059601662000) (lf 83418980840616371656237074)) (node (lf 134702591025301) (lf 85769423749148) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 891797947766325260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896951) (lf 8707754992490189996044) (lf 7986896951) (lf 7986896951))) (node (node (lf 3825410071) (lf 774702708455473176) (lf 8707908145663846449220) (lf 3825410071)) (node (lf 1564861) (lf 116558836432926) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 747682760361295894) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 936830091722620948) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 7969741127546529169444) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1179760) (lf 1153056760107286632) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 98967723868206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 138005084799024) (lf 6778560549) (lf 6778560549))) (node (node (lf 11611119757) (lf 3424633) (lf 8781587019075087368230) (lf 11611119757)) (node (lf 131403384971431) (lf 123155503644696) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192777) (lf 1135012667536048192) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040935654) (lf 1062968269717995608) (lf 16040935654) (lf 16040935654))) (node (node (lf 117108525670533) (lf 107212987826206) (lf 1153029269094957112) (lf 117108525670533)) (node (lf 34638307581975) (lf 774711505488019486) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 698139315632504846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852597305) (lf 8707538820807587446798) (lf 7852597305) (lf 7852597305))) (node (node (lf 118759605084308) (lf 10470162460) (lf 9002947965552190685254) (lf 118759605084308)) (node (lf 1548349) (lf 95668786495534) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 1130534358420930582) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 8781623037976501747732) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617368583) (lf 3539279) (lf 8707745998485074772004) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 6420178589958019465240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 11677859886) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 891820488761327684) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911367) (lf 85771571191836) (lf 140749836845104) (lf 96217938911367)) (node (lf 1369155863667154990) (lf 864783497901375516) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 64327672045589) (lf 15033172046) (lf 64327672045589) (lf 64327672045589)) (node (lf 13577312605488510992464) (lf 1071986464089030764) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47830836371463) (lf 864790088998453300) (lf 1153040264211398712) (lf 47830836371463)) (node (lf 9076626847213796245654) (lf 94568603549726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 1130531059349127182) (lf 5973401625) (lf 5973401625)) (node (lf 14020088513050675216444) (lf 8781478919489890746382) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 990878240020267148) (lf 11275468878) (lf 9076861042636729712710) (lf 990878240020267148)) (node (lf 12685058205) (lf 12886278208) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 972867689868099620) (lf 6376054815) (lf 6376054815)) (node (lf 3326245) (lf 1153011674626949142) (lf 3326245) (lf 3326245)))) (node (node (node (lf 145140366901254) (lf 3391835) (lf 8707836070477622345764) (lf 145140366901254)) (node (lf 11745452171) (lf 774702703623634968) (lf 11745452171) (lf 11745452171)) (node (lf 14027415693) (lf 117659824472116) (lf 14027415693) (lf 14027415693)) (node (lf 9076870068535266164902) (lf 140754334285892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 92369177567256) (lf 140750776483888) (lf 10134659219)) (node (lf 64324987412517) (lf 783712104586002460) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 15033303136) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852564533) (lf 1130538762775740532) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532435) (lf 639043) (lf 9002902928456405270596) (lf 118208171532435)) (node (lf 101717107974313) (lf 819742001116659742) (lf 101717107974313) (lf 101717107974313)) (node (lf 123159866687640) (lf 1130511268542185492) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162371) (lf 1153040261392826382) (lf 3162371) (lf 3162371))) (node (node (lf 4362330137) (lf 95667175882798) (lf 8781713142954398154832) (lf 4362330137)) (node (lf 12819292319) (lf 1376368) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764496) (lf 1130512369261789222) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178801) (lf 7674728322658879438870) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90117) (lf 3391797) (lf 9076680872263355498518) (lf 90117)) (node (lf 6510092317) (lf 98965710766132) (lf 9076870055333542608976) (lf 6510092317)) (node (lf 11806208975238779568176) (lf 810742495758942252) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 1130531060959739942) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3375457) (lf 8707908128071660404772) (lf 9597722763)) (node (lf 33538393350181) (lf 783709902878392344) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906513093) (lf 864791188845625398) (lf 15906513093) (lf 15906513093)) (node (lf 128108541542568) (lf 1044943975603830854) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7748434236364146507923) (lf 878307490654584856) (lf 1098992666072973360) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 8264952078723155656732) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406036) (lf 698136016963354636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 738667307924226060) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6715326495144419672198) (lf 14362001475) (lf 8707800059272789360708) (lf 6715326495144419672198)) (node (lf 106115288703145) (lf 8265006123018195828766) (lf 106115288703145) (lf 106115288703145)) (node (lf 778323) (lf 1044920335634071572) (lf 778323) (lf 778323)) (node (lf 3293443) (lf 9076897040647423164430) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3522875) (lf 8707908120375079010326) (lf 1204363)) (node (lf 10773348927598900822020) (lf 9664593992) (lf 9076897081329353392216) (lf 10773348927598900822020)) (node (lf 1728707) (lf 94565516820524) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 138002668585008) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049483) (lf 3244397) (lf 8707745999584586399782) (lf 95118293049483)) (node (lf 1062952877763625100) (lf 10201137176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523106831) (lf 1008911876090347584) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792478765) (lf 1062963871671484496) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108257235091) (lf 107212853608476) (lf 1099009158747635760) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 7896161312436369653788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 1044920335097200652) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805928128694) (lf 1153040261258608652) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 466969) (lf 83572548026392) (lf 8781713136357328388164) (lf 466969)) (node (lf 1564851) (lf 123155906297886) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1130511268676403222) (lf 1728715) (lf 1728715)) (node (lf 3178765) (lf 7674728321559367811092) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 936838887815643172) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 6641530511643681980440) (lf 9076897093423981297774) (lf 88859811120685952352403462)) (node (lf 117661100425350) (lf 7822284274044454305838) (lf 117661100425350) (lf 117661100425350)) (node (lf 16443613413) (lf 891813891691561016) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863536651) (lf 3219847) (lf 1153040263003439142) (lf 43433863536651)) (node (lf 1071961176664260774) (lf 6420178592157042720796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15034097808) (lf 1008922871206674504) (lf 15034097808) (lf 15034097808)) (node (lf 131407344877742) (lf 1130538760896692312) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957885309074) (lf 1376419) (lf 9076689898154307928120) (lf 7822230220957885309074)) (node (lf 93696104730989123407757334) (lf 1008898686111711262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 85221681004558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693418338862694456) (lf 7969732108252646506510) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1286299) (lf 864777999537930270) (lf 8781623065464292442182) (lf 1286299)) (node (lf 4094074925) (lf 98967321378868) (lf 4094074925) (lf 4094074925)) (node (lf 1810645) (lf 1130494776941264932) (lf 1810645) (lf 1810645)) (node (lf 3408159) (lf 9003056024455457079316) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 8707755005684329529380) (lf 10134610055)) (node (lf 101166412513444) (lf 8264852997332330070040) (lf 101166412513444) (lf 101166412513444)) (node (lf 57730333810761) (lf 864790089736650804) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 1130522266879852612) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206178758790) (lf 9664266307) (lf 1062957271447273520) (lf 783713206178758790)) (node (lf 7717953587) (lf 1134999475544096796) (lf 7717953587) (lf 7717953587)) (node (lf 102762974708232082422267924) (lf 1008922872280514644) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1990771) (lf 1108015261108060268) (lf 1990771) (lf 1990771))) (node (node (lf 84023517546408279781031942) (lf 107215269199936) (lf 9076861034940148318264) (lf 84023517546408279781031942)) (node (lf 31339772813337) (lf 783713204097630238) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385241) (lf 1107970730014720014) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345131228) (lf 8560172033800502018062) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2080563215) (lf 783720902826508332) (lf 1153055658313941062) (lf 2080563215)) (node (lf 1564735) (lf 116559507521614) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1130533259848810532) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 8707610882799672016918) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 90119) (lf 3359031) (lf 8560181045397803286550) (lf 90119)) (node (lf 1297089473536049176) (lf 1135006071808557108) (lf 1153056758496673872) (lf 1297089473536049176)) (node (lf 1153027620231151800) (lf 100067101294636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 1130534359494672422) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3490145) (lf 9076861023945032040484) (lf 13624270987)) (node (lf 59926403915789) (lf 98966247473176) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611397) (lf 963870381587365942) (lf 15906611397) (lf 15906611397)) (node (lf 15638233256) (lf 1071965573368102982) (lf 15638233256) (lf 15638233256))) (node (node (lf 46731190509587) (lf 1008913529116033048) (lf 1062968266563715120) (lf 46731190509587)) (node (lf 93091568025198314593222676) (lf 100066027552796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 738675560435449868) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 882782497342357516) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026205551489900678) (lf 15033983072) (lf 1153035866970128452) (lf 7896026205551489900678)) (node (lf 864792845495992488) (lf 86866653675550) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1007691) (lf 1130534358286712852) (lf 1007691) (lf 1007691)) (node (lf 3514795) (lf 1153003977911222292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3440961) (lf 9003074039953478221846) (lf 1089541)) (node (lf 99517145063557) (lf 1179726) (lf 9003074085033454960744) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 117659287601196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 138004279394352) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731940485) (lf 3441009) (lf 7969885243834116915238) (lf 9731940485)) (node (lf 61026184060967) (lf 7896161310237346398232) (lf 61026184060967) (lf 61026184060967)) (node (lf 100948774286038799349235726) (lf 954868681635692608) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484269) (lf 1098992668690514000) (lf 16980484269) (lf 16980484269))) (node (node (lf 86321931657349) (lf 107213659291678) (lf 140753998102576) (lf 86321931657349)) (node (lf 1499191) (lf 963856089681149980) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1071941932861472780) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913385) (lf 1153049057351761932) (lf 7986913385) (lf 7986913385))) (node (node (lf 119307280507029) (lf 1134990678645768216) (lf 1153052359644790852) (lf 119307280507029)) (node (lf 1466539) (lf 783720904437121068) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 1130517865746268182) (lf 1663131) (lf 1663131)) (node (lf 3162383) (lf 8707754996888236507156) (lf 3162383) (lf 3162383)))) (node (node (node (lf 882795696851353733) (lf 3408201) (lf 1107975676205858852) (lf 882795696851353733)) (node (lf 127005875314855) (lf 7895909108658213191704) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453701) (lf 11677532206) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 1130531062167699512) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105864873598982) (lf 3441021) (lf 1153051258119880742) (lf 9961593105864873598982)) (node (lf 8781505959233624260750) (lf 7822131141761518780444) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 14362001480) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 1071984265065775208) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 94568939323436) (lf 9002947957855609290808) (lf 1237015)) (node (lf 135802102669479) (lf 6641602572536254922782) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 1130511268139532302) (lf 5973401685) (lf 5973401685)) (node (lf 1024123) (lf 7969741115451901263886) (lf 1024123) (lf 1024123))) (node (node (lf 1286173) (lf 1008893187614048286) (lf 8707908146763358076998) (lf 1286173)) (node (lf 8389107757) (lf 100066833006646) (lf 8389107757) (lf 8389107757)) (node (lf 1810589) (lf 882795697320525860) (lf 1810589) (lf 1810589)) (node (lf 3244321) (lf 1153051256911921172) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13355901063) (lf 3539285) (lf 1153030367264423972) (lf 13355901063)) (node (lf 127555698237606) (lf 810740302104395800) (lf 127555698237606) (lf 127555698237606)) (node (lf 99135754527527676485877828) (lf 9298023803242437673012) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 1130533261996294212) (lf 15638257831) (lf 15638257831))) (node (node (lf 114358941237388) (lf 123154966773795) (lf 140750642249776) (lf 114358941237388)) (node (lf 16308936883) (lf 774704902646890524) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771155) (lf 14227996756) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662515) (lf 1130537662861443182) (lf 16443662515) (lf 16443662515))) (node (node (lf 87421443301511) (lf 13087801408) (lf 1153055657374416952) (lf 87421443301511)) (node (lf 3825655833) (lf 810734799580200990) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509781) (lf 738675560972320788) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304224555201) (lf 8781587005880947834894) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 999886538786652302) (lf 94567664255020) (lf 8781623070961850581072) (lf 999886538786652302)) (node (lf 4228309039) (lf 1135023665605214292) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490649) (lf 1130538757407031332) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457325) (lf 1107967979624464406) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 8560226081394077073430) (lf 1138821)) (node (lf 1368227) (lf 105562780532800) (lf 9076843038133824847960) (lf 1368227)) (node (lf 140750441906360) (lf 8265006130714777223212) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876131) (lf 140754334040102) (lf 1876131) (lf 1876131))) (node (node (lf 9887652997285959254020) (lf 3309923) (lf 882796790993518630) (lf 9887652997285959254020)) (node (lf 95119232770189) (lf 864774696573861912) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280788394124) (lf 8265105215404137693238) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7315742763) (lf 1107994370387132486) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801187861) (lf 107213659275292) (lf 1062977062656868400) (lf 46732801187861)) (node (lf 103916265447573) (lf 864776897878818844) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 85221546786828) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041811574325428) (lf 1098955282677366796) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1677910037) (lf 702645114417414168) (lf 9002983993249698086980) (lf 1677910037)) (node (lf 516147) (lf 10603839518) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 140754333892628) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 8707601874500905631764) (lf 3227913) (lf 3227913)))) (node (node (node (lf 565253) (lf 3547567) (lf 9076897045045469675542) (lf 565253)) (node (lf 8412526040113757855906) (lf 14362476630) (lf 1153052362060709992) (lf 8412526040113757855906)) (node (lf 1026937276495052932) (lf 138550008840236) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693605) (lf 130850138996784) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 3539313) (lf 1153030367398641702) (lf 95118293049477)) (node (lf 61026049777679) (lf 117657945423896) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412361) (lf 117660629778496) (lf 53331750412361) (lf 53331750412361)) (node (lf 61030076637231) (lf 140754334384208) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 117108257235077) (lf 954849988058832926) (lf 8707746009480191049784) (lf 117108257235077)) (node (lf 65424767508519) (lf 123155772080156) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 1107970729880502284) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986815033) (lf 6124994650483552600078) (lf 7986815033) (lf 7986815033))) (node (node (lf 118757524684948) (lf 864776900026302492) (lf 8560226107782356140102) (lf 118757524684948)) (node (lf 2056363) (lf 1008900885806055468) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 1062934734277804054) (lf 6510321693) (lf 6510321693)) (node (lf 3195157) (lf 9002947938064399990804) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3408207) (lf 7305793448880598712356) (lf 319495)) (node (lf 6715398561535624495238) (lf 85772107743256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416071) (lf 117659421818926) (lf 5436416071) (lf 5436416071)) (node (lf 7986815079) (lf 1107986671658254392) (lf 7986815079) (lf 7986815079))) (node (node (lf 96216999387271) (lf 3383707) (lf 1044936275599491120) (lf 96216999387271)) (node (lf 62126769446957) (lf 774711505353801756) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135158293) (lf 16912449608) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129722695729) (lf 1108013062084804712) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 30238650327059) (lf 95665028358190) (lf 8781623057767711047736) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 8264916051025648255006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 1130517865209397262) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072701) (lf 936826793187737614) (lf 2072701) (lf 2072701))) (node (node (lf 6241361933) (lf 95668787085358) (lf 1153049061244076102) (lf 6241361933)) (node (lf 12953559197) (lf 105564391194688) (lf 12953559197) (lf 12953559197)) (node (lf 6510338127) (lf 936838887815544859) (lf 6510338127) (lf 6510338127)) (node (lf 3227941) (lf 7231862349700968775702) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188989885655072772) (lf 3490135) (lf 8781587017975575740452) (lf 1188989885655072772)) (node (lf 11745468587) (lf 1008898685709058072) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 8265096207105371308084) (lf 1663115) (lf 1663115)) (node (lf 16577781959) (lf 1107993270875504708) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 1597584) (lf 1062958370958917680) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 7084333436405832597532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510599237781) (lf 14362214486) (lf 121510599237781) (lf 121510599237781)) (node (lf 68727329415221) (lf 140753461272686) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118207768879239) (lf 1597512) (lf 8560181070686570725444) (lf 118207768879239)) (node (lf 4362543129) (lf 9297969747952281223198) (lf 4362543129) (lf 4362543129)) (node (lf 123159866687700) (lf 85222083657748) (lf 123159866687700) (lf 123159866687700)) (node (lf 141304157438144) (lf 8781623034677966864398) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 2080612377) (lf 11543904300) (lf 9003056057440805912656) (lf 2080612377)) (node (lf 12953575599) (lf 123156577517664) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474257) (lf 882796796832153638) (lf 141302345474257) (lf 141302345474257)) (node (lf 3457327) (lf 8781478923887937257494) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1153035863883120662) (lf 1138823)) (node (lf 29140078338053) (lf 105562780860480) (lf 9076861052532334362712) (lf 29140078338053)) (node (lf 680003) (lf 954857684640268332) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 138001863180336) (lf 1892515) (lf 1892515))) (node (node (lf 1206988891270258692) (lf 3228009) (lf 7305793449980110340134) (lf 1206988891270258692)) (node (lf 1062952877763674276) (lf 105563317338136) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472298741900) (lf 138550679928886) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15772246187) (lf 140754334302278) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980840614172431630340) (lf 107212853329948) (lf 140753058463792) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 10469572636) (lf 103915996881045) (lf 103915996881045)) (node (lf 103366625961301253300994070) (lf 1130512367516958732) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 9002902897670079692812) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893719) (lf 783709907710230552) (lf 8781695121958818873412) (lf 5972893719)) (node (lf 1548467) (lf 8265105202209998159902) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 1130494776001740822) (lf 1827027) (lf 1827027)) (node (lf 3391755) (lf 1071938082557001748) (lf 3391755) (lf 3391755)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 8707610890496253411364) (lf 4630683653)) (node (lf 1368103) (lf 16912613500) (lf 9076870070726705397868) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 819750794525327406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 135250333057072) (lf 15906709733) (lf 15906709733))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 1153035864956862502) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 10201464856) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271052884099144) (lf 12885819456) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 131407344877742) (lf 1130533263338471512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136348821) (lf 10603749406) (lf 7674737348549831868472) (lf 117110136348821)) (node (lf 65424633159703) (lf 783718704742776862) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 698140415144149006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852466233) (lf 8781325797102559870990) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269787) (lf 92369581113374) (lf 9076734941847163109446) (lf 1269787)) (node (lf 4362575925) (lf 1008901985317683246) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1107970730551590934) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 9002983966861419020308) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 9002893903664964468772) (lf 4764852231)) (node (lf 101716168335525) (lf 6641539518842936737816) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436416069) (lf 138550143057966) (lf 5436416069) (lf 5436416069)) (node (lf 7449927751) (lf 1130512371275055172) (lf 7449927751) (lf 7449927751))) (node (node (lf 711647915559436422) (lf 86871082819614) (lf 891820483057057840) (lf 711647915559436422)) (node (lf 1369155863667154988) (lf 92369446305820) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 64327135043605) (lf 917582) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992432) (lf 1130534364192292972) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 47832447049751) (lf 1008905279020490804) (lf 8781695115361749106744) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 7084333437505344225310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 1062934733740933134) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050138345532) (lf 9002839848374808018958) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 990895282651873428) (lf 116559508013140) (lf 1153051260267364422) (lf 990895282651873428)) (node (lf 16980091061) (lf 117659019165768) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 1130522264732368932) (lf 6375989279) (lf 6375989279)) (node (lf 3162407) (lf 7231871356900223533078) (lf 3162407) (lf 3162407)))) (node (node (node (lf 145140366901252) (lf 3440987) (lf 8781623046772594769956) (lf 145140366901252)) (node (lf 15772016811) (lf 8264916047727113371672) (lf 15772016811) (lf 15772016811)) (node (lf 15906463941) (lf 9298167918430513791028) (lf 15906463941) (lf 15906463941)) (node (lf 1908841) (lf 936857584546742342) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 92369916723224) (lf 972891874627551280) (lf 12013707411)) (node (lf 31339638464533) (lf 95667980976156) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 138553498501216) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852433461) (lf 140754334679156) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985488007) (lf 1597518) (lf 9076689904751377694788) (lf 100615985488007)) (node (lf 101717107974297) (lf 100066161770526) (lf 101717107974297) (lf 101717107974297)) (node (lf 123159866671256) (lf 891797948303196180) (lf 123159866671256) (lf 123159866671256)) (node (lf 3187075) (lf 1153049057485979662) (lf 3187075) (lf 3187075))) (node (node (lf 6509813785) (lf 95667175931950) (lf 9003074071839315427408) (lf 6509813785)) (node (lf 12819226783) (lf 16912810108) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 936839992360697894) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211569) (lf 7969876227838769135638) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 1153029266813255702) (lf 155653)) (node (lf 6510092313) (lf 98965710815284) (lf 1153052360450097232) (lf 6510092313)) (node (lf 141300197744825) (lf 8264952087519248678956) (lf 141300197744825) (lf 141300197744825)) (node (lf 876645) (lf 1062940781927301158) (lf 876645) (lf 876645))) (node (node (lf 11476770955) (lf 3408225) (lf 9003056033251550101540) (lf 11476770955)) (node (lf 26941055082509) (lf 95667712540696) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027366541) (lf 864791189248278582) (lf 14027366541) (lf 14027366541)) (node (lf 128108541542568) (lf 1130531063107223622) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1220629) (lf 83567715835928) (lf 1107999865461932080) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 810733702350274588) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9002984002601856041108) (lf 698139315498287116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664330421) (lf 7305649320498383061004) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7895918115861830975622) (lf 14362894422) (lf 8781587035567761784900) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 864777997390446622) (lf 106115288703129) (lf 106115288703129)) (node (lf 778267) (lf 1130531059751780372) (lf 778267) (lf 778267)) (node (lf 3350935) (lf 7674521155976508391444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3350935) (lf 9003056025554968707094) (lf 1597579)) (node (lf 99517413531813) (lf 1179720) (lf 1153055659521900632) (lf 99517413531813)) (node (lf 1613893) (lf 11543363628) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 118757658394672) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10537246859) (lf 3162479) (lf 8781532975879558823974) (lf 10537246859)) (node (lf 1433647) (lf 1008889885857792024) (lf 1433647) (lf 1433647)) (node (lf 61028331806735) (lf 105560633098304) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930605) (lf 1130533262801600592) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626131) (lf 1134992876326379548) (lf 1108016358136594480) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 9298113862040845713436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653084887) (lf 1130531059214909452) (lf 135804653084887) (lf 135804653084887)) (node (lf 1112522164304265398) (lf 8707908114877520871436) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 729113) (lf 954846693550620696) (lf 9003074065242245660740) (lf 729113)) (node (lf 1564843) (lf 1134993975838375966) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 891797948437413910) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 9002893894868871446548) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 972867685371478052) (lf 11074183301)) (node (lf 100617059377319) (lf 7084252369413516525592) (lf 1153055660998295662) (lf 100617059377319)) (node (lf 126457193447558) (lf 8265006131814288850990) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676933) (lf 1130512370469748792) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863667727) (lf 3375485) (lf 8707908129171172032550) (lf 43433863667727)) (node (lf 1071952929991475342) (lf 6641539521041959993372) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 116555749425224) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 140754334449752) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230218758660702340) (lf 1597608) (lf 1153030368606601272) (lf 7822230218758660702340)) (node (lf 101717107957911) (lf 92369580851230) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 137998239137806) (lf 1777753) (lf 1777753)) (node (lf 1693418338057388088) (lf 8781388847497343172622) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1302683) (lf 86871082860574) (lf 9002983994349209714758) (lf 1302683)) (node (lf 4094074909) (lf 954862088324022324) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 90170355744804) (lf 16980353237) (lf 16980353237)) (node (lf 3440927) (lf 9076843000750429503508) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 8781541981979301953572) (lf 11208351879)) (node (lf 1044936279962468516) (lf 711652311524687896) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5973352521) (lf 7822284277342989189172) (lf 5973352521) (lf 5973352521)) (node (lf 16040927463) (lf 1044942876092203076) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697059469) (lf 13087408200) (lf 1071964470836232240) (lf 114908697059469)) (node (lf 3691405331) (lf 11275567132) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 9298167936022699835476) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913395) (lf 1108015258960576620) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301523) (lf 954868679756505152) (lf 9076870042139403075640) (lf 87421443301523)) (node (lf 3825655861) (lf 9297942726354516951070) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 140754333843470) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345000124) (lf 8707745986390446866446) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572064459407374) (lf 810742500590780460) (lf 1153056757825585222) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 138549740404814) (lf 4362592311) (lf 4362592311)) (node (lf 6510321745) (lf 1071946881670430756) (lf 6510321745) (lf 6510321745)) (node (lf 3326247) (lf 1153012774138593302) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 9076689879462610255894) (lf 155659)) (node (lf 303139) (lf 12080775220) (lf 8707908156658962727000) (lf 303139)) (node (lf 1153027620231151800) (lf 864785691287486508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 1130537658029604902) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3514795) (lf 1153051257985663012) (lf 13624500363)) (node (lf 90671650296583557193433100) (lf 819738699897421848) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14832672909) (lf 12214403126) (lf 14832672909) (lf 14832672909)) (node (lf 1925227) (lf 1130534361642156102) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 10201096216) (lf 1071975465952673840) (lf 29139004497941)) (node (lf 101716973740197) (lf 864776895194464284) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 1130493675819008012) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513849524) (lf 891789696731316236) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7896026205551422750854) (lf 917571) (lf 8560262135479863541828) (lf 7896026205551422750854)) (node (lf 864792845495992472) (lf 10603790366) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 614427) (lf 1098963531162615828) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 738671705970737172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3473729) (lf 9076861016248450646038) (lf 106501)) (node (lf 125906229469349) (lf 1008922874427998292) (lf 9076861061328427384936) (lf 125906229469349)) (node (lf 11953940565910645915652) (lf 9298167914032467279916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 129752774836272) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293082253) (lf 3457393) (lf 8560181054193896308774) (lf 95118293082253)) (node (lf 61026184060943) (lf 8265096191712208519192) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465358) (lf 9298113881832055013440) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413930598572) (lf 1130537660848177232) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 99516339658901) (lf 810734798842003486) (lf 7305793459875714990136) (lf 99516339658901)) (node (lf 31339772796967) (lf 117658213859356) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 1130534357749841932) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913369) (lf 9076861010750892507148) (lf 7986913369) (lf 7986913369))) (node (node (lf 119309428007063) (lf 10201727000) (lf 1153055658179723332) (lf 119309428007063)) (node (lf 1466523) (lf 810742502201393196) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 972862741730230294) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211535) (lf 1153030366190682132) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3424585) (lf 140748494602276) (lf 1105927)) (node (lf 127004935774343) (lf 8264843990133075312664) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259987013) (lf 11677581358) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1062950677531951160) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365067) (lf 3473789) (lf 9076897053841562697766) (lf 87420906365067)) (node (lf 35737416622125) (lf 8264852999531353325596) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 15033172040) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 1130534363923857512) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 17044108140563) (lf 11543273516) (lf 9076734934150581715000) (lf 17044108140563)) (node (lf 135802102669463) (lf 7084324430306089467934) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603545) (lf 891797947900542990) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072827) (lf 8707610878401625505806) (lf 2072827) (lf 2072827))) (node (node (lf 1946329101) (lf 1134993977180651550) (lf 8781695123058330501190) (lf 1946329101)) (node (lf 8389107741) (lf 100066833055798) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 1130511269615927332) (lf 16980353181) (lf 16980353181)) (node (lf 3277089) (lf 1153052356423565332) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 7969930278730879074340) (lf 13356032135)) (node (lf 127555698237604) (lf 864783497632940056) (lf 127555698237604) (lf 127555698237604)) (node (lf 1663051) (lf 105565196386356) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 1071964473856475204) (lf 16577847527) (lf 16577847527))) (node (node (lf 13959831694) (lf 9664593987) (lf 936857579513495600) (lf 13959831694)) (node (lf 12282388627) (lf 8264916049926136627228) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 138552693194836) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 1108016360619688046) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985504407) (lf 7516782659) (lf 1153056756886061112) (lf 100615985504407)) (node (lf 35737953542169) (lf 7822230222052832739358) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441764505) (lf 1130493676355878932) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249042656) (lf 1153035863346249742) (lf 17249042656) (lf 17249042656))) (node (node (lf 999903581552459926) (lf 954857688666898476) (lf 9076770976141740277840) (lf 999903581552459926)) (node (lf 4228309023) (lf 14228455508) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490641) (lf 140754334023716) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522861) (lf 140747555078166) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 8707800033984021921814) (lf 1204357)) (node (lf 1400995) (lf 105562780581952) (lf 1153049062452035672) (lf 1400995)) (node (lf 565315) (lf 864785693971841068) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 101165472088112) (lf 1925351) (lf 1925351))) (node (node (lf 1206980094170578948) (lf 3342691) (lf 891803990382477350) (lf 1206980094170578948)) (node (lf 103915460010125) (lf 7896071238244798824472) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963874826322060) (lf 117659958689846) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040960235) (lf 1107994368239648838) (lf 16040960235) (lf 16040960235))) (node (node (lf 83417800140907063963435012) (lf 878307490923020316) (lf 1071984262045827120) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 9298023790048298139676) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 828747552983023628) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 140746883989516) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301653) (lf 711652313672171544) (lf 9076770969544670511172) (lf 31337759301653)) (node (lf 417835) (lf 954849989938020382) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 738675561106538518) (lf 1810635) (lf 1810635)) (node (lf 3260681) (lf 7674593213570546450452) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 747687701318516772) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 1135030261064368224) (lf 9076897090125446414440) (lf 8412490009117514285188)) (node (lf 1630279) (lf 7822230230848925761582) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 138004682096688) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537246853) (lf 3252619) (lf 7969930279830390702118) (lf 10537246853)) (node (lf 91276186993368266130636814) (lf 1008889886931681304) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843434569) (lf 9298167925027583557696) (lf 62127843434569) (lf 62127843434569)) (node (lf 61029808201775) (lf 1044953871208480856) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 117110136316053) (lf 1008893184392585246) (lf 8781532985775163473976) (lf 117110136316053)) (node (lf 65424767508503) (lf 10469900316) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 1130538755796418572) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986683961) (lf 7231799294908138962958) (lf 7986683961) (lf 7986683961))) (node (node (lf 972878684850667668) (lf 85771571281948) (lf 8707800060372300988486) (lf 972878684850667668)) (node (lf 2056347) (lf 11544100908) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 1130533258909286422) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 9076734914359372414996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3457359) (lf 7674728330355460833316) (lf 581639)) (node (lf 8486285992611741450374) (lf 756691609017630744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 9298167915131978907694) (lf 5973286983) (lf 5973286983)) (node (lf 7047274567) (lf 1130538758749208632) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938927759) (lf 116561319460899) (lf 1071957873766367280) (lf 96217938927759)) (node (lf 1369129474381430828) (lf 783718704608559132) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 64327403610181) (lf 14227767374) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722499121) (lf 1130538761970434152) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 47830836371475) (lf 11677491246) (lf 9002983986652628320312) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 774706004842872862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 972862741193359374) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675347548) (lf 140747018207246) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 85837127663780156267462668) (lf 105564391735360) (lf 8781713137456840015942) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 1008911880922333248) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 936838892849070116) (lf 6510338079) (lf 6510338079)) (node (lf 3260709) (lf 7674584207470803320854) (lf 3260709) (lf 3260709)))) (node (node (node (lf 145140366753796) (lf 3539287) (lf 9002947946860493013028) (lf 145140366753796)) (node (lf 11611234443) (lf 92369178198040) (lf 11611234443) (lf 11611234443)) (node (lf 14027415749) (lf 116560312827956) (lf 14027415749) (lf 14027415749)) (node (lf 16577781927) (lf 1130538759554515012) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422740499) (lf 878287699444989976) (lf 1071965570347876400) (lf 3422740499)) (node (lf 1482805) (lf 783712102304301084) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 138552827412566) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566549) (lf 140754334629998) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782161559) (lf 117653516173379) (lf 8707755023276515573828) (lf 118209782161559)) (node (lf 11511056563710617616408) (lf 98966650126366) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1008925627905638552) (lf 137998641790996) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17248813248) (lf 9002983963562884136974) (lf 17248813248) (lf 17248813248))) (node (node (lf 4362330141) (lf 819750799357165614) (lf 9076843033735778336848) (lf 4362330141)) (node (lf 12953575583) (lf 1135030262674980960) (lf 12953575583) (lf 12953575583)) (node (lf 141302345441489) (lf 1130511269750145062) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506479) (lf 9076626829067826954262) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 8707836062781040951318) (lf 1204359)) (node (lf 55528894341157) (lf 12886081600) (lf 1153051261475323992) (lf 55528894341157)) (node (lf 1614019) (lf 963864884029227052) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 108862053597232) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720907) (lf 3309929) (lf 7674728331454972461094) (lf 86321394720907)) (node (lf 1062944631225090188) (lf 963853888912949272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523139655) (lf 1008911876090298432) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023324234301610) (lf 972891879123910736) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840616371656237060) (lf 954848888547205148) (lf 1071986461069115440) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 1008892084881047580) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 936833944040112140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 65428660084791) (lf 1153030365653811212) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 204821) (lf 819738704729260056) (lf 9003056050843736145988) (lf 204821)) (node (lf 1548459) (lf 117658348077086) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 85222217875478) (lf 1827019) (lf 1827019)) (node (lf 3457291) (lf 1098959680723877908) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 1153012775078117412) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 5829873772398985314328) (lf 1153052362329145452) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 7896026214343152943150) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 138005219033136) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3506553) (lf 8560262118987189125158) (lf 1171471)) (node (lf 131404458746023) (lf 138548666662936) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396716473473078771784) (lf 138551351017536) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 131407344877742) (lf 1130534362850115672) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136283269) (lf 13087522846) (lf 7969885253729721565240) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 810740302507048990) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 738675560569667598) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7047159865) (lf 6125057700878335901710) (lf 7047159865) (lf 7047159865))) (node (node (lf 237595) (lf 774706006990356510) (lf 1153035867104346182) (lf 237595)) (node (lf 4362575917) (lf 95668786823214) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 140747891458070) (lf 1843421) (lf 1843421)) (node (lf 3490077) (lf 1153040261795479572) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3211601) (lf 1153029267752779812) (lf 2617434119)) (node (lf 128104447402149) (lf 7084261376612771282968) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745221) (lf 819754093060210740) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 936856485035114564) (lf 7449927719) (lf 7449927719))) (node (node (lf 783705509597364358) (lf 107212988088350) (lf 936856480001851440) (lf 783705509597364358)) (node (lf 1466419) (lf 954855490448949276) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 16912449614) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 1099008061853302892) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84022336846697872777953286) (lf 12080144436) (lf 9003056044246666379320) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 783713201815928862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 1071941932995690510) (lf 6510288981) (lf 6510288981)) (node (lf 114852565098911132447113276) (lf 9076626824669780443150) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990895282651873420) (lf 123156577779808) (lf 9076870049835984470086) (lf 990895282651873420)) (node (lf 12684992669) (lf 123156577386568) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 1044925283906158628) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 7305658333195195957270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138699) (lf 3490139) (lf 9002983975657512042532) (lf 1138699)) (node (lf 8633859947400709554314) (lf 774702706307989528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13624713357) (lf 123157382692916) (lf 13624713357) (lf 13624713357)) (node (lf 7584161865) (lf 1130517868967493702) (lf 7584161865) (lf 7584161865))) (node (node (lf 14161191059) (lf 92369177829400) (lf 1044949469739221040) (lf 14161191059)) (node (lf 64325255864357) (lf 810733700068573212) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 16912449648) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 140754334695542) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532423) (lf 1008922871206674499) (lf 1153030369411907652) (lf 118208171532423)) (node (lf 106115288719529) (lf 864777994706092062) (lf 106115288719529) (lf 106115288719529)) (node (lf 761939) (lf 936833944576983060) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 9076861011850404134926) (lf 3195139) (lf 3195139))) (node (node (lf 6510092319) (lf 1008901983707070510) (lf 9076861048134287851600) (lf 6510092319)) (node (lf 1581121) (lf 6641611587432091074604) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 1130517866820010022) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244337) (lf 8560172038198548529174) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 7674737329858134196246) (lf 286725)) (node (lf 1297071879068287000) (lf 954862086713409588) (lf 9076897076931306881104) (lf 1297071879068287000)) (node (lf 141300197728441) (lf 810742498443296812) (lf 141300197728441) (lf 141300197728441)) (node (lf 843843) (lf 1130533259983028262) (lf 843843) (lf 843843))) (node (node (lf 13624254603) (lf 3440993) (lf 9076843009546522525732) (lf 13624254603)) (node (lf 59926672416805) (lf 810731500642664472) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832771213) (lf 8265006136212335362102) (lf 14832771213) (lf 14832771213)) (node (lf 128108541542568) (lf 1062958374113345606) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 15944596496403) (lf 83567716098072) (lf 140751447654448) (lf 15944596496403)) (node (lf 93091568025198314593337364) (lf 9297969746852769595420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 1130484879725854732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134705544077493) (lf 7674584201973245181964) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026205551489900690) (lf 1135030259721961539) (lf 9002947964452679057476) (lf 7896026205551489900690)) (node (lf 101716973658265) (lf 9298023791147809767454) (lf 101716973658265) (lf 101716973658265)) (node (lf 680011) (lf 1062934734143586324) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 7969669061156398088212) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3375425) (lf 9076843001849941131286) (lf 1597587)) (node (lf 95119098552453) (lf 123154966773838) (lf 1153056759033544792) (lf 95119098552453)) (node (lf 11953868501719538221060) (lf 8265096202707324796972) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1876069) (lf 138003205521456) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720901) (lf 3285391) (lf 1153029267886997542) (lf 86321394720901)) (node (lf 26941189349415) (lf 83570400542744) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197523471) (lf 1135012667535769664) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429734148749317144620) (lf 1071971070926241872) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 117108525670547) (lf 10469531676) (lf 140753461166128) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 116558702215196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 1062934733606715404) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805122822326) (lf 8781695091172493295628) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 5973155865) (lf 1008889889079164952) (lf 9076861041537218084932) (lf 5973155865)) (node (lf 1564827) (lf 10604118046) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 1130512368188047382) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 7674737328758622568468) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 1044925280483147812) (lf 13221666949)) (node (lf 96218610196615) (lf 702645109585575960) (lf 1153056760509939822) (lf 96218610196615)) (node (lf 1035945575395639430) (lf 9298023799943902789678) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 936849887965347896) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448981879698046982) (lf 3391869) (lf 9003074048749571244070) (lf 9961448981879698046982)) (node (lf 1071961176664260750) (lf 7084261378811794538524) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 1135023662652096584) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 1062977065811017832) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230220957683957892) (lf 783720904101576748) (lf 7969930289725995352120) (lf 7822230220957683957892)) (node (lf 135802102669491) (lf 11275583518) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348821) (lf 828747553117241358) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693417238545760312) (lf 7231871352502177021966) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1269907) (lf 86871082909726) (lf 9076770970644182138950) (lf 1269907)) (node (lf 8389107765) (lf 1135006073419169844) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 137999715532836) (lf 14832803997) (lf 14832803997)) (node (lf 3473695) (lf 9003074038853966594068) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 9002902910864219226148) (lf 13355835527)) (node (lf 127554691580068) (lf 86871619387416) (lf 127554691580068) (lf 127554691580068)) (node (lf 7047094345) (lf 8265006135112823734324) (lf 7047094345) (lf 7047094345)) (node (lf 16577798375) (lf 1130531062973005892) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731948684) (lf 116557896908867) (lf 1098986069003108400) (lf 9731948684)) (node (lf 12282405043) (lf 6641602571436743295004) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400518164) (lf 123159530176596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896691) (lf 1130538762238869612) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834835) (lf 1135012667535679552) (lf 1153052358839484472) (lf 100615582834835)) (node (lf 35737953558553) (lf 95668115193886) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288921) (lf 698140415546802196) (lf 6510288921) (lf 6510288921)) (node (lf 9445872513899808129212) (lf 1153030365788028942) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122606218043535) (lf 819749699845537836) (lf 8560262142076933308496) (lf 122606218043535)) (node (lf 4362592303) (lf 1376334) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 1130534359360454692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375405) (lf 936831191234248726) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 1153030366324899862) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1008906381753581622) (lf 8781695132953935151192) (lf 319523)) (node (lf 140750441922748) (lf 864785691690139692) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990885) (lf 1107976778201088038) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 1153052357497307172) (lf 7453250302387237781643)) (node (lf 90673421238059478307651620) (lf 100065759117336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906414733) (lf 12214452278) (lf 15906414733) (lf 15906414733)) (node (lf 7449976939) (lf 1098987171132375110) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 13087473688) (lf 1108004263508508720) (lf 46731190542357)) (node (lf 134702322573461) (lf 864776895597117468) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 747682759690207244) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 972854491231944716) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1253401) (lf 16912449603) (lf 8707836088069808390212) (lf 1253401)) (node (lf 833265998702641304) (lf 954849988058923038) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825608356753915930) (lf 1130537656821645332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 7674584206371291693076) (lf 3178761) (lf 3178761)))) (node (node (node (lf 172037) (lf 3506497) (lf 9076870023447705403414) (lf 172037)) (node (lf 125905424130181) (lf 1135023663994601556) (lf 1153051262549065832) (lf 125905424130181)) (node (lf 15369674949) (lf 123156845821996) (lf 15369674949) (lf 15369674949)) (node (lf 7047258149) (lf 138004547862576) (lf 7047258149) (lf 7047258149))) (node (node (lf 10537279629) (lf 3482023) (lf 8707755006783841157158) (lf 10537279629)) (node (lf 25841409253391) (lf 954846691403137048) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 116561118134336) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 1107999867945271376) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 878307491057238046) (lf 7674728341350577111096) (lf 117108525703317)) (node (lf 31339772796951) (lf 1008892085954936860) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 1098963530625744908) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913337) (lf 1153051256375050252) (lf 7986913337) (lf 7986913337))) (node (node (lf 119309428007061) (lf 711654512695427100) (lf 1153056757691367492) (lf 119309428007061)) (node (lf 2056371) (lf 94569274867756) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 1044920335768289302) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 8560226080294565445652) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3457353) (lf 7231952429390097743908) (lf 122887)) (node (lf 100617059360903) (lf 702645112269930520) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528773) (lf 116559910174766) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 1130537659237564472) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387275) (lf 3506557) (lf 882806686598234160) (lf 96216999387275)) (node (lf 62125695688749) (lf 711654510547943452) (lf 62125695688749) (lf 62125695688749)) (node (lf 8929188018558074372242) (lf 138546787516488) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856716849) (lf 1099005862830047336) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830836387863) (lf 95668450951214) (lf 1153035866164822072) (lf 47830836387863)) (node (lf 100617327796375) (lf 774706002561171486) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 1130512367651176462) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056435) (lf 8781397854696597929998) (lf 2056435) (lf 2056435))) (node (node (lf 6241361941) (lf 10604380190) (lf 9003056051943247773766) (lf 6241361941)) (node (lf 12953559221) (lf 963870387090407478) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 891802896575283236) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 1153055654958497812) (lf 3178789) (lf 3178789)))) (node (node (node (lf 891803995751956615) (lf 3408215) (lf 8560226089090658467876) (lf 891803995751956615)) (node (lf 3154485291) (lf 92369177870360) (lf 3154485291) (lf 3154485291)) (node (lf 5302214667) (lf 12080185396) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 1130534361507938372) (lf 16040911047) (lf 16040911047))) (node (node (lf 13959831692) (lf 138548129792067) (lf 972886377069330480) (lf 13959831692)) (node (lf 16308953267) (lf 774704905331245084) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 9298167937122211463254) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 1108016358472204398) (lf 2007157) (lf 2007157))) (node (node (lf 118208171548823) (lf 1335368) (lf 7674737355146901635140) (lf 118208171548823)) (node (lf 4362543157) (lf 8264952079822667284510) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509721) (lf 747682760227078164) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249042624) (lf 8560262105793049591822) (lf 17249042624) (lf 17249042624))) (node (node (lf 999903581552459918) (lf 1008900884195442732) (lf 8707908152260916215888) (lf 999903581552459918)) (node (lf 4228243487) (lf 117659019378774) (lf 4228243487) (lf 4228243487)) (node (lf 123709890961617) (lf 91269867372582) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359023) (lf 7305739397988488773654) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 9002947939163911618582) (lf 1335429)) (node (lf 1466531) (lf 954868683783176256) (lf 8781713147352444665944) (lf 1466531)) (node (lf 581699) (lf 9298023798844391161900) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 101163324604464) (lf 1990887) (lf 1990887))) (node (node (lf 1206988890263601156) (lf 3178857) (lf 936839987327270950) (lf 1206988890263601156)) (node (lf 130303739076749) (lf 8265006119719660945432) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472298791052) (lf 123157516910646) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 15906726091) (lf 1130538759688732742) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980732527781374738436) (lf 85766739353628) (lf 1099005860212703280) (lf 83418980732527781374738436)) (node (lf 134702591025317) (lf 105563585773596) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 882790748511567884) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896983) (lf 8560172032700990390284) (lf 7986896983) (lf 7986896983))) (node (node (lf 204823) (lf 92369178460184) (lf 1153040265016705092) (lf 204823)) (node (lf 94905178124558540946620442) (lf 9298113863140357341214) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 1130493676490096662) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 8707610881700160389140) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 7674593222366639472676) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 15033565280) (lf 1153055660595642472) (lf 8412526037914533249156)) (node (lf 47834058006599) (lf 810743597954924590) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 134148203610139) (lf 7852564517) (lf 7852564517))) (node (node (lf 11610988677) (lf 3375481) (lf 8707800042780114944038) (lf 11610988677)) (node (lf 91277957943850287122169870) (lf 9298167903037351002136) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 123158187999296) (lf 62128917192783) (lf 62128917192783)) (node (lf 110620845065368920025317422) (lf 1130531064315183192) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626117) (lf 1008913529518686238) (lf 9076680890955053170744) (lf 99516339626117)) (node (lf 30239992635415) (lf 138548935098396) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 140754333827084) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852597337) (lf 7969669057857863204878) (lf 7852597337) (lf 7852597337))) (node (node (lf 118759605084310) (lf 1008892088102420508) (lf 8781587036667273412678) (lf 118759605084310)) (node (lf 9224227824150015983770) (lf 819750800967778350) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 1071941933532561430) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 8707836061681529323540) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543626759) (lf 3490127) (lf 7969876235535350530084) (lf 1543626759)) (node (lf 8486322021408760414342) (lf 6346391613663047041048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028807) (lf 123156980039726) (lf 7047028807) (lf 7047028807)) (node (lf 7047274535) (lf 140754334187576) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 107212585435160) (lf 1107986671322202160) (lf 96217938911371)) (node (lf 1369155862660497452) (lf 810740302372831260) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 48933972254741) (lf 14362001486) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129454063665) (lf 140754334580840) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832446984211) (lf 13087653934) (lf 9076770962947600744504) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 9297933719155262193694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 1044920335231418382) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020088513050675347516) (lf 7969822180245194080270) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 846763051944411276) (lf 11275468872) (lf 9003074066341757288518) (lf 846763051944411276)) (node (lf 12685058221) (lf 105564391473216) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 1130517866685792292) (lf 6376054863) (lf 6376054863)) (node (lf 3309861) (lf 7969732112650693017622) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188989885655072772) (lf 3359067) (lf 9076734923155465437220) (lf 1188989885655072772)) (node (lf 15772000427) (lf 11275534360) (lf 15772000427) (lf 15772000427)) (node (lf 15906513099) (lf 8265105214304626065460) (lf 15906513099) (lf 15906513099)) (node (lf 15503777959) (lf 140750642962500) (lf 15503777959) (lf 15503777959))) (node (node (lf 82814444134824463330082835) (lf 878288798956634136) (lf 1107994367903711280) (lf 82814444134824463330082835)) (node (lf 29140480991253) (lf 7895990175650529263644) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 1135030259722092640) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566517) (lf 1108019659154571380) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985488019) (lf 123151745400899) (lf 8781541999571487998020) (lf 100615985488019)) (node (lf 106115288719541) (lf 8264961087021922041886) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311374647448) (lf 882790749048438804) (lf 119311374647448) (lf 119311374647448)) (node (lf 141304157438144) (lf 9076770939857856561166) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 6509813789) (lf 864786795630952494) (lf 1153049061915164752) (lf 6509813789)) (node (lf 12819292335) (lf 15033761888) (lf 12819292335) (lf 12819292335)) (node (lf 9445746397716005191888) (lf 891803996086911014) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522863) (lf 7305793441184017317910) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 9076770944255903072278) (lf 1335431)) (node (lf 10773132750418740527108) (lf 9664315464) (lf 9076870059731589120088) (lf 10773132750418740527108)) (node (lf 1630403) (lf 94565516771372) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 138001997414448) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743115) (lf 3342697) (lf 7969876236634862157862) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 1008889885857742872) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 52232238784583) (lf 12885491776) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941613) (lf 1044949473161969744) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 1008913529384468508) (lf 1108015258624950320) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 85769423798300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 1130517865075179532) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928259798) (lf 8707800028486463782924) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3825410069) (lf 864774701003046936) (lf 9076843027138708570180) (lf 3825410069)) (node (lf 1548443) (lf 1008893185466564638) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 137998776008726) (lf 2056415) (lf 2056415)) (node (lf 3490059) (lf 7969822183543728963604) (lf 3490059) (lf 3490059)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 882795691481890852) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 756690509505986584) (lf 9076897092324469669996) (lf 10847144907794593103878)) (node (lf 127008023044231) (lf 819750797209681966) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 17181925424) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750411) (lf 3539321) (lf 8707836071577133973542) (lf 25840603750411)) (node (lf 131403384938639) (lf 756691609286066204) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890756680) (lf 7516831816) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16040935598) (lf 1130537661385048152) (lf 16040935598) (lf 16040935598))) (node (node (lf 6641530511650192507012) (lf 100066832859171) (lf 8707755016679445807160) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 864783498035593246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 1130493675953225742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338862825560) (lf 7231862345302922264590) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 253979) (lf 783713206245113886) (lf 8560262136579375169606) (lf 253979)) (node (lf 4362575901) (lf 11678318638) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 140754333909014) (lf 16980386013) (lf 16980386013)) (node (lf 3522845) (lf 8707908119275567382548) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 7674737337554715590692) (lf 4764917767)) (node (lf 128105521160359) (lf 711652308840333336) (lf 128105521160359) (lf 128105521160359)) (node (lf 5973286981) (lf 8264961099116549947444) (lf 5973286981) (lf 5973286981)) (node (lf 7986798663) (lf 1130517868833275972) (lf 7986798663) (lf 7986798663))) (node (node (lf 783713206245908618) (lf 94568939913260) (lf 972885277557686320) (lf 783713206245908618)) (node (lf 3691421747) (lf 1008898685977493532) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 963886876006727764) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 1130537662727225452) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84023517438318590189256710) (lf 12214362166) (lf 9076843020541638803512) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 7822203200455068467230) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 1130534357884059662) (lf 5973385289) (lf 5973385289)) (node (lf 141304224719085) (lf 7674728318260832927758) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414155484147122316) (lf 11275468912) (lf 1153052359779008582) (lf 8117414155484147122316)) (node (lf 16980091053) (lf 11275206728) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 1130531060825522212) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 7674593214670058078230) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006739467) (lf 3539291) (lf 9076770951952484466724) (lf 1006739467)) (node (lf 1417261) (lf 94568200896536) (lf 1417261) (lf 1417261)) (node (lf 15906463885) (lf 12080513076) (lf 15906463885) (lf 15906463885)) (node (lf 13282160193960349040712) (lf 972886381565771846) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 783709901133471768) (lf 1062963868517138480) (lf 12013723795)) (node (lf 64325255864341) (lf 7822230220953321111580) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 16844718107) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576213) (lf 7969669056758351577100) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782210711) (lf 14227767363) (lf 7969930296323065118788) (lf 118209782210711)) (node (lf 106115288719513) (lf 864777995108745246) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 1130517865612050452) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 9003083042754686468110) (lf 3219847) (lf 3219847))) (node (node (lf 4362313753) (lf 95667176210478) (lf 1153051260938453072) (lf 4362313753)) (node (lf 4362575921) (lf 783720900679024684) (lf 4362575921) (lf 4362575921)) (node (lf 1153045214564909264) (lf 1130522264866586662) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309873) (lf 8707745990788493377558) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p34242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f1e0b785e10a794f1609785c70a054f0e2948440831718fc3404187831600740c353c184220104118471381f204fa386c7130c1e1c329dfc023014a49ba3f5c8af0fd54ef637b86fb19594eee3b785fe8fdb234493d88330fd94ee613782b6a76f193411c53b589e216b2463c2b7118e23243f853b38d2a1aea9d8c6e70e154ebe324870a84b30fe41fd8258a75b0fdc1a953ab81f206129d4c60b0c1a1aea9d3c825113d08861068035051608829d2c6e725414e8e07c8144a74303e404180288e4f1b9c38747238e46185c393539fa1fe440436290fca7331aac3b65343872e4d0c4624127824e4e629cec2130cea0962300c3f325b517fe30085910bfd208e1cb88331045203e45d880ea7371c6c54753998b8e49329cbc60b0d754e56390871f06a214ea0eec1c303b94e4e2ef85f8a1a7020c06d50d1a1a2434a9c8c21504ea00a29c7d35700f14d6e02a935aa71b199435c538b866609029c4c3f308114e1e15286bca70b007c31253838cc610e29c0c6710d7910e620b8438a6ff4dfc39c873722ad4dfe8b4873d24454df633786b8a6f7105c030843aa6f30b9c1db51518e5e1cb48a85377873e0ec414c5375842619c431250ad80a601548565373841e065c19d807126e309049b7c6bf0f1d4db60808521099d4dae2299354a6d30e7c2d65367833a264a9b2c6710d714d8e15280e0940f4d8c50586f5140d4d8e37b86fb145d4d8603a87d18fa24d7e46187908ffb22d43fe535d8cfe08fc35f88968ff323043fc5355a68e4d5403a485ba66e216a9adc41708724d6603a9357907e4d56460878ea6a71cac71e53518e563ac29a7c27305814d3626e934b9196219645d8864a4b71d2c92d53498c4a1d3c37685aca68f105c10787db107e090438d843aa68b1994341534391a620629a0c3e7080522e646587430f0f1e1c45c533f8e3646ea99ec3c10ead4cee20a8428a6731f3c99bc8c1107d4cd62cc85ab09254cce1998bca961b08341104ac9961a2b240fc8a468eaf1d2c3ab5331932e0dcc4ea532f932a07d44cf532d85821af23aac74b0ea9359e0ce81971acd4cae3a583c70ead4ca633286808dd31d3c3745327882a18b422c8428a64b1e9c3e946e98dd216b2991c2fb0c5e00e411153218e0a1d92932c0f9028144661fc92648dff1c0c37f862483db07140f647678b5e156c2f344138b921d9a0a4c74d0eca1d9c37386430c49050e0a180150291104620983990821009e2668027003a14f429d867308891dfe007877f0ef9435e035841f0a6e19cc22450d3a212434c39a9118a1a3435c8688733221d435e39e873121ad4c7e320825d0d094c76109834904be095a98dc62f04414c6620f92f8a62f14a4223531586a24bfa989c41f0cd2111a988c04702894c3e02384fd02894c360118184a61703e40c44815914e205297ec41f25f94c2620e8211009200a2983c4c70b594c1646187b2914b230445253039abe35742d6483b910220ea980c8c30fa14bfe3738724a5fb14ac22152fb8cd24bc297cc52b088d4bde07d83b6a5eb03e43ecc045063a05123c2c7850fb1023e0e4808ea5e7107c22152f1883e1112977c66f25db19dc16152e9883e4ba2975c6950d714ba633b8444a5cf084c12c47bd8b821ef2972c3dd03b5214642888d311054b8e09c812700514b86091813300514b7e1138298a5bb187438552db84e60b1a0edc5c703b54b662e18500a5af107c22452d5883e4b4e33b8448a587070c96152d1842619dc12c52cf87a6103a966c8390f4f22d43d352c183864b02965c8d310a11ed645387b4914722d445148098dce1c223c6c78d10114b263a68766a58f230c41b486d8cee095a42ac8d310d91e263c488548fd323243f44873911a21ca962c873111a204295ac1c325694b0e2e592c187a6077295fc83b11021f5a95ec5c909314aee1e89292a49f172c92752b58b9a4ad295cc8371186226295bc1c50392036a95ac3e103b94ace37b83c70eb14ac634a86aca55f201445d88caa55b19b435c52ab84e60b0a954c6670d014a9e31e870b0c2e1a02345c60b0e411a26344860b0d154a9630b861d0d714a8e305860d0d714a863368720915b1e244565279879249e294fc26717c14a761e88408a5130f14944529b8712102294cc38524a14a5e05a81dca52b085410b83b6a52709cc14f52918fb6230441a528f88e616b2946c39d05854a2e3a683df0d561da2934c74b24d14a263a585b90dee1d62943c3e524d91eee46487baa50b49cc2015283844a0f5c14c52819052200e4648802a4ff108421185ac9153152c26284e08dc322a4370527d80d6111293dc6a5052149e62dc86a50eb549de173827307ae0eda93ac74b06de1bdc201875724e74964414527187b204b4926526f83ba07641ec8144a4db0b7c19f526b870206da934c5b90eb1499e09a81b8a4cb07140b681eca4c718f434052618c9210ca360c7cf0d7f23043ed40e18d7e185436040df81be006c070488f89822892418c78d10611fde3c687f68ef71dec44786088fe722bc3f947ef91a61fba92fc0f9005107be0e281eea4bb131c281525b8dba1d6c454c8a924b3232446347c191a61f0292bc39b06a949562bf84aca4a70e0c928c3cf0811493e0e180b90f7b0f740ee478b8f161ef20edc1c3025e076a926c1c303b5492e16886b10dbd1a7634e83b10b59) (ReplayFast.packedGroup 6 0x1ebc421545f8b8e0762a2ec5a30b3a14e2a2dc23f05b21fe63fc87daa8b31a1c307871ea8af0fc41a9839b0811515646087b6a88713dc27c944320a9514ea0693fd00f7083c03d54518d1e1a9aa27c0f302c151363349318a897186430d8028868b0d141db5449854a0372a23c41706764f7c38e93fda7fa2112a22c48d08fa16b29aac52f0b594c5e20f8667262d1a3683793550d19510e31a9074a8834d5c03c543f80aa50329aac62726aa50f63348680a6ab180c82f805526aa4fdaa1dd2eb20e54fde3138680a6ab19ac333903720ee4fdca109354a873069403c543383360144a1948919186224430454378426095aa1ac63f0d0d50ce019854128572354039542989fa0c643875419833a3e3a346d06f25f61a329c5c20f00a601ee330938a80f301e4000807aa8270d2c12b540f882a00cc215531d8a1614447ea86b383524c2a346d06f0d661a32429c09101dd1c9e20e931c8d67417c02a940f20a250a481b820f0cc650ac38e823f06561acca1093f70cce504c39346b38cc6083c02a942b047e0a9420b807526b61e443cc878f118620944608891108e4d1c83b86672832187437186090d66214aa15c055082e1f943ed88251182211c3c7843b00f201d42ac942120d950a631d941b8cd6097c341540f80aa105ca0e906d284201d43c887990f2e1e3c46188251102230444888470fc6374c81b820f0cc64e0c38e823f268e0cac83b866728321b8c30486b3282641ca9afc63b0d01374e31d942e8d1b41bc97d868c8e4f41cc155904289af1054019842b0a82135c393907506323e3a46ad35f106d205e01985408e4f00cc215854109a241d431e87268d43107c28584468d23083c330833b04811a36838906f20be105c02a940f284201d43cc8797104a220442387e30d220cac38e90370d1a41441a5834920ee4f7c7ea468da0de0154a1080750f2e22043f1869106561c7481b866b0d1a196c83980e1048a4a8c341468d80aa41bca1080750f32209442384171ba63f549ef81990f2e22043f1869106561c7481b87ff102e1e444618837112210ec285907720de19ac109832b082e1a3412a82a52086509c83a840106ea0b6416a86a111a91a3683b906f0cd60cac20b824520861a34a0d9075284f1b9c38f541b91aa10041ba48d58df60bfc378842b1f1e182482a942d11aa18fc98ec0470865374e02a942100ea1e5c44087e30d220cac38e9037285241dc39794328d1b1a3434788538d7a41ca38ec20f0cc60902348c055284201d43cc8825108e105c3488fd527be41dca0d90370cc650aa348c78f1182509c82881ad0d221c7481b86938cd64c72348c79711021f8c3cc8825108e1e44461877d1122105c6e98667285214b481b87250312083c33193830dc6008c0788609087608fc821800f0d1e1a4434985d7054a0aa47a084ad01ba214c07788c901221e6e3cd8080a84f509c83b865f268e1cbc81b9433a0ea50c631e942f8cd61a02a16c4d109ee10ac82a541b8cd6506ca16865b254a41caa16c4172857502421d542986a2509e2968722a84300ac019802f28411c7683b8663041e105c3c887990f2e230c41288811122211c3f1843b048208fc38e82a50c121a343479073284b1994361542380f201d40c9802b006650867c7905509ee505e20e863f08654dc6107819906624dc403c540fa0be0154838906d283a4144a079037042619ac12f931d04ae3f541a5819b20ee01e49ab940ca81f41b482f8055082e198c9fb9417283a41441a6866700aa0694a078078a83f0aa411f541d80aa105c0d387350e7601e483b90750f321e5c333863d0dce209444088470fc6506481b941b06a23f54288843b0cb641cc341824501c1506e20b87252542142c839865b0875506620b820f0cc6090421d832b0a161c92a0bcfd50a22066c9c7d38f0875505615280e2a81f198c10784170f221e643cb88c3104a220444888470fc610ec11f850b054a503a9fbd05f20da015483b940d107e23043c793f6a827198c107841725421c8c30e850b0d7610ec1529411908a4ff411f540f8e4a187437186bd0c121a3c83953d7854a129c9eb9072a81b105c32f850f08754f3e20b820f1faa1f6c41f93cf27ca10ec195940ba0ee50262858722a80f0044010864909ea10caa02c83f033223043c78076a80713dc0a05401a58e21029ffc4f9063205129fec8810fc54fee2ce8490a7f3083c3318455082e3d040d280790f321e5c4128881108e1f8c21c843b047e129c28782a520e641dc9ebc66d0e52149e30e86c28a43149c29085ac80134cdc44b400780d240dc035905f0cc6018c7a080030002001c00482a927ae08fc0f087e5104a211c21d850b0a1e061c1a69076a7ef069403c53f5855608fa9f9c6ad0c3a1c222a0c4150c6a1354215453f8a7e166c2a053f180da4ba29f7c56d27db131c29e53eb8dce192431253e989ae10aa9f3c04f1e81498620e9260a7cb0cec9ec53e3806200b478353e18336144454e53df8cbe145c21d435b91021e5a1acc35907460d6a9eec05703c6057a9edc63d0d0d4c8e1069322a7b3083c9e753d7841e0aa411f80c727ab1f7c3d7c8b50f5d4f4e00a801103054f46107823f26de01da9e7c65700ba0902220c41f08814f360b087e12797229c3dc432980ce1112192c32907360c929e4c5bb0bba17e2436c06d10d9)) (q (ReplayFast.packedGroup 6 0x375682f8055000e115c32a84171baa142c21d81a30f653c1e02a800708ae195420b818f0f6610ec285906f0f321e5c3c788251102230444f87e324ca40dc38e832b1e0e41440d693ce9e0f01ec7835265800e195420b843b0a16499482881ad1faa145c83b927d8cea0d2c6ebcdd725fe19fc3159074a4cb001c32a84170876142c6ea50718e6641da837c18f000e115c03c4dd7800e1b4c366943b20e1375600387390e6641d483b86e7148f19d438f4117800e19ec13381171faa01a45238a8d883e19dc97c4a47800e19ec13681171faa099c82f84d780aa001c22b8655082e0d240d680690426375426b8a470a1610ec41f88c10f1e06747c780f900ea00ac0199055083a13dc014857b24ca16f49df4a47835a062407c941889af015400384570caa105c1a481ad00d2375c6ea87b3151a10ec285871b09ae15e42bb8189030e41dc2dd81010bbe19d497f85ad0a0e11f45234117832e045a3dcc799274e19fa08bc0070cf609b4133811706561ee48374c5da74e1e623dcc051000e105c32a84570f664f7ca05843a89af06bc26b85768f67001c22b944089af001c22b841709a213dca219055006650ac215411780a249f47c7802f01e6045c82f841f00da19dc223850b02c21ee4453879500e1045e93e8f8f01e600bc0288007082e195422b84d700ee0e1c1c483810f221e643c78c8318ba230c41288c10f66211c3db93df0876057483b850b03ea19d497f81170df641d293ec1af09ae41be9f8905e89af0144003841708ae2a341a5907728824f7a003d06f09ae19a420f800724f911169b78070800f5084222906f09ae001c19d907728ea41b422f9422a6ab14d49aa542189ae001c83794790c7e415422f906d28423f54a26c06b28995086837904328f218fc82a8033088a014c10784d72842019c7a082a9047a1f6c460878f28f7065c03844ed89da16b2a10c00720de51e431f905508be41b42228053041e135c98b90770cc25084120527da4fa3f52a3cd06f287a135aa10c19720de50843ed88c10f1e11140298070a8eb51d48374445a0de135c334841f088a40daa3bc5c30a0551d626b8669083e4f0aa39c66928b7107c222c06d0889228646188a089af417c00384d728b51eae46087aaa8e30a24318945089af410c003906f00aa113ca10905527ae3e3c26b864f0cd6199481b9073041e0aac11f87db11821e3ca37c19d00e14f3602a819301e64f3226bc4d720dd51b63fc82d6a8d70a9416b54698046038a9e6c33b0a2e4f3438e545b88aa41b2a16c20f28b5507627a8576a7af18fc3934819801a057226bc4d7000d1c9e27b87268d1b234c40c839689af113c0c59054800f41bc346800727ae019c7a0806b1faa01b481b804d0042410ca0e906d03360bfc03c833b0f221e5c83b88c3110220dc3f1941f0c06135ca11d38f20a95076821866928461e5c44087e3283e19849e19076a7af01ac036804d00ce3d0481b90511faa066419882ff20854e3e334818a85ff083c154807926de08f2003d06f0d1a0bfc9eb903720be198ca0e938f2086018c7a0804d283e1f6c460878f00ea5084003906ca83f083ca0f538f9faa065c9eb8fd520be40dc3318417009a50b48368511271d5186460878f00f150ce05c8140a85b508402680770f321e5c4128881108e1f8c0268fd520be105c9eb90370cc610ec037941d0e3a056c4d080d114bd50760c7905f05fe0134a0e81ad02e605c40d4906d1f1e00bc0398799104a211ca068f06a83b417c9eb903705fe01347ea941d20be198c20b906d0a2210ec41f88c10f1e063c03c541d831e508403b8fd50cc6105c3cc8797104a220442387e327be10ec83b850b0cce507438e832b0e4a183c343541d9faa105c3cc8825108e4f7c83b86630876142c1c08722a7af0bfc543c25f0d112a0e83b890586961c8a292c51128c10bfe82f852505fe41b4a0e905085ff414402682ff00d2018c81b8f412842068c331946885ff5084828804d1faa241417f9036920b0664a1942ffa0a23f540cc9421082e0134008801d00ca3d040f180730f221e4c17f88c3116a20dc3e589050282072c103840120852416a21942c8efb196c253843885ff105c02687910f321e3c461882511821df442387b727be41dc7c780f300ca3d04335804d120a0bfc00793db0dce092412387251506142c05f815e8a4b417c026852500d2018c0b98171206e41447a0946b20da2a1c83b8663041e063c03c87990f2e209444088470fc64e0c9eb823ea8d7198c0c7942128d34f441549042a8c3105ca3054679faa3d040f18dd5208603b420089bb13aa0fd40f44525a0a2417ca338524a86701dc9b794688a4b3f54026946b206e19ac292906d0d0e18fc31e9055286641d2292c04d1faa51ac81b866b031e105ca1080730f32209442393df20ee1a1c3078524a8d7198c9b845259faa37540328f4103c61c7c29281eb1681519ea3381b6a8c3198ca309468a8cf01348288fd5031e508403b879711021f8ca34903700ca3d0420b8799104a211c9ef90771baa519c076852503c607ac4e2546986621c72a33c2490e45514e37387208a13084c43645058a0a164c2844a8780c2514a17fcf8f20a241d419282ff150d519633392fe9e0f1c8c83b4a479f1e3c1c6ea81cd148e07642e385c10af5518e20e8432a8c34ff421d47af8192) (ReplayFast.packedGroup 6 0x1e063ce8080801f1e0400747798ef2003a3c1c783001d4b463af864327e54a7630e86aca517198c03084a3087149f60e1945ea4ef19bc220477d80b61df2934c56b27911c76030871ca4cb1154a1f4329883e0ca283bc211276d08863198220a0eb108c9b6507380c24e0a209c74d082541c61f9929ca0df01ac97e47bd80d64c623b2c66b263d09f60e187bc8207071c0814215842a09f212ac21304a9075e0e181d683b3070c0ec41df8386077a11cc211047108de1088236846708441194235842208d23b1c74d0ec90bce3a68762842f085c17944cf8846133a118c211046107ae0e281ea83e307140f841e9838a07a23b4c74d0ed141b61e692688d2701a4349505f80da4b4282ac5c925153f561d583a506a921f615f80e085470594014429d853a0e7415147978b1e0e5c7ea887c88bb11743cb50518ce64bc2821c66f25e140de1fb92769fab22344104f8f84fe024a7a0c2f50289375e0f18a548fcb20943f24a838cda1c7a47dc20f05561b349ae489f81160372214c03b082e10a43ee48378076105c44c8429918620dc2144259842609640f44009801219fa436c5cb277d218e1098a828fb719cc9e147b7910a1ece46488628f2f105431693e88887105c22146e98dd216b408084ce8a4f01b496a44fb81fa16b2224c5270e3d111e27d93b48867083c159823e885710542154241841e090212bc20f0efa0acca0841178cda4eca003d043022e095c21984490f2e3f54003850b088e417c29b889e8f2f001c285844720be21b481b93a708d2066c03c80070cae083c3cb88810fc64f6411f93e506560aac83b90730e6e4e9483a44498866045c12b80070cf6099c003889f0a16111c82f84490cee001c39b945320e9112647d8006888f001c23484170caa015421d81a50f65095e003811708d2111c21987b7274e11247ea806b17b640dc12b87db11821e3c3298f8f0d660d3444f4bdb84264d1a224d3a7000e11a40cd886d206e095ca3087da84af001c32b841f1e82095c224486d800e084c43688fb8696227e39890768f6f111c20f80070cf6099c03692d28ca700bc0d08076888f001c08b84690cf6417c32a80550866111c81b8267041e2f6c288850f1faa41dc1a686531f1e00bc0d080770f321e5c4128881113e1f8c11f82ab20e619b46eb4653800e11a45ed850f20ee14447ea834d088e40dc02a931d00c64fe2223c055000e195423484471f1e00bc0d080770f661e64a06882520ee227c93e4447800e11a422393e11faa01a41a4930a888f01540038655082e11a40c781a90f663f54221c511087510ce00381170e7a414212bc6770cde40dc8398253841e4fd208bc25320da045c003825708c2415447d84430a1614a429590771faa065c9d3841f08663e3c01780f3000e194c9b98071206e1e3c109886d11820cac3db81608867001c27b8047086619249e7444391f6001c12b846120aa41b48378f8f033a41b412b800708c2415447d906f1f1e00bc08b8253274e107c2238fd500d6110a223c41f00e21e5c44087e31e82111c32786730cee41dc9b990369e83001c0368067206e3c1c7a0506f89ee06bc2bb48fb800e094c836905120de001c12b846120aa094c8369051083e001c47d84470ce641c247dc007280e1ce483a425784a641b408b800711f63e3c017926520a24e9c12b850b0a5214ac83b8fd5032603cc03b87970f1e220446089410fc61edc9f28161206e0cac4364257a0da045c12988fb1f1e4994828819d04ad4e9e02993a7042640da12bd06d022e29bc129906d022e001c0d68fd500a201e43cb88810fc6095c83b93e513ae40dc0768677107d095e3398257206e084c1a5886ca4cb41b4003906f033e49947ea8079282641dc339940b107e4f9aa09c733000d502e3398257206e084c1a8886ca4cb001c838819f005e014403b841f0ce6095c81b806d089123ee129906d022e23ec82892650a563f540cb81af14dd499683688fb20a206bc129800724ca065c7ea806b01f206241a690770aee13e49e7c72b20e9095e00386570f2e22043f1883f04ad4e9e0298051206e3f549a3c34910d9499683688fb20a206bc08b8a6e9e0f195ca0f48fb84a641b4003906f1e0e094c20f906d022e499403580f92756068c47d899701de03b4066803f00514be604385aca4cb094c8368117000e1ccc83b8673107e519a783c25320da045c00381ab1faa519c783883f20df14a48384f0780a2193c33b9371206d20fe03392d6872318b432886cd0cfd094e129906c84af507c7a04253a0be015400384570caa105c08b8f0704a640dc12b90510722142c21d8845107e1ecc44088c10fc61e3c38e832b071e065c7ea852d20ee1cac83a83191f1e375601780748723094c81b905f1baa5064129903720be3c1c02a800708ae15dc27b839120aa00cc03a4dd5800e115c03c839180aa001c22b86550f2e1e3c44088c10fc64d1c38e839120ed135e373864928510e46195872284af417c7838117000e115c0d18a6e84a7417c7838055000e115c32a8417022e084c6ea905109ae142c21d884511021ffc8378fd500d20d2412b839104a619c41fe82a520e61b3416c506f800e417c32a841708ae015426b850b0876065c3d94a838cea504a26bcdd520a2417c54184d71fa92a0e0cb8dd520a2417c02a800708ae105c3d993df1505))) (q (q (ReplayFast.packedGroup 6 0x51baa5bd23b24f6476432d8055223e53048d394b721920aac93c823f23fa1f8c1ad8485299f01d40168f2ca96f53048d3923b24f6476432d805501963b9c771806528e6422ca678031296e47f2a39c04928e5533e2428f2d223e422c01880750f224c0414e82852922087c5d7863704be48fc8b182fb1f92532e0239372a98348ec93d91d900aa447c01980750f221e3c96386bf04a643243b294bb2115527e8b1923f04be4f6aa24c46508b6512490d547981f240b2a39c25d28f11a86350816084a71974129527ba966032e88f923b1efa0ab4a60916324f61afc3d594c521921a4c81680cb094e51ca93dd4c122c6531c88f804f24761e3c3d1807500e2532c796807f293e3f24a50819323b240b432d84a70d2649ec864549fa9963cb4a6691a7089e527aa66d4c7008e530c8458285012d532ea4d91d929423f24a6691a727ae532c90d54cda936527e8ec845f24365134a4f54c7805600c4017908b1f92530e1308641062a08daa60d11f2476530479694c3006600bc8d38fc927ae486c0d394c70f1e01e4a65c4652909531e35f9337298a531c8649473a8e64762a61d11f2476013ca6187910f1e4c0435f94c5219219ac3b2908b2993498ca5e923ea98f526c3be54c58cba229aa5ec2fd2979530688f923b055a013c016807f29861e3c3d594c10191530e03a8071034e06640cf921b205a3f24a2693d723b2113c8d354c1a23e013c91d84a72982476481692fb033201b403890c90f1e197435f88a6a983129c8ec94bf80d64beaa54c65d005a52a2a5ec637044552ee31c933aa973196c01694b789424d6aa5ac2e706ad52ce33483288fab1f5408d54b1834a486a5e5c23b22c640b41ac8331179552be0158031046a422aa56c63f234d52ae32e805329530acca53c075294b4dbc11f54a38cd21a1aa50c193034240b4a26921aa93f065c816549d8332064c8b183151f91526e229844f2905526636b84510cfd525e2959276a92b07345204009801210e295cd33b257219faa49c40105b5524601a82851619523e02e8331048152363258236a4bb04d492e548b82d2040aa14d4292435206698088990cfd015e02b87ab28aa206406354898b3617e2a43c1cd1361521624291fca90747f4a40c485234d51fe31c8b0d257e10aaa3ec6d723f951e6335864128eb50dc12a8237206e08d2a38c64d046d05360a68778a8cf0b344cc546187a210241d2829e801f1e9c007545f8c9a08d2a29c73922c551269eb91a68fab1ed43ea54478bea4902a21c739247d50fe09683d90b964932a1dc73d243550ae36b911e9e8300f4215822309a23d02a14c737247d0bde3c8878f26021afc1118b0d047e09041e182f704de0fac3cf849b901a0cfa24ac4950b2a126a93cc66300c20aac2509278a847198c03086bf289208faa10c65508a2210e21c88432833217c25d4a97857e19c497344f3857e2a5a276c4f309d90656079819502b9110e02f8442a62b19d498a541386fe1022a08c3f108151ebe02d877d055a1ebaa06c2e7063d502e13d86248d6f0ab435b54018ec21c32042c0850429032e02b80caa59b0fd420740378c6201fc01b8289012e4b3499d40cb83c6032a9ffc5cb279d4ff63d580c6a7f318ec341479783a2074c3cb53f58b7e0bca9f9c39d03b94c2e02c930aa7d705543bf53e98b7a12429f3c69511294f860948102a7bf18d421553d982a210ea9eac62d11914f462ce85fca4f70aa493d53cf87a649329e4c3f503d14f0e3339458a77f199ca1353b7940a0dbc50a53b585da040a9d3c5cb03b14c9e01b8655264e4e96a00843aa72b16742fc483990be20e29c1c5df03d54dce27e9260a6db11cc047536b9b9e37442d6535da58e10aa54ec5510ace2a729a3c65508714c8632b823ea63f18b433f485b8cde4b5a25ec85b09794c769fe871ca4f349e4839531b8dae1b548415319813a00a2985d28b0cc60aa493c52fda5464ca2969d2a515054ace2ef81eea52f199497552878b82076293dc0c927aa08fa93cc8470fca08fa54bc67104a9293654b8a6303ea293205fc0bf0efd49be330936a8dd349fc37451518cea4e52783c05126e523ee02993d091a7070c93748c98cae23ea12cc1c504b11126336844884af196c12b48c388aa4f82292c0610a491a763a8869c91830f2c93d48bb835e4ffa45ac04f1e0d22be3649470914f014ca0f4895883a4faa449c061288d223620b93de91171cac8a84881841a4c6a43fc74d264121ee2e592968ebb1d2c3ae421f841a087a111c20d044507560de81d4884f1054213442d882a10b243cc361250d07960df81e48487083c121423d841e08f221dc417087508fe107823e90ef1d2c93c48338e964aca3acc74b0eb110f620b843c8eb71d2c3ad408190660202409c83310251efe41987be8f3b22343ce4869911a222a42bc88d10d1209644688568f3320943cc478391021e0a422c88110891e064578780909f22bc42740f7917603da426c8bb1099201645d88049037232440d479f91921e7a3cdc8c90f352076469881c9017234c40547cd914e1f3242fc8b510bd1f2e45a87ca8f4b230c3d2477991821de2304c8950c11208644986088b1f21fc2c7481f90f6163a40ec8770b1d206e43c858e872f20841cb47b1903a0e5a3d0c81f072d1e7e40d839681ef1ec407b40818f4202023cec79f0101) (ReplayFast.packedGroup 6 0x9640cb81e3003a29d409f82d30396081a6ebc8c31efa013c03a8791258e058c8168319247648fc3158045046e19348d3842b09a2375c0a2523ba47e18ac17a923b0f224c04a4e822328a5527691f803128a7422c18a9452a47701d403c8031293a422a461c0cb0ce248ea18cd02d02c63df40279479211600c431788c305ea0c6411191630fae06641ad807091873df488f816328f2422ca588dd7205a051412c84f900da486c8ec853f118552c601f80471e5a469ca3984610fae0d6ca0c5479808a192c18e82369baf007412cd02d02c6032c3388f7d04b2065c6eb483790de14620b1c0cb0ce220dc88f8f7d02c6486ca5891a7296e00c4016908b1e5a096c8b1848528fa51e2a5bc4570caa3df49ad84a323fa49042fa84c3090a039aa58c4571efa013c01994ad8c5a527e03a8791258e4cea0b1c65508ae3df402781630f221e3c96393370876527c8d380330c5a152c215549f88ae19547be804f223e058c3c793370872128c8fe879126021cf48b1825b2907422ca399481890a3cb2a3cc04f288e422c024864d28c613d4a21416380ea01e401881a702c6422aa39c62f2921516e1f89298a8774b5c295943aa88f195422b80310c5e210a342c44f295a1a1291dc457106f516c8ec4819806601da3eac0cb0e7a486c35e84f902bf1874306870e819748ec065922d02be3cb43ea88372116447c31786510d9a2064a485419805a013c03a4837a476032c916949f288e486c41b835b113a5062a23c8370f1e1afc91d94472192014c129911ea88f51cc41b835b113a1f5491d80cb245a194498f867f234e189c315873d009248fc8b1831704b608da5edc25b17b520de41b902d0faa511c026805300aa432403c91d9151a52c2a23c7d502be533aa14c02d00e920de3ea815f1e5a00b4028889b06b622743c786bf106e422c02887d52476032c91686512852486ca39867f263e189c315873d234e48fc8b18049062e08dc12d911f04a64322a14c35b113a20dc84580cb245a48eca4f94198faa48ec065922d0ca219fc98f86270c56469c91f84f5114b0124a31489b832e01da421c7b900e920de065922d0c5e01443ea815f1e5a00b403a87912602524488f47d5906e1f548164837819648b422b91d908d241bc90d47d582be3cb4016805128f6032c9168461234e11a490d845723b2119c8fe8ee71dc61e3c35f87d5106e120423a86b68fab032c916923b00da019c3ea4837819648b422b92f323b11f56864889b1ef91ade291851f0b59057e065922d02be119c230948285271f54111415fa476032c916865102be422c3178293223e1b3433f889d0c0b0d6c03c4293906e47640d28197243641bc816415f8526057c7be804f00ea057c7be923b019648b4328878f06b6229444e911f0d9a4c7c33f91a70c0a1adc24284a523f9057e41b91d900ce057c88f884300a65062421d23b1f92067403c878f0d7e094ca0c416384b6458a0afc04104220a4c41b91d9083e48ec065922d0ca250a47be808300ce00a407c902d00a201d41ad889d02be03948fe86cb263e19fc8d3862b108648fa0afc041106e476420f821128523df40338083005203e48168051052601d43c794550d7e03c4065922d21a60374a2381e1054a142c0af932102c60664864832b22c6096c284544780ce037496b82a50cee511aa14c0410526447c027923b019648b432886cd055a01d43c9835b0ffa227416b931f0cfe09fc8d3862b20ee0c7491f489b85664c82149c0cb245a48ec01991a7090a47f4365889b1452226c41b91d90066469c24291fd247612947be808300ce03741529429005e3f2401991a70062422c41b91d90c9a12148fe923b094a3df40418067261203ec44d80dd21a60fec065922d0d9600ac3288ee71dc619fc315923f09fa0c74386823907be0a4c1db54298002032c91688970d7e4c84a0cd2e92191226e91d80cb245a20dc8ec8033234e00c4845848523fa1b2c0178fc900561944421923f0c56226c33f84a5113a3df41ad808300ce01e4984819728f1226e065922d005600c48458033234e00bc7e48843247e18ac91d86510d9619fca0c889a9087193418e80b1047120de91d80cb245a194402a883710864d6ca1491fd0d965082421c4a709423df407291fc906f48ec065922d0ca2210c021803f234e3f243169473106e19faa39c0cb245a527c91d5447a6424322421d23b019648b432888431efa129c9ad923b1efa129c065922d285247f43658a289087210c8fe942900aa032c916884323fa511c7e4819d00ee1e4496394d32901511e91d80cb245a194402a94730876142c42191fd010652dca68921b09f24dcc8d394d3107a1e6403b818f288e15d2a69c62d2675534602a923b019648b432881a5088601dc816878f06b6018c07c889d284643241098029223e1074366931f234d52de42194b6a9831cdc90d54b7819648b491f862b23fa52dc44c92c726765202a5bc0cb245a48fc315923b0ca219fca4fc6cd223d51ce42191fd00aa211c3cc8075285300cca40527b89fa50a2421c0552476032c91686510d96128442140098ca21b2c25080088197032c88f923b1dce3b8c93d91d900aa52dca4d8455089e3cb490d91a7005a4f5c7e494c10f221e3c98086bf04a64324335806528e6422c1429491043e18dc17d949ea9834f5c7e48f2d005a)) (q (ReplayFast.packedGroup 6 0x23ea18dd479288508c611883198346458a118c231062a0a52118c18f032e40b41188295833a3f22118c0f70422003402280f9063608dc118861100524e44041829e81ef0034031902d032e0034031806723b20d3c916845701ee032c02b90c90cc640b4029829523fa127418a8fc9005e01dc3c786bf047e03cc38e83eb08ae014c18a8fc9005e01dc3c7933720e6127c3c89305062e48fc17a811b09a60c6224ec00d00ce47641a7922d08ae004406580572192014c11b86270c9a192c8d3923f00662f0c03b87910df64d7218cc4570cc6105c029820f001a02f406586af1dc23b9417a8315062e3f2491f802f0c5601dc3c8878f06b64c143bf86bf266e227408d823f20e6526426c8271093a0adc3fb858e852b003403391d9069e48b422b80cb00ae43243318063205a014c14a87e30e3a01e43c793370876056c4eb80d116810bfe963803329a50a561ad829500ed03de065800d00ae2f2c864405780ca13ca006c319001a3df402780f7234e00cc03a878f0d7e1bac02b90c905fe422c02294c314d90bfe07b91a7006600347be804f00ea1e4496383190dd6265c0d7921b0a821f9c0d4902d031e0d7c980810500ae43247708ee5161a088c1e1911f05020bfc19b83390d1a20041834997801a3df402780f7234e00cc03a878f0d7e015c8648997063200347be804f01ee469c01980750f224c0496386eb00ae432430186630cae476491680c12116447ca488f2d007e0ae400e92fa8633458c0068f7d009e03dc8d3803300ea1e3c35f80572192447c15488b5063248b2538c3d308111f9e0068f7d009e03dc8d3803300ea1e3c35f80572192180c4cb400d819603dc8d38461245a199422791d90882142c22f921b289a40b402b90c91efa013c3f3878f0f5651540cb81e327ba003406382a9223d1f9e07b91a7089e476422f921b08c248b4a26902d00663df4286c04f28f503de375805721923df40278ee11dca03dc796850d24364f5c9168a71211600c43f3807508ce52123f3c62f0062195c02787910f1e4c0435f8881044622d4990824105be0f0c15782b10d1a1f9c1484a718dd6011c286921b09ee1934a31450d81ee3cb43758a71245a12148fe94490a1929c6234850da872015c8648f7d0f1e1afc2868a6da45a22d488f450d81960b9631f932881ef1bac02380f7245a4dcc91f94c101ee48b4375804726e648fc31580572192195c7be807f09ee518c326908b0a1a1f74172450d805a1e949808095297a088c0e5916305ea06bc0a142e5914e447a07bc6eb27ae486c53691d908aa015c8648663082e3df403f802d020a083c0278ee11dca50643c8878f0f4a1dfc35f9337012e025411f871d088610ec1e482af05620b9428680f70f6129b637593d72436032c7be807f005a013c97d806b205a03840cd82a500e2447c3c8878f0f4a1afca66831922c529a60208234817f1e3ca2a86bf0f22083ca47833101e6181c11e80bf0329265ea0f911e91f30bec10f46eb8dd6447a18cc05721923df40278319047d1bae7e486eb22c6067c02b90c9005e3df402782a911f201c4916878f0d7e507c18cc23d0cc60cc418c91d88dd73f24375922d11f2447a452c64d114923f6962851c91f3015c864802f1efa013c06588b50fc60d6c03880750326068422b902d2436525c8ec46eb805e015c8648f7d009e032c33286eb29424764331911f283e1f8c1ad80751187113c0c591a68dd71bac845802f1efa013c15e923f0c7a4ca406546eb84c20d3e320934501950c66a5f902c857b18dc18080c380e21f4411140c1808a530a02bc057245a030454391628183068c02b922d0182422c7be80cb0ce2030a15cc6391e8109662f081ee8183015c91680c10195085e12e823682c71bac10b40c38062013c038879126025322060c64104ba4d1202bcf7d223e032c3388ee71dc6058c46180c1031e01e43c8878f0f2a4b1c40a825904aa50dc15282bd05720cac06188f90632469c316842b09a2015c8168dd7069e458c1db840106ea0bd437d9241280248fa02bc1e300ad0c6606586711186063c03c879126023b9c7718319290523e60b1911f23fa03b436b89de8633193402494748187032c3388ee71dc600ac01880332116469c32694af018608da12cc8c31efa03040c780790f1e4cdc027806d23b2195421c84a323fa096414ac033005a52048d3425980da476432a88c30182063c03c878f266e01a4816844324361e4496394b729a6469a061c255206e50da060c163019619c47738ee306323f2412c908b018201a46eb8255286e458c15e82b9069e067c1db911f132e039c2008041052a29b41e782308183230c7be804f06323f2401780750f22058c065902d032603cc47c88fd0efe29c406080c314aa29a415e81e884b3230c7be804f223e0c647e4802f00ea1e449808163019619c43179323044622048b182f51bae40b40c98a75059e29a41c7824f04b1375e0348349286d0c664618163223e3df40658671009e3b9c771831900d203e412a9437057a0ae41a4834f076e458c18d908b006218bca5880750f224b1c9808f41297a088c8d3923f05ea4c3a18dc045063608c41ee87128633230c0b18f7d009e40b418c923b1bae00ac0188033211651c48d34dd79efa013c88f8163118640b418c923b00ea1e443c993010f96375c84594b11102) (q (ReplayFast.packedGroup 6 0xa7a430c5b51065216642c88610b82327244dcccd10fb2c6c056828290c3218442c8339142627140fc89a090c30f441ee8859959221640ff81f514bd216654881f316f920562ef911890230f5432944e587f613923fbc67308811d761e386fd02260c1c40388050f16232c0ea875d01221a7c14f47e783e62aea3ecc1131f9d1f5616f83c70dee20cc08692af060d1e7692c88328f2f02440ea47818b6a1bd43ac47618dea41b209dc13b24991d0655781f317291bae43284dc8d0b10dc8ee465387e6103a2f2c555238d163e2e093ce8a4b054419f451585be1a3222ec5dd08b913ce08981d489cb035495944d38ae216ec2fd446f8712104222ec56b0bf510a606a82c687ff1fdc42c43978e821e1c465437591961e1c3a34339815a077219bc3f106ee494218cc4f90e190ae612282c08507170496042718b8207720f3c06b25e5073e1f8837f08190656028805300aa3f720abc05308aa198c03b93570875032e31c94908103268c4cd80c5132901f631e863f2349015e0278070801b032c006805700fa0d3c8ec80810cc6432412f81ce81030ffc1ba831904e2032c006834f23b2020403e8057017a3b847728195205a447c04481cf04be432444d820d082e1e443c793010d7e4cdc586871d087210ec141828106720cdc0ab87a10efe11bc3c041cf801a0c6410c8057019621f41314195a23e032c006834f23b210a43c786bf032a1e4498092c7072e3f2407c806307fe0dd418c821904e2020403e80571dce3b8c0448f2d010600fc07181e7039e469c15c81a902da046c13141cf807e18fc23e81ce88530dd4138808100e90ffe065807d0cca4fda1cbc0cb001a0d3c8ec807d06ea1994340818b0c4e18348d386bd085206521bac0cb001a0d3c8ec807d0cca230a18cd08b019601f414ac641265109c6065800d069e476403e8057005600c4019802f005a531c84591a71f923cb48b1821104ba10749eb80832936432490d8525205a08c6031925e839f111ca3141958102003406582a5057e43240aec663047d045640e886109c902269b094908103032c0068055069e476203ec0cb245a134c845807d009a01440298055205a43248ec8bdb0ce250ec8b1407d80fa08c48ec407d89a6422c916807d005600cc01791a71f921934a3184f724f501f691684570caa105c269908b00ae003406580750f221e3c3c986bf266e51543fe843b052a04540a584432436020499090c900ca0afc12d811b223e458c1958739247e192c03e81b1008a0c74200823904fe0b5203ec00d00fa07840ca815d1f9203c4044407d91fe038c52c807d27d5046e0328a96811313e43ec4081854a134c845922d08ae01d43c793370caa0454221921b0d7e10ec14a8795102a1e4c3e5945500ae003406580812192019454b825b0656447c8b18739080248fc1ba864b05ea490408d81e101c6037c0098083011203bc11c829f0bea1d841e88776823706540ae82071f9203c40e5804509f2051a040d22d0caa115c03a878f266e10ec08a85150d7e0a5421c85d70f261f2c3c887a5082e003405e80cb0d5e3b84772820f0e3a0fac19b815b02ae1de42378271223e02043cb8652810311bc040879d10b2163c1cb84ad0bca0ffc1054115801a48b432a845709a6422c03a878f266e10ec285902d0d7e0c64864871d06564c84152868503c2018c3c887a5260a1e4c3e5835b113a0a5427991630d663f2488f86eb1e5a04540418189261206b48d3845d2435045679686bf26420a9c816865508ae4cdc21d850b0e3a0cac006806322c61acc7e483eb041e10e420b80bd1dc2008c07894230ef211bc040879d01ca21ac40891fd067e1b5ca4c82df263e18ac08a811b039e152c26284dc8dd70734329468580c651a40c64653840e0b3404d44f380ae0d7c1354319801a018c269908b245a115c03a878f0d7e195499b843b052a1e5440a87930f961e443d2805701962a5c15f825b223e458c18c8fc909e6008c0bb80e289e7134c845922d08ae1ce491f864b06560034031821108020dd417a84f31e5a010404180e3005205b448444f38802073410381e101c6004c03e8f8f04710c66269908b245a015c12d91630e7248fc065800d057e19c418e87d4852b142c269908b00ae13cc329902d052a096c18c429580ae4324135871d06561acc14a465380ae06640a891630e3a096c86444f3801a019403190c9205a054438e44d380ae003410c84d300ca099a269d22d046247642698f2d00aa115c88f84d980624d84a3944d38462476402a8219245a015c00680cb0106447c13382bf01ba0394a3e9446893f17840f64231819619bc194800c81ef0adc3f987a080af015c344922c80af03dc845862f0462015c8fe4231846250ac5ef4057846203dc84580310196003402b90c900a6275c03a80e50f22447c7969301292108c600680cb069e476422b823124590d3e03390428463032c332868481ef032c07b82312086476422b834e846303dc06582312086476222ec02f0ca6235422e449d808203ba118c0cb04620d3e916864126890c6e26d93de8463032c00680572192014c118831b069e3f240229479062a48fc11b862b0c9a469c01980770f221cdc963921b085606bc37d8a6a869f08c4065800d00ae4324331834e8637032c00680572192198c8b1823106363f241a7c02f26c6) (ReplayFast.packedGroup 6 0x530ca6889470d9208843e988a30ffa535445781c9038a1b8c0718d488dc7251c310804703920714071839f07620a7c0e18d3901ce521a34ed4cd01cd00661cf83b1053e1884a6194d1128e16642d085ab0b4e1a740158d0b0c662c343e786bf29420064687865980a6094a00cc68f0d92342c319802b161a4c0444c87d706b61f3ca2a820d002e00641cf83ad25aa348c335825f1a2a535c68b84150cb21dec37186250c7a34bc19082fd180d196632c865b1a66346498b94b31a42340c0d38056a9af3454685839f075a011c682831f05f6302296ac6510cfe118422b84691a2e34646908047151a4b5482f8d051a12142c195944f80a2064ca2754a1873e0ec414f81c9038a52845d554d5855a0b5aa68cde51a5600ac11087d706b653240238d890b5616842cc85a7039207140ce805701c64c0aa64c5ab0b321262a60c66b04a91fe6155865d00a60b5c3fc823e8c43530c31054a1855a038c6814947a9a252846934621a99218841cf83b1053e16ac0e383a70b32072424c841d0052084c16194cd299e251ca6894c11a4d534614282891bc1533ea6782ad05523822a67c5ab0b4216642d38d4105564c0aa66c1c9038a038aa64c621073e0ec414f85ab038e0e9c2cc81c9038a38b46898e311b8a0a2c24c841d0052084c1618def128e0acca63c0e31a85530e2d581c70b3207249848498a983343c6818d0b05520a1c4a354b780c2198c019844f296307240e280e3054a529aa57d36f00e918860e381c90c4200a44a4c6191291188630d86210d71252630f86b8928f071c0e48949128e00a2a50c2871a1552761ad807490ff17141ed887ea93709141c0826aa92f191432184fea9234ad401f92aea90b080c102899282fb05e40be80288497092c133548384f20b1aa40c41d08421242a3ec3f90bc205fc0f654798c2e182c387547587f205b40f454698bc205bc0f5545389561e2443854498bc205bc0f6544387f205ec0f4543b8c92532ca3180b503bd50e62ea8b88a86326cc0fb89c2a857460422791b2a84707f447b5413a316119c8d0540184920d629fbc4f709254fae9b78240a5830f843b14bcb898a153427041b5836a2e349608bcb193d4d164148402a55f17349a2487d873a0e64123887c86174abc185535d8b9a4d72164c24704c50b1616483a505894f7e097927ca45b0f6491652c1836a2e349608a251636223c9eec0af01dd3f561228fd505854e463208238938b0dbc4e253738b8249c29aec12d26894d5e05792b4a68b0f84926532387c24ad42448412a61f02bc0ec53058ede17ea962c5dd0ade17e2960c1f5193d49ee37b86fb198d497e0628f5a8f8b0b7c3e24801901620028ecc5bf23b106d60da8cd0a4a30fcc16152418b6220ca91fc6fd060d469e1f9929a943f12dc50f41b5836a2892429c3d50ed6073a0dad1a7171a06d44298c2095930f3c1c2840c90a7214c564521b84de031415b485390a62f827c7cf8f1195214e90d876b19a61a9492883892712486c3b58cd3189609bc16783cb24be48fc43b81b7119a17d43f58853052148fe0a59251071210241f1921b24be21dc46287c1247e02f492081e4a4bf432458d5251a4360e6c1cc83b9073a0f4c1ea8be1071210446698b1b10ee16e446288cf0f821e2c92881b7036217d408287978f2e03ba928c14b247e02f492081e507da0fbc6468c4b048a05d416192d306a949062ed8cc0a47f223c076523b8eda104290dd0c9243548b609681d6846b191c11a521b963607dc66643ff856e0ffc25651fd87e64a628ecc76b2591469e8d390c91449469e5c68b1b03e62a8a836c8b920d908ce323823288bb16ec22e4395872a0c128d2c2450585458e1e9840c8d7719b435d511f8c96191c3b450c9815e4b0a845c3e103b50a061ca8281060941ce2018393060d40de262854b0a3940b62bb8fdd8bba17f27e4c4f90aed3e3e43284e09efb093c9d641b5836a2e327a0c3f128253cb61be84089dcf179c43488bc90b30894174831e836b06d442c8c9e815313042de85f8813f02a404f80289dcb130405886ab06793b862ce84969baf1914a314859a49e216264ec71b10f12f6e94287588f1b1e344354bcb83fa33325a0c24906a529d616f86fd101d29b620192730eb5297e2e0827d249a00fc051811f0051203e1e38a6c8f8b0fb42ec815b0e36079419f880f0f890c261ee830891ff1324081487d81a60b023dfc7bf10d521660fa8b1a8ebb20c445f43098b820ce211bc0ad03ae0a7c14c812b046d06d651288591682334c1848ccd14ea0f4443e90710812312c1d183a507c60fc464681b517c2297c112826d2862098a0dac5b9079a31bc47f82df0dee0d9446288cb0eba1f044028cc9060e15c408281b51982052c5bec5db018a0792184cb4119a60f440fb85b11636076c0568cc903ae04140968c6f078e1bf43ac88cb100a2df420483a507e20a64646821905be0c225bec35f06fe0c1c16f8c8c846f191c11b4b41968233340fb8a0316352d063b58ac9882229d61c48be094db0c1c40288cb0eb11b86370875494bf08941904a5987a2194a509c4c70a75280e05692b4938b1bec3a149a1898217fa4cbc5dd0ade17ea47fd289140623ee05888d5898203ba19ed395092d0a9e153833c90b32164551489b919e21a42f34859831e07e40f981fb144a226c42c48c38162))))) (q (q (q (ReplayFast.packedGroup 6 0x536323814d25d6193c3378671215a380403a878f29621afc4538d56986f01549ac926490b74a5c00c414d8392071c9849043029a113c9948e82829b4ca473241098032210c084814d0906118422b9446829b0e7c1d881c9038e210c9769309053204240ab81c508d2119c22b8e9d1a3a4f8c0038e7b041a0a14a39834f10b61f3c3eb80eb1aa214ac1ad88e1137a01fc0278da9029a015a084c843038e07240848c3726124bb623084671cb930de084884302ae071c0e4846908c2119c22b8e5d1d3a34749f18ea7000e39ec20e86cd050a51cc3e987d70ffa0d6c16b82ab1bf6084c54680291b52011c57ccd391af904264218157003204242308457283e254c57c84831cd92be64a884830d9a372c6a4828528e61b8ca6a495389063962084c8430392071c984821102ae118422b8d171cda3964366841f005204244a8c3b1074e07240e280e325da0ca2084c0451aee00b473683b103860e9c1638d4900fe013c1568953177a2be44a8822b186e0424086877f0f2201c2a32c3910efa3522a25c0e301cd511e8218e58a83f120c68b53d3854a53329c3c055288d4ade07792b69ddb018446447af80fe129c3d74ee38cda4baa6ecc66f25d535ce6b986710cda383a6b9ceed0cea38225e0d387047d29e602a843a8c4301140a346058d2a4dd221ec34b0e41055e0ab8e290032210c2308467049738642418e20830b01540d3807682af055c0c2818d838e0724a25415782ae386468983b1074e0614332866b0cd238c46f782c31c3a01840e481c5089e52a4a634185a6be00620abc0190c76012402381570d0235cc1d883a70392071432786650cd619a43338e311bde0b0c70e8e3b00a64f346ce81830a1606140d693d306561c743f18845087a129ca6341859c7637bc6b98dc5073e0e9c1d68e15063e098c1aa82fb06662f020c1c1c7074e0eb40e28185031a06b41aa4157808e35cc0158e250342062c33586690cce37bc70e8e3b0a1e055a00cc39f07620a7c31080191c5a344c6ec8e1914f201240238d730056507c7148dc504421f5c1ad81830496387402a845700e9092e3de8ee2830738a46e2828b0306115c70e867704ce2ed20c1cdc50516071c0e28605175e063c0c9824b03063672a0fc0491b8a38b468982210fae0d6c3e786bf008e35cc01581c5283e062c70e866b0cce01546f78e3b0e3a4f3403d832b1b3a38540d693d2a83f5134771cd391b3929e67128ee308aa11a453c52d58fa201c2771c0471ae638940d080491b8a181630282209bb316ac2cc8425093129e671492fb1c39210e0e281b4803300641cf83b1053e1884a64802b0092011c4a38de11b0e210c53c8eb91a7236cc6ec8ec711021f3c35f8ee300f201c422b80531d0e2a347024ee3838e07140c7819f27a60614726832b0a560d24743871d1c0937660158d391b665134743805528dd34e6028819300e129e60d0807900ae11542348d5b1d0e52cc76348439a4e1e443c79301266e2c3410f947311f2180c31b82f51d8e393476e8a791d72210c9c78e8694f313d4a3c818a9087015422a81a124ca2ebc21d8a791dc60e042859464820f01fc04b40378bea103a00cc019006e041c8218d18820f00dc00c86210056041c68180931a461994421844f0316345a421c02b0126348c02a80750f221e3c96393010d7e210c69c825d1a1e198ca0f48439a1618cc4214d398056071c0e49309008a345c682831b27b634ba421c947161a342a3dcc0550392071407182bf1a1e198ca58410780aa00aca6682a5057e343c331823f296e1f8c68b835b008e01c40ce8d04806f0064310802b1a72376402a80370126355ca6682a5057e3804331823f29621f7422793011cca08840248ddc81270154369862908ae1954421403780aa105c144802b00fe1ee401b8e650092011c6ee8d83041a08843e787d30fae1de43d3835b0126041c0384037889e00da3dcc6d30c52115c32a87b928313766015904305123a0c3698dd90f221f743fd82d7054a53240238d7b299a353445a80571bee064c0cf867125ce36941a48e429bb318a42d581c70b4216642d381c9258e4c04110936b26123964230933a9b93119c1a78e828c0b18143eb4d6b9ad639ec2328e7e9ad7114c22a8e9c9a73006433285ab0b32062c24c4c078392071415f80e2915f1904a5146e3a6021fea00cc3b1074e006416182c7054a188401594c3128e1b8c3198b0d0fa61ff416b86d30d923b2c695866b29663a2c02a8089089e062c73646e3805616ac2d085990b4e251c6858de50d92301c16b87fb0ffe22841ad88af1b96011c6b586e300e2015469c46e3838e07140c7819f032637246ca83490305006631094c3128e534436480190dc61fe46e046e3a98600641cf83b1053e1884a6886c9128e00ac3718c0725ce4b5412f8dc91bb21e4c3fe94929bb300ac2d585a10b32169ca43807500f2015402881a726d63654a268dd8a90f00ac2d585a10b32169ca43805700e234f402a94b326d5521e0cf81a7033235ac6ec8d95008e51346e5844f1b9d4b5601586c9180e09b46ee83491b2a014496a807500e211840c98dcb008e35aa96ac6510c521b242d585a10b32169c3c9835b0ffa2274a6a867f1a7a115c69cc32926d5301e32786770cd6373c6ee80550c52115c42146e3839207145d582ad01c634f200cc0190c42) (ReplayFast.packedGroup 6 0x1664a4040bf90862ec4702844b009a114c233845b08ca181c7438ec71cd23ae46d9806727ae356c6c3802f115e098469c80bf1c99112e5d78d27008208440e381c9261200a420f8e6908963a1a5d8c843038e0724229845b1d0e39a40369308975f024425885ab0b32125a303c45308ce11947438ec7289a3ae20a9c20f0f561afc11f823d018e181c0a98778975b15bc2204aeb88a6372241cc83926752a5e314867e951b019407149eb97aa2b7c0fa8b429363388475382531bf525462dc83cd0eb524de71084a11c39247e0cb818c921738a422b8e1c91f311842348e6091c3218c46fc4a509463a2a431c5ab0b4216642d38d51260612846a6485f838e070ca0147ff838a26ec2d583b10b420e9c2cc85a7058e27644e980c51a86354498194cf094201b46a647dfa8e61b8e37182d68f730aaca3682528d43034c35e46938cde4eca10fc6110c2600a20abcd23050a377201bc0371a2d05362d585a10b32169c68c828526d5042e6ab82a91c0104261d883a7182500de1428dca801f242c48f81f3126d002e0ab83b1074e07240e28037001e002c73d814d1d4e04241618dfb01c60aac0758d51094e27ea084c0370016003c73d8055043e055c68e810902160ec40e3839f0392084c3508299000e0a14349825f1c8e1f7c3dc8029083a397422790ac8f7301543dc8047089e39723efce471afa1f7c96a88f88d27001c1428e7b0cd616842d387ff0d26218c2a18da91d5e145c5d847ff800e0a141cf83ad1c8e4f6c755832105fa2eb23dcc28500ea02243c886392602397447c89508d43055c01b8109001e042c335814d07620e9c12e8255256e0b1a10fc1c70392301c98489fe83430e1c131414d82ae00640848037001e4a5c085400b8032055c0848037001e042c31d85ab038e16842cc85a703920534229845b1ad6346472c93d7261235ec9b58285001606849948e8a834307240e286cf29aa0b5ca0a8d4c801700b43fd87ff0f4a4c041ad80970136087c005810d00e105360ab80370212003c085814d1a3201540ab81c703920684685930913fe345c03a87910f264b1c42f933b0976180c695935b09461ee468141a180aa006431d8157006201d43c9885f09764ca4695414d806e16ac2cc8493034205341cf83b104320a645d7841d073e0ec410c8299006e071c0e486a1005203bc46f46a1873e0ec410c829902ae00b401b800f0386011c21889eb15d6306c07586a11af6043c08980790fa2087a350c02d0392071402a94b9011201d430187912602087c07194b1022635bc6c48245152d05360ab80370212003c08580190b5616842cc85a7029a4dac31d94b90d41053601b814c89771b3c25084ba8343055c142803700320424007810b0c760684a5c814d0d434ca46f2414d8b56071c2cc81c90299068614285ab038e16640e4814d1b9d042e2d581c70b320724691810b050a0682085cd231d3e3a0c2d581c70b32072408581a19bba0536984849282170154229802d03920714a5c807501123b2c3c886030f4a041c6ab94b101c60afc700400f806e04240ab814d25f63a7c0078ecb0d9e042c69181c9038e4c246ee8285083e084c01480471b063a7c01581a108ca3ad45468daf11c234e20d0cd230392071c9848ddd050a107c1098029008e360c01586a11b5e2a3475a81a100f223863c887a5039a026a350c6770d4234e4195879325ce1ff4a3546a180a203cc0c980730f1e5154350410b806e4cd2007c0370b561664249810925f6348c0e481c7083e05341098029006e055c1d8839f26120a646ee820d050a011c6c18d230056070c218834f01d6355c4f689b111c2013c03f81070216003a974c25f2945278e03a936f04a525460238d7c8fbf35f40cf8e46831b014c2228252829b4bec21a80370212055c1d881c7073e07246918e9f1c0200b4029814d1d960634732930905323774133828513a203ac6e480890c0652c20c6c053005a116c03a87910f1e4b1c35f933b0c06229c11f93d31aad0536029802d038e072436782ab04a61f7c3f187fd06b60b5c03a828508b637749848e64806f04240ab814d006e348c765944712a24ba4700805304a61f7498092f1031a011c0228e65019637724a8d447021200dc0ab8d23029a3b2c1d881c7073e0e9c0e48951058e355c156948726120a646ee828501ce278aa43c157021200dca23814d12a2348c6ab8ecb1b063994a4392e91c01521e20a807f009e00b410794a904a6117c3ee8eb50efe41bc0798daea8df039c4e95447821200dc00c84831d063994a1ec44f10854f8e0e381c3008a0c540d7813e806f00641d8839f0c7600dc14c8681031a089c34453599a1e38246fb87af1a81304e16194cc93ff00b40198d16806f053400c863b07620e9c01b942f058527e66098ae903ee2d3234ec39f074e102201bc14d0032120c31d815713fe1a74a66839f074e4d644fc943d073e0e9c73f803709854c96130868893ff53340ab80e713e327fc4f889e9059e286a4f8c2cd05a227c24ffc9e3264a27fa9acd4cf0cd6095412f8408a5bb4b74356532585a627da856c6390111216e9928096829b216c0a64e7f9cfe11542278e609cff396422f8e7e980f00c40168d0a829b0064241810902ae348c732802d029a377406586390fae0d6c85680892832014c6ab8c071c0142b622790431d05)) (q (ReplayFast.packedGroup 6 0x218c6ae848328c9007e02680691a7622346b18d430caa006432380210d5e1a5400f937511b65262085c00b00d2006425184a7003e0ac46db401f8caa013421d850b003e2234a69810b047635cc00c8e5d1d4e3abc34a88951d561ce44828e46821708ec6b9801909064bac73640cb8caa115c00c8d030ffe1e443c792c7266e10e42518d1d090627fca698d1680df115c00c806f13fe00b46898d031a1e4c2c2418d1c80df0e9c1d882c1001601bc32a8457009a00642d585a10b32169c0e280750f1e1afc99b843b0a16032c6a18d4104a61c74981832b030e042c08b8d62821701d43c786bf186e01ec6aa81ad1a8d032e22b86550016013403a878f266e10ec28586bf074e0ec4160806f003207143be80cb1c6237bc34a871d06561aec0c38e3b186e01ec71281ad1c29032e22b88b501c24d6205fc00b009a00647148d231aae00b434980750f1e1afc05f8daf00d2380433188a6817f38a46ab8d23001600dc0a5806f00321a4c3d78ecb0ce24bac00c4089806e002c026801907620e9c0e29377180e242c03a87910f1e4c0499b810b082e032c15282c1049e01a412380bf1c5237746918d571b5e0834044828500fe1dfc3018b3902aa10ea05fc4170016013460380750f1e1eac99b8655087602fc69e8d0b1b2a01fc063815502b624fc3bc40bf8016013403a878f266e195421d84170f561e4410680bf1a86344c6ce807f0efe055406340bf8c5e4e1c00c84d90dae02fca0f8d1c82173a0c70e814d1102373a065c00b0216099c126804d180e006401b890b00ea1e3c99b80cb128e1a1c9c3815709b21b346954947a7660062065c00b04ce0934034804d180e006401b890b00ea1e3c99b87912602007c7148ddd1a46355c6d780cb01121ebc4468e650c6e3b2c76993e71d9d242e48584570d271a4c2298e9e92173a0c35ec46708c2254c73d469388ae113c2418e648d0f34f43be8de482af242c70e8d431c5238c43288153894e4d6a085c0370216301c005804d0032120c0a9890b1c5252b470c4153a8de4ddc07381528217071407589d91376274c06289df1a86355c36b8d50806f002c1d883a700da019c160810b26ee099c01b80eb0d7a274c0a9c9d1059e277a01bc00b00da042c13383a700ce0ec4160804d00321a4c24180371c0237046f78d0f02a637ca01bc00b009a00dc7188ecb1bca34ac736815388c2136201bcc0726ee002c02681530fc60d6c03a8af505662eac343803708c2055a343ce2908c238620a9c65d04a608fc1598d4282170e9c0058067076201b4160806b009a0064343826b02a61a4c241810b1c6238646f78d431c52344c23094a88217042c4a38d5d1aae35049ea8d48928f1ffc3c7835b0d7e227447c88b5298a3b2a47cce011c120e446f9410b8032120c4ff8af50216118447c8df31b424f8c45a8d770fc60d6c69c410b95ea27fc6918daf1c02042c732807f08be251a57acd5708c235220a9c00b00da1a1c135806700d6013400886bd1086054c6ab84671aa1054e00c8af508ce4bb42348da91a3a37ec6eb8e9d005a01fc15484f702a635f43c78d3895eb348c6d78e0102163a7c016807f08ca251e0a98eb50f1e4f8c69c8d8291b718ac3738d608fff01e4a0c82928d7b0e9c0058067076201b416080191bde350c7148d131c4200b423394ab0d2638c2343c00b00ce1af471488db01d61a1c3ff48db9a26002c0338d4300da37bc026801911b652a43438e3091b711842418e188d7b002c1d38067076201b41608687299e51ba343c3a70016019c1d8806d05821a4c00c43ad8cde1af2158c67125d50abe023885e8527065c684421f83e62bd20e9d32f132506ee0e381c9043d03d61528c12817f0154019949e803302fc751801900222ebc734884301ea356c03380631d0e36cc22b84551d8e3ae4242863f27ae501c69394631b0e3b740dd802d09a203cc0c98de103a318dc180829281eb1a1c7028843175e39a400c8011017e3a8c1d8839f074e0eb405e80f51b6601ac743845708aa3b1c75c848527ae501c6c38edd037637841508327060238b416082a9128e2ff20ddd3d7090a0ec41cf81bb053e517a0ddc3b1073e0eb4130829f064641da07acbaf1cd202fc75180f5005a121469340f58d0e38141078baf1cd2006402680bf1d4634040dd839f038616640e28c1b090a349c03f81e311b626bc0e881cd03a6361ca658769139a35bc3c8878f0efe054c07a82b1055e208c468875a9adf2ebc7348019009a00446b74c1b975e39a405f8ea3090a306a6b7c0711a72063c0cd8d8710be3ae260dc0bd01cd1a1e4218baf1cd2006402680bf1d4601b40348e871b66115c22a8ec71d72121431f866b27ae501c6938d871dba00b40c9868704ba0af46f04c138d7e08fa5d7c1c5036a113c019845f1d0e3ae400c806b1b6600840088c131c0a1f6c006844b8cc23c1a00cc01908963b1c05f8ea3038a06d423084851cd11b063608b0c889702fc75192fb1d0e071400584851cd2113c0da40bf889602fc5d78d2709620ec41cf829b01da22ba609c1c70392084c0368028976318e401e8607a6c22c32225ce2d017e378425881c70392112c0188bb100ce304c01482131c0a210c303834f1b66247c76c4c13975e349c0e280431cd2116c0da4bb1838a3a1c22981b4915f16ac0e18599039202ec02184908897) (ReplayFast.packedGroup 6 0x183c3058724921707b40f780dd80c60372011c0230311241618683b6894f171c25348f987f20eda09dc3d9027523862d1849091bf0f6492648db84e60a6a15ec039057913662e484d88497113412548958cae2a5a0c2c4550309223622a8c3685030f0c140487b8b7e3b92004c451001121b632a949890c711449934637802621b20a6c6370299217e06980ec908700bc69c4817807a51fa3cdc565153907060e0879a8fff00f4a5d415d80c2057203ec63b00f91f6e22f8816863700ec18d433987ba0ce209dc5c702751ebe2969314842f190410b47ab883e1f6a02fc05f11191dfe1fa92b28efb0f0493a4779a50a4caa35ed37f0e561ccc39891548d27070c43d430f87a6076a158c647056103ee18780fa8d0f0124a2f460387aa47622d0c5cd25811666024907689b31d34241847526d24b221cac3f528910a361ca828c89af177c2b885fa894f49340ee808325c5122e1ed81350e0a0c8a23dc2452759110e2e5943a88770f7452f4439815a48b2209c0af27bd0e9e168934085730fdc15c434382da0fe41a9434183de06d2196c3c10f010c062e581dc85ff1aac20942b5865a0ad2158c041052e08e2149c47b091616b212bc6430c09092e019862d0caa092c03b87910f1e4b1c99b842b0a9629e2125c655006618b42b18559274a10aa123c34307260d020b1c5d7098a514c28d40fb81f6058a10fc053264101be0e381c900dd055e294872282ab17d43b6414d8602088a08bc33b1881042603180e281d718e401e814c8197018412b40898cc6018435f8bc0806f00f431c8b0c803f006400f8dd30032007c94b80191086022406580eb022e091c155803681d737dc22784531be6120c6fd40cb9cfe120c6b540378032210c044824707620e9c1618117003e00dc065848f27ae002c026810901d6018c0ab87e306b60554016802f1a09055e12989b108a637da0aac15508a635ec69c8da482ab2be46d44109838a037c4fd88e110c6129c73d4037803200dc4218089048e045c00f81c70386120c0aa8109089e37dc0298253031a1f740c79301033a068c6bd8e43117604fc9928e8f05ea373c31a8222821337cc1d883a70586063410f810900c6055a10fce59038607146a484a7043e2d72123ce8b089e114c73684831d4d055e6f98e6d123e36820aac483091227fa0a9c0212709045e08b8018829b4cec95f8b0c822f022470e8843089e114c1254089803e022400c4037803e0064008800b008600dc70c8843089e022470e40378032007c6e980368217080c0fe8a3c81eb07dc522403781ea00dc00c801f252e004400580431be637dc227802b1c12042432d81531a8103d601b8019003e03d40859297047600ac0088109022e35346a892791ab9045e029823b00ea1e3c35f933704a626c49458e8a82170044244800a81eb004400580430912032e065844f08b639ea065ce5908a6397205fc83d0f3201e2044c66926bd00de00892fb003f006400f88430112119c23080368113210c00f8019091e399422d84891d3d01be1088041005100de244848f1cb9007e00c800b009a00dc00f80650112242c0378def1a1e37dc704802d297201d46fd835b113a120c47c406f8016007c0328089003200dc48580bf00c6013432b80cb13fe00b40178d131a3234240378d2b1a0a3bb49b8862b1a2a135c69740cb8cae002c026801900ea1e3c1ad86bf113a4c8406582ab1c3a4d6c49b86b109064c7c70c40cb8016013403a879107620e9c03282c30032071406f80ef09060bfc73640bf801601347148d231c023b2c01689e2811300dc00c890b003e006434a800b00c6019401b804d017e022468c8df71b4a00b403a878f0d7e4c849f282a50d763a4a044c00b009a00dc00f806500c6006434a8089017e032c771806e819700b403a87910f1e1afc99b80cb1b324d8c99040cb80321a5444680cb26420a9435d82ff090639ca065c6af003235cc97540bf9d06348c7008daf005a198c44980751da61e3c07a86ba8113006434a800b003e018c0328037017e032c0448e831c0236bc44986bb1da5022601b801f017e002c031804d002202243f1835b108a01d403c89ff005a00bc0c78d191a12341442f865508863482044c037003e02fc06580190d2a002c031806527661aec0448df71b4a4f9474940898016007c0318065009a01bc044802d00ea1e3c99b810b0dae37ec6d488931d5d042e6ce888d1c75032e005806300ca013415280d301963a0c6fb810b2641032e005804d0196348c700802d0cc6529a065c00b009a032c08593211bde1b5c511410b801601343f1835b00ea01e40168292819734746fd802d019352bc99040bf95d63a7c22b8e7a81130064037802d01121a4c7008daf11263b4a044c64f08ae4e1c03a878f06b64cdc44e867f263e18ac0448d991b5249bc6dd40898c9e22342218de91c1e3b047398ef726e213d4728831728f101be6918d091a1e34cc22b8892803f00dc005804d0032007c7418e1d1a9a346403f86bd28321e3c35f87ab116a37dc03780c9054a0ab47458671276501be6a68e1d1a32006435e94190f1e1afc45a8df7056234646a680191d16237c73d806f08c2254a037c01928320d6c44e839112a5007e00c8089006e002c02680bf08ae19540378069019600b403a935b0f221e3c1ad92c7266e22740858d43003e))) (q (q (ReplayFast.packedGroup 6 0x117c8e4527988aa113c8cb5275815e1252939c03100e901ce0168072a4df014c03a523f8cc64dea8ecc03d215938061e98e00a2ab170c27f514f800e482417e914e9a77007469d512981620a72869c03d297a42b695f842c881b0f3c753840c93f70fd44fd477987760b4c35287788ec71dac3b1507787aa1dac2074f8f870a48ea5aec8b916b93df61e88f409e5b0b4c2014f0f86c2100a45ec87311791c0e33484408d531aa438187689e0f178c3ba82fe9def218437e8f8e9ddb0194a60424b80aa092a0c2c031030918de0e186369abb0e046ae40d98246036226bc5bb09ad053601c814c9dcb0ec400f869f073e0a7a771c031000d0bde01c82f6851b0f0c146423787ba08da030c06124dd36a60e38da8957f2afc488820111ed2afe0fb81fb11e92956568820114cd28fe51f8a5504022afa770c3e707ca310276ec1fb125d28fe0fb81fb147d3b6619094cb063d3b4e1e587589d970e641ab4b3f82422cfa763c4f71a113b0603592d69d7319dc3124eaf8a5615e2755c3db0ed13a9e1d1839906413a8e09681b89d3f03f40a04e9d8b9a1da2749c5790a010ba626482e89d1711848bf48f9838a23e273fc2ab1cfd3a1e743918d089e46fa743c45708c245c259fc4cd167d3a0e31e8641064139fe32e942c9cf716c42d78cac9ce71c6c80f485790ae20ba736c9cf1cd307ec4d64e5d8aa215746704e59815600a2174c2e927c12cfe174948a95b3061c081410b821607f41018abe958f0e8c081410b82162cfa4d8c03f136129768d8845723cd042e0fb8ad881eb042c07a810b14ba0804563410b840a042a07ac1fb01e9274e4e98b3e920b159c2a8855d15550c461888904936752144d98201133d394630b84ce9c8f0ba47234e4d8dea41b2723c1210205306e0318065183526bea18820303fa26ba4e8c9d113a9390e30b860b0e1138ee2ae8b96834308940d04e31815e0c0259dcf0f051641124ddc9d503fa26ea59cc02d0125270e59c81fb040a270a59cc99503fa267a4e9cb3b059a2ce24e8c9d113a538b62b387448a33174428c40238036008a4e8c2cd13a138a62e383389c4300740088146900320041834e1d86fe104253dcb5303e629ea70acab91c1f2e8c0f98b329a931bdc6a4424f82e2093c1ac4e098e1a33948944e058c764ac26f0c64b0e151b9e373870b0c164bfa672cde119ca31ea6f0c6f71bc138062e381dc9bf7191c11c4df78b3208e432384909be702cc09581d681b7004c00880da845708ac13144f3878a16dc2794def837a06fc5664dcf8b9604ac6e74d5d82ce35726f4c3c106c22184939934093f717844fd4de58bc24fb26f0c6f518e50be635282f89bbb0eec1834879829621e26e9c6a50ef9373e05a81d89b970f043ad4dc98ce64d223cfc26f07861e7a3abc3d325990be637b8756851f1fa43cf82f9051d1a569588695272d0bfe1ef82fe854f0a9c3464dc18c921c3a3a1c71b0a961d0a025c4310095161615b83ff0fe216143cf4dbb8b8616b423e850699cb1bec6724db787d614526d9c67b04cd317e6d98c5f18cd36ce1b78365190d36be12283f7255536a63a782f1076d369637e85b50222203a6d0c76d14b136761f88f2c8de71bcc4484d6f9ade315a05bc227016e0a726ccc3f52535365617683569b13195c1204d8787ea0f442074d8387ca325a6bec3f31e5935ee39186788df30fc41be840a8de31bc437c86089aef044c37d83069ae719a43124d6f978233e24e2c54b1389317e1b48c5e9a0b0fe46824d6b8dce51e43904d6385720eac23d4d618cc208fa6aec2ed08f5356e1be8410980f190c96e4343a8ea05b460383429aaf044c91f4d558c161c2a6a8c04928e1353631e870a9a9316e44074d47992e350e38d8cf09a831c6c8874d3d8c5e088a69dc011028134e616382c300ca434a08ec22b0239330e1ed87050b8a1da209ec431027a4b62534c3d9025a29a49164a9f953e15a42b18cc2953f2ab42af8a9e9a670f3c9c44d2f84f202949b64d2b8c861ab2693c813117d348e32386ac9a4318543564d1d82f605dc0144d199a3201a416042eb8e9e0baa68cc2c7058219c4a1b4d178b864c1a575c6e70d161c22292c71b0a49237e26685ac826f0f6409b8aea824b04ec1ec81c30b9650fc3498637024a237a534cd1714d20c7a68bc31f0c960c8a68ac06b03112d061fc8b4091f30b9c47c4d1387961e02687c5c90ed107c62f081f09a1716dc087856309cd34262e184909a0b17840bf81f09a0719cc39047c787d6325a3e1c6750e410ad63e187c70f3e1fcc15a4d0187ea4a62603cc0706ad30de0b88f7c9797043c5e54c1b85ce0d4a609c1ed00c607ba603c67500ca09525fec6670e412f063588cd8975f0fcc9294baba21a4424362910a968305ec5a04b5d87821d6257cc3bf077a2bb2192c13506490a4634f829095eb19f43a34149a4fe0522575c22b063d2a7634f875f051e08641904a9786d2325a08ec131063d04660d681ec800b0474002811894bf164c2d18498948b164477042a382d60a8a06cc16511fd035e06c80d6947b07bc041890a93ff0f9c1f48b6093f705f40f649e3807e50ca4ecc3ab073a0c8206bc0d7005126c6090802892a722b44164125824a00a249bc2c3126e0b1a10ac47108e608524a3d29528160eda49fc3e907ca2dda49bc065286d0bae17583b68e4b) (ReplayFast.packedGroup 6 0x55c019846100e9055e3a68e5b1ce21cac73c8e750bea055c1be877081bb014c08b833301ba119c2308457112a362c116926f1c36396c1298d5e916b388c45a82531a9549be20e865700a60904195874f0422369c1298dd5275a4a84775ce910e563a5a6eac7510b520ed42cf85971dd63a346e4872b1de1369e3a885a9076a167c2cb8e1f1c7237249a94d8b9b16386c6a98e229b1722d41298d4b1aa6396c6afd3ad1cdd354e62e85989a973aa473e834f1aa531761d983a1272d1ace314862b1dbe120c75640dd86661d3c3a686790666045c06e8c5d1abe22741ad93cd00a60ccc08b80dd18ba22741ad8897266e094c45a865704820cac10f82a51cde352c6c593e51b46018c6d38e5b247e142c3598075005e35e26d3c7510759362e73787510d7639d26afc83900a6094c32b82410656087c152867f1b161cac6d38033043e0b449378791258e357ca074da78e9e39d49508e6e9b1703847754d5f8e9a1bec37a8cbd0706320262ec65700a60904195874f112a38e439587371c7a389c39081571126387a44ac74f0e9a19e206ec11706661d442d4874f076a167c2cb874d0422107432680dd18ba372471e872b1129317698180530e9e1d3470f8893112b19e471c48938e9a18ac39587371c7a389c3368e3f1c6a1db400485f51c45037602981170cae0ccc12980dd11263aa436b8895062e0c547758d8b0c5600bc540c67f18ba49ba44ac05304a622d46af864d083a195c120832b0ea216a41da859f0b2e08445408ef11b923a346ea942900f234b41588edb112a225c99b923f02a236e40318da69bab1e3c99b9409247d2a0602982530e9e1d343958a809b4f014c15880831db64c2444a80f9113a362c1ad8dd49ab30c5c76f8d1b891e34c2449c11726c6087a33cc3171bc103760298253022e22d4981821f054a19e444e835b2852224c337866d1ab2353c74b8d1b27ca039404180dd1b4d356698181170cae014c1298679112e22741ad9429112619b499b8241247e121438d8d3491271214696467980a6094c9818117066609843dc86790cda224a540cde11dd519e63dc805304a64c0c449866f0cf1224e2418eda8f731b4c44a4679a606087c15280e10cf1045e1998261042238ac70181170f724ecc9ea841d00924c0c327866f0cda3a1476a88931b622a043f188a71ab24e849e94a8180a62a029eac33304c2399c01993b3022e380c9e987e306b649ba9e9c0530ea24f4c76a8661047e090415286c30cde3a149ea88470f3249ba9eac71b247d4f4e3a8874f0cda4a84361832b054a08f29d9c7b9022e0ccc1308e0300a638ac76682530fc60d6c9d98e67279b00cc93753b39c06014c7158ecd04a61f8c540c35b2852121469247b9822e0ccc1308e0300a638ac7508a811d9a094c36787e30f720d6c13f8075006600bc7338d8526170c542cc4a818666098475081171c062a041a782611d0a4ecc981840b26163b529d9c2611d0a3a8410886190cda3b544498db12616012403093a180c600b40178d2527423612985ce851d42399c01980609503380c715875107660ea41608d590d864c2c3378e84822f0ccc1308e031c560ecc1d48a811cce4b7422f8eb7275a0b0c76682ab1c060ea41d7906f0f5636c41ae81171da94eb63a883b3075219bc996c34f26592a0619982611c560ecc1d08597114a2a049d68e8508aa114c75b8ea1035a13dc24284831b0a34940ef8ec9053e0a240ce9494a75b4c0c19982611c0638ac9a4866f0b323b3418a8d85274b00bc0ce818c95034c0c326841d066609847018e2b0ea20ecc2d483b50b3e0ea42cb83af042236c49d28e8526923724337859906ba3b541618ecd062a0e1c19d82ab1b0a064c54053a5914a098471583b30e9e0e8422a84531d6e3a84242848309ee0a7c6c28d070b32064c9e68379031a3b549508ecca72f1214241829ea69309fc98180531c5619bc76693491a4a0a5c76493858d921ee29a4d3030cde3b3413f80531c560ecc1d08091053e1ee424186cf1d41102e3a7871f0e42142c195931c866709ac9ba83a9075e4e14333866506aa0ccc1d083a91706102c6468369193d0cce1d783a906aa08443208d73269222949cb83331d2d4e5e22a845317060ecc1d083af1d8a3acc9eb84f509061214191829f0b314e163208680a63b4c7491f4d738ea21d3c20f8d72a6ff1cf439c8ebea6f7069c0cf8d809a0f00b40178d06a6ef19343a7874d26d14c863a6872b2642393c27a8e42a6eb2e0c72b53718556312a9b5c72f0e6a3b4475b936989ea1c229b0c75126f920662308818a6b7115c2308e5aa6b3115c75b433387660ea41618e1f1bf23a3419982ab18814d265c18e9b2677113c73c4bfd866625825c1c3a107521d34588c4090edd2b363a78bfc949b13e438440f581ea293456681f903e62c42566cb8303fe2b3299ace570e663bf2997c67306514cae2cf83a9256d4c9e3998e96a6431ccc3988e48a63f38d43658e22a62b1b2c70f866f1c694c1e305871ea6071d443a78211083a193431252ff8e6639d2976cedb072239aa96ece85089e399a41cc62d0c5639c2318c631107212fa3b1c3d50ec54b361438b0c9e130a1c78452c18bde1ada95fc3d303ad4ade0f681b4a517177c1fa81ec937726ec4ee5279a4f24a2a958c6cf0f7114d629a87f6a5370cac38e528ba2fa)) (q (ReplayFast.packedGroup 6 0x4fc4701442b8e563a42213c75127190ed602d84a3268d0e462878e1086671d3c33a843c863b142c391834d256d017e3958e38800b001402f8be086373b5c12ec72b1df5092e66086b119a1090e229844f1cbd08be2298d7f1bfa3aa49d28e2280eb17d403a400580be1a24002422d9d1a387c744811780a64e1203ac74d0ed9001608b807500be4b7474286871aa2229422a845304fe0bd426893591d42121427b8d251b0a341c0e6819d013600143da87a8841f26cc4d38a1903fe26da0abc46708ae39f208bc45700ea119c73e8461022e396a05fc2ab177901d603a80bf02ae399c05f82110c9a0554701805f26921a1a0abc07508ce11a402f81570d0e4c0c10787330e564c8444a8c5d1d59083e2cf841f0422165c3a885a9076a19346e4805f0d0e317475841578e9e398c10781571ce9083e399872b1c822254738419f8d1e1b14353411780be3174343407588c201d206ec20f0dca0cec30487e5048501d603a80bf842219046b9407588be017c1d983a91d6e18ac76a906f1b6201d42848e0306764eb47668e2b05860aac5db40758c560ea41d793f106b9017e03a93f1017e017c03a825d1d0a119c23484611cfa3a0406e8e5a817f045c03a825d00be02fc7428e1f04b639141168e8d033e0e42116c75126c902fe03a825d04b608440aa864b0496045c33b822f045a4cac2cb85a50f7a13fc18e80331c963b4475b831b017e150218ed37f1c9e1cdc724431b831e4e8c9bd41178496017c03a825b04ba084472d8e411cce055432581168497017c03a825b04ba0844326930302aa19d472293271d09067e44e835b034601e20aac7510e9e107c75c41178e7239c206ec07504b60e841d781171149017e21a807504b609741d083af00be037422a845325ba229475b8ea1022f13d427b83231aa5037603a825d00be1d443a780dd0c9e197c32d8ed51d9a1c8412286c281bb01d412e825b00be392c02a80dd0c9619347688e670e5e1cec0198ed51d6e045c285852d14f250146d840dd80ea097412d805f1c96015421a874f0b3e169406e8e6700660554768872f1daa045c2858a79108e1e6403b91510a5a06646d84155806601d412e825b1c961d3c3a68de10e120c742688d85033e01dc3c892c7084d037603a825d04b6392c3a7874d260619d49b58ed480bf01d402f93030cea037439c873d0e663b0c9bb8ef881bb01d402f93030cea096c9908e5480bf01d412d937501ba01d412d805f02aa2e0c77d415580aa01d43a7874d0c96055418e824b10321e44963870909a2362a125c24b033e06646c08d690f5e1ccc6c841558e9e1d346f0405f81ba39c402f818f034e067c0cc8e631af2368c27c92f480bf115c32a944114f2142c03a845700be368c97f874f0cea0d44394405f8a161d3c02f8a471ce9037603a825b01b9045e3a78a4681bb1ce49ba40758666045c06e8df100ea37d42158df9049637fc0aa8899258e0c6a0aac62d0e9a21b46fe81551c250c6e06e811700ea37d42308333085637e41258dff112a383418d8d71008a362c26881af062a051407c8d9b00aa22741ad8197103110ae2158dff112a3834315872b1c2118ae3a781568857107c3a885a9076a167c2cb82110e6238446e4864b0c5501d606e8333022e01d46fc859f083a084432685970ea216a41da8dc91c2222543958e0c80eb4c0c06e83331be2045c02a80751bfe10ac6fe86d728421284705866d0e623842215c0dd085600b42428d108c571cdc706442b81ba045c6f880930906381a03ac0751bfa12142418d111672381a03ac8951c1a18ac22b805526060124004886d1c16225c44e866d266e0d6c708805f00ea01e46cd802f031e35c418a84f727450a5e3a78d0282af19cc294871e81bb0ccc44a811701ba1afc44b815708ae0ccc21586790f721f8c1ad805328521d443a688390d661cac69882971dbd1ace08b80dd0d7e225c0ab845700a60ccc215867911921ee43f1835b2852211491f850b0d66224c391866d06f24bb41588d2c91271d443a6800d1a6a0a5e14b8d228d671d4435c840b1de119e622b8053112a38e43958893081638f2215c11702ae014c1999303112a10ac4498e3888570ccc08b80dd0fc60d6c35f889702ae115c44a8845247e142c02994290f72045c215811706660de46ac87230c561cac436800d09063ac2215cd53085621b43158d3105623b7a215cea50562347a0abc0dd0d7e225c3f1835b0fba4b1c08b865706661d3c3a681570d6610ac33c93030c9a10743a885a9076a167c2cb82111a9618ac7488ebf1b921cc477c46b38d6610ae44a842b1c36389c3ed8e38885720e40298da700661184215881907221ee42b18ebd1d02376475d4da79ce21cdc7314d8b8c5a1184a0746b38e9e1d3433c848307660e842cb85a5114a1214281829f2615055e06e86bf112e1f8c1ad81170cae0ccc108889502ae107432693030d66352c2418da71b1637549d6866d1dd5375636983b307520b0c6ea82ab18b1362e3a885a9076a167c2cb8edf1d12372468dc72b00191ace02986290c561acc76f84672852346a6a5cd4b08ce19fc36b93149a971d442d483b50b3e165c73e8ead1b924d420abc333112a037435f88970fc60d6c08b883902ae352c2338d5f88c2397a6a5c6570cfe4f3470d86d71cbd055e199889501ba1f8c1ad8053022e) (q (ReplayFast.packedGroup 6 0xe841d7863d0c7e3a0c77d933b05fa2f0a034c3a9075e0d54034835680f7395c3a8874f0b3e169403d806d00d23a6c6df80cb1dfa150c19a8517179e322c126933b08ae054c31f8ed681971d3c3e1407b80f63bf406582971d35032e03d8efd1c26395c3a8866301961f8c0ae948f054a36fc0318d6505661aec77a40cb9c26198c03d8efd1cae00146f680310e9e0d6c41d81851d8a032c77d94bd0f9e1afc0ae948f1b7e018c2968d650e520acc3368ef481971d345759407159a134473c8d8b1dad01ee709804d1cae00146f680310ea201ec3ee87e326022114a5e8efb112a018c0358d651d36211c06587cd1dea4e3413448959cae00146f680311c26013403d87e306b636fc0cc8070908f499499d94071d891f7e002874f07421d341d7863d149a353218cd3b109f20c7a17dc0051bda1d3417a82fd05f63bec18c8d928f9b0ea41d7871506aa4cca3dcc4c70ad613fa3dac2850fbd0ce619c89f915da07d45a94647801e028472c4623801e029c98c46198f721ed2214c48f1b821da2211c00f0c8e1812037c00f00de002a19cc33903ee07f457443399582080c5a64025804a2b041008a56804b07dc0fd8a40801f003c19c88f2801f10a44c58bdd0a8a003c2b8856f004a24a44c081f5127a20542118961130a26441b48e4c8853354c012441f81aa51d2007c00f11e5107606a83fb25b50c9e1fd8428804317844d3400f8042262c5ee800f064e1d3421188f5038625cc42385e908390c9e010898b0c322f7420f85770bba0c9a30cc00f0edd0c9e2de8326883f00844c58bdd001e1dbc20f85e90bbe240c47a441f8b760c9a010c00f0bc6107c44a8d250af2237449c85e10b8e0084193441f801e258c1028908883b2f7400785bf084617f447a85dd255e3f242d04025801e25aa010c775001f0084479841d083e2524300891101aa24dc46b800e8043107c4c5897b11ae1f34491893712ae10741e88f41121e008401280e3123623dc1c486190c461c844a48f4f1f022ff47ac497b883e262c46b8938921f107c4c5895712f607840fb88d7121d25ee49e87cd883a23cc20f8d870f9a1db2472c3f111c924de20e83d1129218644bd83f304e6469c6b8893692f7107430c80211671246e358897a92230fcc955490f9222031448d4611815a0a6220ec41d1252107c4c582010c22243a472c3772969235e86488f2883b432420e8611083e3494472441da192107444a88e4883b43242e381c3083a49fc308841f131615e42f088d6928b16c430fc8330aa2226a308c611128a187c2374611928a0e2430c861100420f548d38f4125ce1a041354b8391361a9a190c3cf1ab20c8249cc90f040224a2485d2c70ffd23261e98f408c3f107c3b6441d97ba167c2cb841d00ea0c9a210c59f07520d0220ec74d0c3e18442cb841d08421ab424845f1800a001c1438e22883f187c3088bdd1a5a1dac2fa841f0d5a232220fcd791292107c5ee8d2d0bea17ac2f88611083a0094464869f003e49fc1d48b831b02242c955941b127223926c0c6190c22107c20e8681127206d26bccbdd1a5a17ac2f880b11af134c61d98d309a5b16f45ee86190c221a0419385e90bbe34b40da41118b6a13140888ef69aff0fe40f64d2d883a34b26bcc021001649fc1d083b3000a0a626b8c37f20e135661d19298949b293418f4d07879e341a6a9c2031251352e1e88d988c5b18b401e92b8934f03544d34903884210744814d359a6a352c91c872f22c1352e395873922d934d68b592490e6648da495c38914e1022604487cf1501244e2d084f9255d23de48981f7125523d647a88f7122126164b0871b130934c6002829a9a5b34b468fc45b282524e69ad92dc9207172c68f48dd91ba508c48148dd840a3b7246bc8dd03f6235a491c93903ee248a19cc0af256a0ce2696c41f083a34b422b942a9a5b107c20e916f08c246ca692c57b1129214642885e68f3b179c3ce88848a0f170c2834d238b6e22a637d88a8854f0b7c1534d1f815e124a19cc61f0c22108420e85cb015e126419c86ac9a230f840ef4d0786ee5042497c3cf125d340e2e5930e8f9b108420e86ab01624af23cac7cd0f292f6e1e08bda94d70f1c942886092e71d340e185cd24fd24be1738377064523de47a892f03fe23da193c41d12e649fc73b841f287a3a62190c327035e0c824b9c973083e3a6c20e933a922b22142f348f591ea240c0f9891491eb07e40fa88f4884716fc3a68421084629aa62ed24f0d5929ae0e28a6a97bb22544b9425987ea09625ded0f320820a2c7864bb787e64d3a59ccf7d25cd2b7686d840122592b5e2ef85c10bf52afe31992cc95030a1c01b4a6b8bbe16b2523c3fb289127ae2c8924c801f2afc00749b7850a3c8244ac41d083e22544d9ce8708aa11a422f9172934f0fec0f748c98b7a520244ac6190c221a02449c3fb03d9211e2f885eb24fd20e61e7840e9033136c21647b98222043456e47b5978a2b5c0878a6a8f5301443d447af8d7e4cdc9ec82408c0f015401886068cff18bc33f47a98062066403b476387a6194a359c5df0bf51a9e1e586a50b621d6a343c67d168919e62dd85f88217042c4f54675882210241ea876c8cbf2fcc33e8bdc8cb716fc3b1464f9cae1cf476b450f9d1a3bc42878ebc8c9b387c71e850f1c4d192e32b86d7150114263639450887b) (ReplayFast.packedGroup 6 0x62c34081ef059618ec14d81df084208b422f82491d7908b60028df51b9a39bc1178e6a83bf389c70d845f03690616334932c81970614002875107660e842cf83a90b2e1d3406582c30536077c1168ebd1d523b6c08384650daa307a116c005048608b4124cddb1bfe01a475d4243800a001c6fe8ea5045f0a1c15586c917fd08b60028465045a381c6f182ab0cba014ca529272845b16a42cb822d1ae618fc248422d800a252c4a782870556370a0efc0051c4e37c47118dc71c6a1974232803129563514033931303be435c71e872d1c7225bc31e8d7283bf00146e3803100a6389c2cf85a50a7a367c566819b06564fac03b4185800a0ecc1d4862b289a0b0c0c28df11b8e38f40ef8d9e830b0ea4a26859f030a08b46fe92b708b64e3c6fa422d845a077c7788031123d08b6a26859f075236e46d592b70062116c0c68da3033a18fc3938d6883bf00c42254185875e0ea41ae80051bce001c6e18deb1b2e0aac367833b187d01ee2cb85a9092101a6143811680c3005c0c2807500f601a4213806104864f5c117406187660ea4161800502a6379c7058ef11d5200c403041858ea24e3400b806900f61d342cb859f07420ecc3a880050196077c1d482c30b4a14e40a98185033d077e00283b307420a6c2d2859f0a7238d475e850f020e115460e419f99ae314c3588cf2830b193421b8c4d05560e446ff41538496312a083c0051bce0a1c76d407b80d237e474b866100f600146e8875107660e842cf85970e9a387c018805301963a243198287161a1f3c35f823f04a60a94a128e8c819718ec3b686ad053212242fc407b9bf21d443a680751cfa387c029807b0c764ca43568e8d04fe4ac203dce1f000a37443a88e89050e4e3411640698b52167c2cb85a50cce2b34065834d0a7601d403493f9286a1242034c74d06fa1dba00bc069002e3a6c03d84551d8901ee00b8e9b00f63b5c034933b000a37b41d983a10b2e4f5c6c98e3f08a63acc2428d370532077c14281cd15e1032e3a780898cce1c7a034c07b1dae01a40448e1304be2f82044c00f002e3a6c03d8ed70ea21d3c0658ef50cca38fc044896f0c49022633280051bda1d4431f863b1cf2022477440cb8d5e08ec1d983a91c7e0b0c9b8407b80f63b140c280cb00d101ee034807b01970ccc70980171d3619540028ded0b3e0ea401884570816182c3368ef501960c7453c40cb800a37b43a8874d10822114980889d110219fc13f86c50d5a3ba203dc0171d36115c0028ded00623bf432a862f0cf6105c106874d00f6384c18d81070656032c38e931d1dd21f743f287172602182466986a31101041e00b8e9b08ae00146f680310caa18bc0838c8d0e36054c53c93391619054e13f867b0636115c0028ded006219543178417041a1d3438d871914f22104980889104461a8c17a8c071dd1041e3a68cd2819700146f687510e9e1d343218d2b0e1209fc26884f5102e39e203dc0171d3638fc00784570caa00146f6867b0e9e01ec33f831b0d9a1b4c77a82571dd101ee22b80051bda0154018949d1139005e007807b1dfa01a43a8874f07520ebc0658ec50492041c76b8669289a18fc9eb8dbf25d2054c3128d931c260d7498980170676518c0c9856d1201041e126825d049200146f6862f020e364c12887d311464d8477a84851a6e00146f6862f09063ba4145819e820f00146f6824901963b14393860b0c8a3ba414b8d37006a0a2c11083290fa635943d38106852f0924126848504bb119c759424d8b3e0ea412692b684a300146f680390e9e1d34111814d05ea4ebc77d424d81963b14126824900f63bf4295941d04b90936034859f075206b495b424981963b14124824d20de36fa126c59f0752052c95b42499cf209242308ed6849300146f68e79007a032c7628669289a36fca59935f1aca3ba471f8a8103031f5c1ad850c819701ec77e859f07520ebc2d28545019639e40c08dbf0a7a144c2938e1306ba0cec22f8c8a830301ec77e8731297e3b5a065c07b019619a40c041858e623bf20c0c1811df9032e03d8efd019606063988ed681971d443a7863f02a64bc203dc59f0752435c95b807b1dae18ac762867320a21d443a781530c7e117c73c407ba1ae36fc034862b1d8a00146f6803100a2066c23480770f1e1afc19982971c260cac6c4406980d2395c03d8acd1dfa1cbc39a8efb0fbe3b1203dce57000a1d3c1d0874d075e3b5c3278739266a3b1477d872115d6182c18c406980f6032c74d852700d23b5c32793350a523b12034c07b0426032c74d81550cee01a472b80051bda00c41d483af0c7a18fc77d8e79297a1f5c41d87db1d8a4c5c3de83568197003c03d82131cae00146f6875107661d3c1d083af01963b5c33586250c7a18fc31d8e831df64cec7748e3f05360bf41438c02819710d403d8e57000a37b4018874f0b3e0ea41d785a508ae18bc0658dbf06ae1ea43c8930122a20bec11140cb80f60d4499a407b8656395c0028ded00620ea41d78e1306aa0d4c86b8e9b0e3a1f743f1930106b652f40c28efb1d8a0bec2968223277e18bc76b40699cae00146f6803107520ebc03d832b00d2032c7098353030201ac74d871d0fba1f8c980835b297a061477d8ec5277e0bec69e8ed6819701ec3a8874f049201b41288e9b02a6032c76b845717c1032e72b80051bda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x440c44237887208da205c56d081512f60898d22807700ec40c44278b7612f217dc5e105f5095e21382568bcb16ec3dc45db8b921aa2147c3c3051d0ad61f582b482931d340a442f987860be22cbc2d31ba514961b585248a870f346ab4311800a0c4208ec387023912ee1ef86ab1185084e1ee8610806b00d442d8b0c8423186c3098213042212ec4a1454185a21ac4893451786c20b7c6ee44a384de1ac4463887680f7128c03d433d89820cf2287c5df03d914363b784d689ab16d437a854b16b912fe16f8da4897b17742b585f6855b0acc156909689771a0413344a78b9a3442252c6a50dc11246137934288c713a4a22443d9e2607347ce443b834a068c0ce8f9e885706940cb819d1f0d0cf62de833c884f070c3a683e12529108e2ea85db19b11086113826288171c1492e43b58cd220fa1d9c3ad143e288a1d6c4b9096628a21c8c2c702ae0b021a9c3f520ed0d260ad83650e360fb493643198036004418c4341886e179219ac5df04910cce1fd92b2863b0fec06a81e886370b349a043198bbe087c06881ea85ef0f4c2e0827105ee493217dc4cd02f214f217bd28b052e1dfa16bc27305824a4c21182988597177c959800f03d9090601880530d820902151c04f034601c214bc083007e003a12ec1ef0732077212bc5bf0bbe0f84926827129224acc0f68083001d094e03392f2849b013c0168070849316f426085fc8463059c0b88646801f003c1184243801e27ea117c00f136108b60078d1c843f003c1514125801e049206bc00f01ad0616007894682fb003c2534157801e18120aac00f0875041e007817c81d7003c97040cb801e4b8a04fc00f013d02fe00786fe8127003c3124029801e00a203dc451097a0ed203ac4f72621018626280178b6a3bda004c74d002e00241d083a9162100be31d86ac801300bc0308017001238ac03d83331daa4fc47428075000a377c018888c80f7380c00282671bbe00c41d983a900f60b0c76682ab031a2ee42b4807580ea3ada03dc00504ce167c1d493611d0a01d475b8455017d00be0048061002e0014017807b04ce2f8403a845708d20ecc1d48dff1d024d8416180931d7902fe1a081b513ae035407040938d9a02fa012c02514f62bb203dd3f1066601ec00b83330126002403a859f0b4a14e466540938752167c95b83490682046c017801700120ccc3a6876d0bea143c36684c1144501ee234845726b63a0474b8093085501de2fa8578805f00240308017005e37c419980751c7a1cc4713402f800a08ec133805f0062014c32b8cff005e0d7c3a4859f075201d47138469034a4adc03b8a6f0e62052c0d482f71ae9017e0028dc6805f00143178dc6801301ec030822f00c20024715800900c200bc71184631c4d00be711802f08b218ac70d8e3d00be024e3a7874d0c924da203dc00900c201ec2cf83a91c56388c04984670681024e2cf83a9069e046c0178349256d01ee004806100f64c7c715407b80c2002403d8e231c6a024c70f84a11981024e0028dc7041a38d471586510c5e01ec109874d02aa19fc44c9301012600c41118e1b0c92191471c8e2f0d1e333c4b686f2812700143168dc680f74fc4017ce2b1c46114470f400980f603ac0308005045a002410f802f000e4c6c1248dde805f00bc7508ec91d0a18cc2298606805f055c610400981d61d443a68185000a090c0048de31d923a2436b93868013003c0658043000a0a1c36a8ddf1ba2119c314886d0caa01540498897113a0024a10802f06b6041c2518d6d00f234fc041824d04ce370c4a087af0462365a126c7510ce20afc361422d80f60184002821f045a09346ef82871d910936030807b043e08b412184670dae00149f8826717bd090e2f88ea4845b10d40028243049a001c018822d1101093612180eb049909469f88266849b1b5c124c467183d090e10f80050ea2377c7508ec90daa18cc0188b0d0fa6228c3fe82d7054a51441d68ecc8197001412180cb1bc5090e14382851a5108b63e786bf045a37f410981550c92090a116c0531169087e07587510e9a061632286ac81d700141d983a10532123c698407b80c200140758ddf1d42399c31c807b04fe116c5d8860700a610f4742407b80c203ac7338ea108b601840758e67000a377c31c803d1d4201ec3a785970e9a16940c28eb7043e1ffc41e878504460bd43858ed109fe135417a874f0e9a1c4466386f71da1087e0308eb7000a377c31c803d0b2e1d342d28643292e3b442a0883d0f0a49ec11141858ea2167c1d4874d036a04640c286cf0d5a4a8c76641858752167c95b81b5000a377c3a6821f1d9a0614485885c843f1a544d38a22830b12fc25d85e31d5e3a12075c07b000a06140038e5f01d63aa432886cd1abe18b2075ce5f000a001c3a8874d08c203ac13f86951a560a9475687ff106a1afc10f822c81d7118400280eb000d090e756822d8e5608b20c2c061030a090c36b824908b200143a8859f144606d44d3938102a6379a124c0610486116436b8751270e288c1249381057e03b2124d3f1197e3a3425281531a9e03540da424388b208be002929e830b00146e6862f0dae119c018864b270e06146fa422d9d620ccc6fe41df8df6088a030ca8700c106169f88e5a81970a246864061802e00143a883b30742167c1d480610cd2061406580752966) (ReplayFast.packedGroup 6 0x174435744dd83b64f7c1cd8399014e027426e451b9a0602bc2e58dcf023e146a38bc087020d1bfe2f084c70b8e070c0f581ef04ba041c1d492f88d77011ca658dd70c0d10562478606865b1054493832d0d76263a371c5e104b20fd495a92af0d8308440f646bb8fbe249a196c98309561aec49d85b111e251f44af85e1134e25541f590c912d20cb41b4897f1c5204ec4a6895d059a1bdc5ed46bb837e17540fe81fb0d8225a4486830f12fd1abe2e989748cef12dc2f34419882e106425784b710a1105620a892689bb0364361821f03d1105626e81150b9623c420990c9015e49c495a8d031b9e047c28d86af126a261c33b897d12b606fc20a46af820a1abc35d898e8a3707741cc86c303d209740b5851b043d1b0e06880cd00511aee20d8933002e24b2357c5d10d5e07f44b346af837e07f44b2841512b11aa61fd80d703d119de08a85d712ed10563a58415083610642da86fd0d75137626e890c8cc717641fc85c703d207bc0bb859d0c46198c2e745d981a2510a2e7c0cb24f9146e2ce866289c703443dc44dd822a2624102892711e243244b444ab9312045608a87a90e2e249a08ac81b09c617642e784dd022a053c48641158f52138c2e785d909ba056c4af83f1029612ac2db81bd022a0dfc0e788530736263c33b835689bb12ac2db81bd0f52105420d84170a361bfc437874b0f66263c35484dc8b9f152c25544e38956173c498854b09c5173e25585491276138e35787a90956105c20c877f251602f40a5816312f1045635781150f521dac25584e3130625c44c78927131a15243b085cf0d8504563d484ab039617049e781050e3a206c37181bf0bb2045238ec7a90ed6263a357c97112f212d44c646778e961c542ab45cfa4b2212a255c71d12d212ac4bf89270ffe19dc2b8890d0b9e263c1a981f31275173e3ff86770a8a06f44b884e30b9e260a33bc1bd12e2138c4c185ff0ed626344bc898f0aaa1d2c2dc87c28b9f1d2c2dc898d0f8625e22abc41b082e19da255c81b12fe072c187813b09561dac4c6898f0dc624344b8895d0aaa0dc433e86f70bb21abc45e874689570c3c1e985c10396105c20c881d0bf617fc371890d12e2173c25885570d5e25e44388789095603143298954903b04ec18785c1279e072c2718415082e13e448984f70dc624344ae898f029e1bdc80081e722f1206e27189828f9b15540da46f389824e4a271c8f10bba09243e6856b12fe138c3e687a90ed61514379898e89c7138c40d8917124212d448c481b8f521c5e86488f08d87105420b871689c7138c433884f0d861ea43e68545082a105c86488e308d619f447646c389c6219c42787cd0a8a105420b891708d619f449044e38f521f342b585450bba138c48e86c311b21dac12444e38f521f342b584e32192239a271c7a90b824f3c08287cd0a8a105420d84df09c616d4377865b219223ba361c925082a106c36148198b7e1dac2fd47cd8bba16f43ff85f88f5325a438ec71d13191bfe20d84170dfd1c764bc87cd0b7e1ea4493871d03fe243496287ff898223c238ec7a912e2249c25a841b082e10644c185550bae1e9c42492cb10aa12ac28d80bd02964e0c38e47cd92e21ffc3e6898e8fff0ff43b787a912e2263c3ff845d12fd1ffe3a5892712f2260c0de85b90aaa1f0a3d4c9710f521f343ff47a9903225fc4c689710cfa0ff4209908b0ae21dbc22e87a90aaa23a240cd24f131a25c433e890d0ad225fc4a6813b12ba18243ffc98f0fbf4d5c47847db9a0602bc9fb47cd8abe0cb23e1c41b08321e9c2eb881d10911ee606680cb1a051ebe2de888f0bf11ea620a8417242a47249c791968f4f105420b867d096a11aa29ec5dd0a791e760758029086214023c2c04324c11d2600485ac8e534cbc29d471d83ea24ea33bc677106d1c5e33e846a8e2321cc41746ff8cee21bc28d46f38b72105420d87610dea4d32371c6e312751bae2ef85c10bf91b8e17b8926822b1d2c20a841b083216d437a8114865b105420d86f50b6a4d3419646e1924e104c47846c18b6a1b02361c6f50b6a1372360c415083610643a586f50d771bac40f46af8836105c0a7851a8d531bbc32d46958bc2284a271c4e30afa139a348c33b048119fe1738379026e2d0401444fb88ea13ec98846778832106c40d46718b7e1da2331c62327e6023a32bc5df045a07b232ac3bd1e5919461fb837d1fa9193e0b694750362033406880ea852f0c740a9423d8552016411e421184220a5a18cc211063108c610882308597084416542f784220bda311c2110c45191e1088646801f084400742438422090a326c2111ae508be108822e845b0844116421f8422087a092c2110249035e10880d6829308440a4417d842205f2083c211020d03ae10880ea81970844065409f8422027a0aac21102a902fe10880be812708440494029842200a22f8c05d0d2103ce02485f0807300e4079464b8b6215942e984b30f3919161ed870e8c870f64718462d8d4a12dc2d8925a806b01fc01a462ba826347c23091f68c5316c444d88608c4b232c4688805106241ca30dc36f17b514f6263856b0a7908a611488da8c2727ac0f641d1957e0a1c37140f381e60742308c5b10dee22e4419460986e21bdc1ba82f88c0f0f8474e460586fe1c8a2fbd463090211d427485ac8be30c5ca464439802a)) (q (ReplayFast.packedGroup 6 0x35418e8ab902d605942ccc64701cd08ce2cc8233093125f69ab897d15f22ae454b80e11b060b4c1fe8989104e315c1378cd90d622fdc4c383870eea459a4c3c77501c22ccc66c8c7d192e06f435882df1de61a324bed35715f22ae44bb94750bb205b4066898706f625f24c3d475017a261c1b78c7c930f0b4c4c48987104d26269a08c56930f0b4c3f78c5719b20f9c420497792ee2e8a3c6c4bd0f1a25ea3dcc5550f71261624a8497086211cc0144977a6ae25da2e6c1ff1665129e1f085cd223e129a4c1c72928d126060fa8ba292f3200c4bc497f819a25f62e381b092f320a418d464f8702193a38ec37b12f10a3e1e08361051e4d12090c387024108961ee87df015a075c073811f1279048611281210e3925ee1e28d768f7f13cc3df84bc8c6b0c7406a816502d6027c0734421848a357431a8381084125e61738a6892ef07d4599442181a6033c2108028844b09cc1124975906219561b78654874f0dbc1d345c7824204c40144225844a171a4b9c2d1177525c62df876b0bf925be33e9232911f1314447496d8e364492411c7b309790a061408822921f1784487466f8cde1102408c76b102125ae169899892d3460422f91e692cf0ca4076466f84a619ba4b2c86d1509258e870845f221119be33793f1058925864cd82d1133d184638d861092bf12dc5c1495d990a10dc64146638bb2198c066817d0b9e032c1cd80a70c4608b447f495b96c60b4c5a4495985a22bba4abc2791281253e1de83bb181124ee38d8bd08a3b054438d851c8c030fc449d415781aa0fd41e8827320e218045db894f254a4a8c0ab825b11b525561008b16929f035468c831c929b05440a78b7a8f1317443c4494ba4b21a9a4a4c3bd077627924a3c5d31951250e122826892830fdc9bc493d819e034c014493ba59e280c3b6493987a638040938622926f0cdc584493590d21fd2499c6b1059e18b2498c375106524b61f584a29253080457d4927948607dc52d455b8ab618a2492c1fb15a1248e0fb8a66924307dc52945158aca179a156c26f0a29037606e82ad1ea60aac7a448e38bc619d206ed10121720aa47b5405d80ba037242cc6d511c51c761eb88588caf05a438e454d87f2195a088c54d022123761dd88dc8c6b09cc15c403b8c6a00ea14cd07104e60fcc77283d10531128e16784a281bb198406e4619831e186248ec3e707d22d9a48dc3e51931246658984b7161d245e2e98b92921f041c0f6431b877a0c6a486c2050dff080c52945c7813e4a0a12ec5c70bc21bfc053825c92172a6c0fd8b88894f08e40228041094d242650089cf018a28aa29cc6690a71241e35e9210857b01440c982bc92071b8434046918cc21a42480c5c3085e1402390c7210a7d23de1c4826a86231bec5cb429986220a6247ac199202123ce2c893fa91e30fd41ca947d071e1022345c60f0d151c86265872091df1b248f5429584d60a54131481788be205a476c5b30b5e2c9a474c5910b3a1262473d39f11c647bc36691f891c71b2436991f091c3071c97b48dfa0be4e7429f48dd878e0f1458a440b8b8a102a383c59311c10b2638382c891b3131c29c806b27d91a5e334853e82931a5c0a448d789662892463c8a505391ca60b785e10e524f1a461c1c711bd22d602381b2913b0f7492646398cc218e43484899a77a31ac37a8c64912f174c515489585ce0d72448c5b10b5e28ba447c6f509c12236a15846108ae45ba439c873151e0d84545487386ce0db463042c9885e4552112c387044a0b22059c17310e5028e05180b2910315742b38ab090ef493c4dc487382d200a2438c9bf03f6266a436c6b11551219e50e880f840a26b225fc2df06c2203a1b1c363097d21762ae8cac90b72874428c2031371212e4dc82ef840226b2044c2ef0111212600e80110289211e99185fe908b157c37d87468f070fec12b40b3816600a210ec21b043a1e0a420c6b127711bb63768101099d20de1f9876d259d184e0b2811f0c252086307929c903f16f42f687488cf315c433c481d873228f240dc369074d1ffe354859b023e4ed23d4c3e70f511f7e1ee8df28f8702d496147838f061f0a2c6c5cb2586373c9e780a5023e087c35444ab8b1a03da08ac4ab28c5037608a80dc8de3045437847c3822a20823bdc1150ef51e0e08a87828f7319f43a2434587e60f44139834520e1155e1ec8556851f49643a58dcb267a160414747a987ca30f206bc0d71a5d18b61e5862c8f4f4b0c3498127014a08b435447898ba6335a357c5630dea0dd43b0461b8dee186a2abc5c104e2493401f83f90cae020c9594519a55e084495a44ab802a133a20dd2af023e4ad4a4886a9014a087a20cc67d096a492a20bc3d51e81045608a84ab040625a43d48115095608042d981bd0836105c1fa890d11e251244c186af12f2154420c872312be1c6c2ab85190f123a544388eef109e26340f387a7052d106625587a907ea0454100890d2892260c2a888f112f21abc2d99475083e02f44aa898d0d6210623d4c115095607dc49d46af8d5e12aa3c4c41724ee3a52360c3771a651a5e34b92c8865b1ac41f7921a822b045419689888d770fd42f086c104b1110e9408516882b0f8435d8443082a129a38ec173256a02d605280b500511b8631e863b0c0d0cb619686e10ace159448346e1865a1b842ae897e8d5f) (ReplayFast.packedGroup 6 0x24142f18575066e061c3918a8f02b639ca525c9c314cd28be53381fd1535270e0fd89c3040229a40fd89ce9387178c44889c291cb390ca1388e493ef2e543538b50931712cc652440b881628bc08e8b9d03f607dc519898b13b22e740fd81f71466262c9ae8b2c93174324525440b945e08bc4fb8a5713b22a5ca1f81f7070a102c4c58af08817102ca1f8ac183ee2a761f785d5166a2c9c590855d018a209425b86b10b212a5ea1f8a8783ee26e252bc9f7145e39a40fb81fb2192294a4fbca2f045e047452b89cf070a178c91d8385131629e4a1f840b145206d45d3891713ee159433e85e7111222b436f82cf16b129ee5d38b5912662e4a53ccb930d622e9a537c211036d295e517811d14ae273a534d0c915a1295e8648a54945f28bc08e89af14a307dc0fe8b16949b020c0144a2f823a28bc5c44a4984062b4251ec55d16a128be10189af15a128a62d985af1595288e21292bc935f190c4d74a1f8b6216bc5cb47678ece06d24d7c9c3287e26ba509c1fd15a127de25b84b9171527b64f682d1059a2d524f6cb85059e2d32438c3b3220d08be61c809d845e04744388b6703ee02741878afa913716c435384b9113502765008b6703ee2bec1c285e3013a15cc75140a78746494a04ec385025a4afc0d8809d014e02ca4ecc5e31f1d21c6117811d10e207f4101943f158521c65ad81f715e6190c4fb422f987204741178a8510e243240fd8201158508be08e822f0bc6224632180f4845f270c08ec22f023a224461c8d01189124a63b68838912304744488c39150a190c4944891823a2802420c8a513b1209616788408dc7185c6aa411d823a1b8c41288911812352c5e4489198e231fc4998c8107aa36645e44825823a224441290c90dc5224658482011515138e27180e8904b047450646e3823a08bc636459186ee1fd2191c383064504961ff858b01ed047611781250dc634044bf8c890bc632a408e872319661c6c3ba8cbb01c227b208ec59128920e8c1cc811d17b11b8e092822f1a022872316c71b14210dde434882524aa179a092c22f0c5a0494371837707ea494c57246e3a1920dde3218b16824b18b41178a1d112226e42f1813b0dc622042ba8125146603841bb87231456284451c86b10e36487a4fdc71b191d27e63588ca89123287444889ac86ef0fd41bb8c1b2885224643b83cf11221aec4dc48919466154c4fc89b90b964f3c08289f31476224451883cb111e4d2c3c049f9827626e235dc5cb279e1aec0ee462d845e080454d83f524a629da28ac5d309661452117c2030c5a27e411789fa90a30da442849fb8a362c224fcc22f040a2a2a117c62d045e190c4b7c20315f50c1e21b91c8845f18b41fe85e3060e08bc4bf877504062cd4585896f165a1c8c38d80e1164227b6358924692df08bc59a85912892038459083a307321ac408e8b1b0d1225ba4f2c5510aba2c8a4accc2b0e36302a183c9e5060e493c48643078c86080c4ac8205060d27ae2e98b20860f29445208a49060e293a4acc2cd12b127961019357040a294a4ebccdd0d6233f2117d271245a029c04e822e937f164409889ab82de06ca316c62d1401214638d84d48c5b2834316880f26ba21424cec551146521fe2b2855d199119fe3ba887e8c5b2144927943f0c5918de16689ec8c5b0ff41f3862d0b62081409d9467134a1bd45ed933106d2049431b899d003a19fa316c20513550c1e358862c860b1c4c01f80e684330c141838219020a09b40dc867b0a8a1d1a24dc2df07d61e7c24d49b187de2df24cdc3491a4e1d0a3cec5c30f39264611881230c8d08ce9e082328617218437e81130615263e0b38d94931b0314420425d89c609724c4c39b02052616232846912d12606031930d0211096e305844083cb33948b5400f83ca0f7c3559055130244a425d83a5001e0c5c204400f83ca260425d827504ee0e941ef80b10d564a4c2e48d6f01c244a45019055130a063c4c4946101ce0344007898d017e096c6a888f114be3a4a12dc37d016e098412d824325e635ea4c6c18f0af62a7c0ce8fb8801f050c02284fd001e4af42ce81ec931712ec1d283df081125ce5ea897317e526260f28a031c1e26124c3c011027d26064c08cb6930b079405886ab13022ae465b946107122fda2c8d469167e1b0a117c21f0b2616440f681eb07460344361822f020526060f282ff07fa1dd24bfd47502da17641bd897e91870f6c54e42ed8ada131c4c1412385da048c47f45cd8ae649aa292c8c30c8d108e4c08b3287930b3462b432f859a2eea15ac6471309079667c85cd03ca0f5429291a717ed07965fb85250b9a0f541c48d9d1b3210241f1898726ba37bc6178ba318ae325c59982cf04de0f24070897719b2108c86a8e33018a03dc15a832f03c9261e2e683d50a4a0e246ce80e112ee30bc63e8c57192e0b3c1b290d48a4b17344c4852507ea494c5fb480d930e29ca3e3c1a3032e3fca292c9890a4a00843e385790cde1c8c64b8cd919e233346a183408f8f149418e80d50bb205dc2cc4525985e17344c5898901c231f44bb90c915720f0c64b8c5716660b7c167826f0f8e06f4719879f01ee203405e852504b233c24c4c9890b99262e2e683d51b3a2fda4c4d0c91c29261e5a181f315bd25de5e08c568b9b32dc67c8c2f12ee4d5c2e6497d84f64ab24bbc97d12ee))) (q (q (ReplayFast.packedGroup 6 0x16cc5e885510e362f9c5fc83eb05be174425b86b10bce3bbc442879f1769113628587230eea32ec654844d1911105e03085990a36178c1fe8775082e05241018b2c82931d342e181c50291105e070850b0e46178c1fe8775082e080c59a8b21089b1ac438d924681b30e6c06c441b8b32106c62483d51b322efa20dc51b12dd05262f0944902de15b4263853b278e345c1cc86730291105e1018b0a86c3304465089331955018603084171461035e6e7836102ca035c10f436187f61aa40f6811f0c26166c4c4429186c2179a0eec6291475018620b81dd00c20e5450e406183ba018420b85cb14661e2472e84c5095204741488a3b0a2e2872148c4a9023a4abc08285af115228e43d989c31229077603084170b9616bc20d9449148e51f41cc811d249a07740828091052228ec50886fd097d0a464f98a010522284220dc3fd00c2105c2d78a33083604742268105255e28041f38a3b13e2186a226c44d07ce2802226c02b129e0ff42d789f106de22a442b84028837018420b8e5d1466373c20d848b092228ec2268a108a2f4f3c26fc105002d12a62c68a1c892300ac506448ba23205b43ff44178a3601821b0c7b711510a4613782cd07760d844bc831b0a2e20a437787e90522181a063c6fb018d0d0e2a8844c824b1c6c585406191da0d0c1018061024a105c50b83951339105e2a38a33072a216a092c06114620184092885b072a28cc2e8848a824b01841a1885b07660e5451985d10bce22143d98125097a04721a1c061137104961ea91a713c1031e1b2874280c301840638599023a0e542f181250686105c6708ced1cba3244226c3650c21105e0898e5d082e325467a836514e9105e08984c5002e08ac64d4125872a166408e83d5082e36645f6855d0f122fc4226812517cd11361158c98824b12dc2f388231109031e0308599023a0e542f180c713ca0d0c593812515e10d0e2cc839507ea0dfc0b68f41073617341a14125965a2cdc58586fd06ca1c6c45c40c787aa366457240618b32049408e80c7040631242268caf28fa080c0898cbd1966151c030444d823a23741018caf037a32f46448c190e962184205c3eb05be124215bccbd195232ec4998c18824b16640638203024908ae16f83650f19049608e8125223251d4a3e859d017a31244a38ca9195e32ec60c8cb3096e044c35882cf0a8e13142f38377110a22c43dd87b30dba13cc26f869f0122288a092c11d078a06f4624822b28d2512405e83e3128e32a46448cbb183212dc16f86b1059e09bc092422b989232ec60c82cf128e0f140de8ca9195e322465d8c191966044c1f582df096e1ac41378547098a179c441888511124b2c34687b3115a162c26f86df0952113464f40c78b32031ca3a947d017a2c5c4f58b2716422bc459a8afb165a09bc25b82d307ce1ac42a38591056d031e2cc80c682f70b3456940c7964e2c5c08e83bb1dc227ac5908af1166a2c2c57d84b705a60d842018827105e1fbc43488250bce02f42a39469165900ae01585af0816031c0bd813b0c8626940fd89c882f7102c063892114a9031e20580c70276212c17a840b02b6031c09d802b0b6616c459b80d5083a330a063c40b005616bc476864310ce0bd40ad8baf0c86276a04ac385271100ae04e802b0816219a015c2f50816056c2f1809d1122035418e8021011e0a944cc822b02f608b401580ab0af21e6c0f387750d123de479191c9242a01fc02d80c70f5a1e9404a820104062a6433e8a9084570bd4205815b0bc6027444880210f12190c3ba822b0cfe243448c89af0bce159c2a88a94845724346598955045526be4429259183229a41008a9a923324641008a99096e2a4a205c9af08160bd408e8599863a05940b58598935f50fc4cc809d12bf29245c4440ba87e216c04ec40b21920bd404e815b175e29dc1008ae4891728ac4f98a3912be28ea205c09d05ea056c5d789e0813b0f3c17a838508160272053c76d08dd02764cc80a705ea47f453d809c88174e2408e40a79a02266417a91fd0816122c4d780a71751122e2a781b4814f29044cc838517322d1c053848a9483516c4cc8ba705ea47f404e82cf09a2102c4cc850b0e46178c5bd871b0ae6443a4d7c2f5135e47f408e49af93322d6245cc8b91da52666520899903c226ba528c64701dd2906528899993320784a1f89d9a19239b24ccc1fb03ee294c4ec899903fa07ec520935d153529065288999933224849ab89991cd124860fd89209333178c1c28a5713320bd48fe809d26ba2b024ccc1fb03ee2a5c4cc864314812a5e0fb935d15e129a658a86a71625295e24583a30ce904de1ec8387026e0014a0649578d3e007c1494137870e0f641738d5d12ae30dc09b8028949712dc65449df89d20a4a4eac2e7186e255c2e349178baa245a4abc1c912ad166606a859884f30b4c4ea40cf8bc620da047c279019e11cc050808e920b03b407780d30c8d20fe33e89de8aeb4bbc41f42b988a646fa115c50b0e464e6c2f18575120a489a0bdc17b06f2358a0bdc245057205ec1bc817704f208ac014472197561c8436486cd24191c8690b86d3241d1076076848901cd0bae390853a85af03541fd81c504e60f5c20e80b105d60b5a517cabb096e2aa209ec4c70279270e25b8a2a82b7102c08e89c302b62484525415b938628bc09d8a670a16) (ReplayFast.packedGroup 6 0x29e04d811d14b5018638d87448007000c009806107a206d46cc8be080c3038c001c0130bc6000c139806107a212ec221400380c2029c00181190cfa12e42b281f70026000c2d989170a2e179c44488ad0db22d1c34f83890162518208cc00303ee2e9a053c565002601841e880030b66178c1ca83f51b0e36643c486750eda0d7c5fc84b90cfa179c44387870e8e1bbc82a4061814e000c0e58013040607dc4af8cbd00c2192c65440e38006080c64f400381c6000c00985e302321db423792cf074a08da08cc0e30006178c3b6846f15c9038e0098a03166a0464009800301624154355912901c60c5ca304119802603ce13984ba81c7280c3a680b120aa172435582ff225212ec77280e128c2101413a8389291a03cc34480e7002a004452f849901c616741ca811903e2279439045478cf61b6225fc4bf0f39000e009924f162e004c9278a130026493c00144918b6a12422a0c37b13a914762ac851c856b170c15a430b878a0c2a29dca3f101913ee2da888e896716d453a441d861218021b0c3bb06c104de0968136874f16dc5e5421987a61aea103c5451309056e1dd83a681d3220454f409b85ea056a04cc48109f5000e009863503c202c4074875304fe063c2f1877301c208645898207161e2bcc3e486b10f4a3cc404d80030131086659a80e90ea6178c3b980130c6a038457d8541164107763588b2081d303a410180a7197903a659b80a79e0e004a030c6350239004e0098061014e07dc5ac40a7802603a40ee830f15e1004e10c81f701d2004c0ee830f1371004e07485e30966029c25980e907120774030802b07aa4e24009841c896708640fb80e903ba0c3c5724219843201844e7433f8ba20cfa226c56509721744773840a8433086407485e3014e12ca221c76d0ca508660308219174d107613682630cd6176c340401387aa176c11c801300220104a254219888607742e280e907aa11341e1830f00c2178c5688b67037a09bc16784b30712367433a8b7b07c60d9416f8e170f621e8440287870fe608643778769083a02f44128b92896701845a3444381d20f5403091a7168d077622181dd13e5110e22190c901d1110e22181f703ba2bc2221c4b303bb110c0ee8a30855b06fc50082ad14210a462d785d10521145e53c8b6683bb110c51284430aba018401585170a7607742a343ad8f0e21120eec5d5075a07722a3c5af1416281c76988cf10d2145450245178a2e110c030802b139e28341d9855d0baa4abc08285af0bce221444387b30f0e22a45198a390df619f4422873f06be0d9438a92af023e4ad405a865713c25004508453b9382273432589c68a2f110c0308a87139d139e2738b3b05123c22273d079136e442a1f6ca6f03710ab61f682ac888721fc07490c9088603a42f1876d08de145c2ea81f709cd145e07484430bc61db4237802b0e1a018422681b50d121a1c5d486f7246d139e5708ae311362b6a221c0e92192139c0fb84e701d20f5457291a70885139e07490c900c203a41ea84e71b3a2d1a273c02b00c228a45ba8b9916f60d9416f8ad1174e25ec403886909162e4a254cced0836326a221ca9d15f5106e37d836513350ee6221836187ca3c3a117c381128503a60748a1d00c207f44e780e98836373c681811f015e018420983b9045e3044a1c9357182e00ac6008861119e21a42a780e9127a303c60a84b706c1124637e88612696139a117c4910a2e106c9ab84130772018401584a9045e0d840da8a4b13150d8620d841307720d8403094390ab606d2117cc69045e318a254ce7b1972329c623885d09510d861b08c428923106c681811f1b9e02bc248451788364d5c20983b900c250e4681811f1b9e02bc0158b69169a2e045c38b7f10c2233c434854f01d224f45ad89331709124649e80e6877307f420d93570826018401583b916962d545a78b5716a2174c25b8a3d0c510ee620d806108264d5c0fe8a1f1c620ee4681811f020a373c057802b01ce02f449e84910a8e145c29d85890dfa0dbc312458996e22dac117c933045d153e25887668a8f07f45c88ba516ca174c25b83e70d6220943fa8e3b06ed14ee5ca8b8f12662d7a28bc02b0d4e1d644fb86fd16e1048e0b38122897f07240f844b380c22d62254c3ef059e122c49a898c889b0184226449193da256a245c5d30ced11360158b748837018420d8b1703ee2e2220dc1fd12bd07c62e185ad08e61e720a4c56d098e17840b7853b27de19cc0e2874d1a2e11c405f91550e520a4c0f883991a1d01860a480610bc6106c845830f01ae1db44f884c310e1106e0a4885b07ea238c20bc38913c1102e1b2871b0f710d0e0d68674867f153c44d416d87d60b7c2e883650aa21c6c24d833f0b1223f20a4c0610056146c2cc811d00960524176816d18a60f1c3a58b2d192a30ac92081bd081505b6030802b0b320474025814905da1e242d88343191e187c2598c8c8097170c88c94750bb205b4327859d019a26440918233005203ac025414980c2052420b82ed19e9105e2cc814918b6047428d850b0e462cdc6198cdd193606f42d983c504de0b7c1f583650e36080c65e84170d1a394c1c48bfa882f220c28a8cd28293106c03085e3082e11340a4839507aa36645f841498eea0524659444d8a161c8c20b859901c2047428d85e3089a0f546cc8ae5037a)) (q (ReplayFast.packedGroup 6 0x1dbc3868bfb070234d2102c4a701122f82051c0130136142c13e80a313c1080e1018cbd256a129c5ec80898026142c6ae8381016a30dc1278089045d080e04d801304fa142c5ec80a387ee36bc96980a28403000c67d41fd80062fda0fdc003174507de0018c2e83e331d44288c608027026c9b980131419055e2a5811da69613ea053c0031469006e09d80031432006c5164065800631f200dc00310a2283a009c11d0036026c0098065025e313a00dc11d02ae006c00980a7013620540328105025e18dc0fd411d8026026c053811d00cb17042ef9287103a493200dc013014e026c2e082f7102a177c3a982f507ba055497287df249a006c0b5831700ca019c0f881f7146107ee1e386f7077232420fbc62d06de13520f8c50b0e461c3444c8405219a40cc8f08511244606bc4ae833122d107060018c9682b3218451640a79402055c0538a3a82af004c04d82f71439033e05e88248027273c0ac8013019e24742e081c125ca0ff44f881590b82004c067891d038215c4972836f078e1d2c20189f3104e055c15641c186de0ff4518801714d6041444e89f082db155457a41598006272c0018013019e27fc0b681bf078e1d2c4fe88eb0dee0dbc51380c525ca4f7c4f7809104de0b3418d861b0efa209c414857f0d461f043f7868d0fd2200c0e089b127720b8c170828d02b21ad410e416d80060bd43a9870d19ca27f4516836f0836283c4ee80df144e0e0492f4157a7be04bc09180b502e206ca096c0031a8d04760828016819f28040678013023a163c082830f002e28c208ec0cf00260f1c50d811d142e4b949ef89f113d2024413787ed05f104762da8a1b0b8220cc00b88cd020a1fac943924d01220f744f889e904de230200bc4c50a96005a067c0031432272c1878a2d0836283c1f8892b13b902de0018c56802728ec5008013014f28e48458a3106de056c37d854b10561e1c3a3867d1449004e50e8a3b0b964f3c08f8dcf00261dac32d884711761042009c003061e339c4648012813b000c65b409b800628da015c0031945004e0018c9708362e8a001c09b0026000c015820503fa080c5298a6715664d5c3218d0304ba51f455e8a8b020a2ac454788730965026e0098003005608140fe81f114cd004e015880f000700ac0018013040621da015c02b013a0bbc100809b019e00840f88ab2813700ac04e82ef019e047404d802b013a0bbc10081f10396029c1e28a8515762aa45598a2f14fe21b42e9947d04b209bc1678a8f017a0ffa04dc20103e2026c2f180b107a2361c9cc829f04ea2acc1e888f1016e090a08ec02b0402027454d40cf8402248a04ec02b025a004c04e8d4b0006278204ec00303ee273a015c02b0b6205b40678219023a212c0fd809d0956008457e8b010ab6055c58284b9091507ee08e884b04360c7417a80d5060a294c01087530bc61db43cd8579033a3ef208eca5303f6212c11b811d05fd086e4928a5284332c5c067c02b0432086c3a980ce8437086410d8a1d004232cc015924f1976306419f8c9e843308ec8648a2b11ae08ec864802b02da276410c8a33112e251408e423ba49e00ac3a982b71891086e485816d8a2e000c4dc412d80062872064c06700d64f22015c12d068a00ac2b2855d00064d5c58b8a53165a2cd40fd8a550042096424c8afb017a03341f5810726ae000c5298b21096e1ac44f5856706ee1fd44128af115ca1aac05b402b8056157401580030ba204b41a2935714a62cd40fd855314aa2c8410d8b0902da122c2be851d10aa22dc064421b80060b5c04d416da6ae2cd458488870f0e03262058b1a805717440968345147626e450e8a39256a4abc1d98105052226b42a98151249e029401584a713e628341e18a2b0c5a14541b882df047628c424580cb0afa1604026851d02da21bc43a88551006204c45b8303048e102c716821b019108ee1b881511106221c4058787048e38b411d8db313c10a4695781050a160c3c9ae8e5d14620a44506412d825a1594001858526ae432465e458594a62cb40fd947d14a915964dc8a1d146608644e785171cd10d166448a1121922c2a096c12d068a157665e8551a1922cda1a2d357162e0f546ce8ae4825b28ec4dc8a1d076604b4506935d0d82026a096c551255e0414a4892b514720a44518908b135a07ec05289cf045a04b45158a0101c21ac43e3837d13c1055e18e89a70b3e07141a281568ab7154c0f8454f85a627ca096c3d30f4d00160e1812d06f6503400289408a2f493c00945158e3640dc45e80c689c725ac4d440a38702263c0518171280112e6442894b15cd12ae493820103f62b1224fd2891b6e23121c7c38f0821126e3358358824b049459643ff85be0fac1ff858b0956161224cc3f5093d11360fa8b9888870e6c76544058e3632220f4d2f303ce019c0f44317843e07aa0f8c00303e2047454582d785ae00aa0f8c1f100062aec55485b10ba212dc30f41f1800607c418b8003080a16cc2218abd07aa000c2a88abb1552122c444884f145e142c2f185791546113433e8437151e11ac2ec8d9d084a4bcc34489b28887000c54d44058006294a18bc0030dfd0bfe00185e301ea2b1404e809a853302bc27142378b62490446788691642145458d409d813a02c414c40a78136029c0fb8a4283e34d5c55e4119a7362aca071c1bd0935) (q (ReplayFast.packedGroup 6 0x6fc66b411d8406012e00180f3001e02543b8821d00ca1664001836f043a003c08e804b02b2004c1c0832e823b000c0968723079244aa025c27f009503ce09184e5102a1c8c097811d0256177c079411d902a047440a83190ae24bcc0d4412f8246205439184e5063231fc979812e82b71bdc2dc84a4824702540af815b06de048c0fa8205173212f43c6886b072625d2102c2d30ae22e4c2608b8d0aaa12d487d412385a60dbc56883e90caa209c41587ef10161e1c1a48b0b02462c9c37d816d1635048e0918b21065a2bec260890483e31c8c1a0415b84362c2204ac00302b633c40ad809519ea07c411b815b0406139440a87a90bbe08142dc861b05a2314a102caf705a20dbc53580f31645056e001809502b633ec0ad81f1012a081440a85df166e1dbc269822a840b056c04a823b02b6025459b415b800608dc0f88205043a081c94488d11062056c617863518ad08760018422840f000c59942058e9608dc0f880950ede08140de9289118a232c4688865106212f40ad81f5040e205427284d7045d081e5cc8b670ae22e4c5c6866f0aaa0c1a102c0950ede081440a84d7043908165788095046e07c410384c10409081e56883e906de2c9c1038a6b05a22bea11bccf3046e025467e422b993608ac676423b83ea2ea211bc00303e2025467c8b352512232c43284bd11a220c446281bd0e96057c40a84e50a1a08be405836f0776313c6488ee126821c6c153421d964e214458542058ae24eea0f8c095190231e40018c7d012a2c2410d88150a1a07c2079c4c10cf10256001800f012a03cc5848205043707d45ba420598fe31e418c88150c6a4bcc391812f98c230e40708c6f18e21c6c358868481e703cc001800f0ae221ea079c12f02be03cc101cb2d03ea2e72079c20301e60812103cad1164e106c585842115c9081657d81f516cd080e0ad8829105a1ecc45682031642106458d4203897a11320afcba703ea2cd2097c003001e0c6440a86350e464bcc09785710352057c66b8ccb18a606fe20c895302b5057e07081bf1882312c0af8c4c837f0b440ad882d105622b43c381bf191a106464741bf8e36102c1259124835333cc6688c9919b6057e38d8340825f0eec08e812b19c22cb464a8c5302261bec16883b8825704ac5858afb164e0b44051412b8256056c620822b189d04ae414882b0f661e1c25e8c910816332208eccf3193233ac1158b34812b3024001800f012a0c6440a811d0ae230ac5788c0b045630a208ed2f3184a30ac3918c2112b20d0204acb5903ea2bc2044c08916da1bd45b940898dee0c42036c0950b820014519806d0111029e05389070d7a457439a9234814f1bbc44586bd24261cec8af406d800a28cc0e180950bba17043a692c5256a11e42d684cb21160f8403686e10e1e1224338406d812a0f840368671256a17040028a3309124b12036c0952116057ca3c8005146615bc2ee85c1255e029c0d483e1256a070c3a692c5249e11e42d684cb0852047c253806d07160944175406d800a28cc2ee856f07021ae43d780b51366019c03682c513a220fc4b140a7812a0014519856f0cae06da04ac12b249e001451981bf025e029c001867b036a282408e8095145a0eb446541bf8256422c3ba85a128f2240a095c005146604ac097c12f0ada081a095c003040a080c9278005146633940df80a7a8fa291c09580a6837f0d7c0df83811375081e6e781b3274e029405941bf8006282450c894913de272c51a8095145a283c49f81bf0e96232c4688a6b05be20141404205840a080c0028a33040e15b408e8158840f000c1028203000a28cc0db81b902ea04bc62f8158840b1dc4101c7750006422c20a93230c5628820f2c20703ca25a422d918c83cb119c745415980061c340f2413780063332095c003143227bc16689fc823b000c504836f1431035e06b8beb0dee2f1206bc6f50df62f1a053c003141227f450c8a35141e37a45164095800628240ac8a34811317742b793048027000c704400581120f6400980950009006e3888402800b02249b980d7014e0014009801b026e1c72002c0d701124dcc1ec801304e6001400d80a681af4d7404440c78a9604746894089941a022418780130136035c2c7810505ee031c09583c70dee005c6488b9903b70b7c1b28801069104ae2548ba881af163c08f812b07e61dac32d91631176211a063c58f020a0f4c8d3830f10a62fec00b8bec8113004c04d81db01ae081404482030e362dec64c85c107d2031c2cb8c9125ca302a102c089080a080e04d850b01121c8c0ed87530ede1bdc924870d0ae2135c3e6922683b7022404d8a3b00261e0c4e7908b1422106c51840c787d20dbc428801714d6326408282d3249a0f744f340a3818e1d741b040898406004c04d81db01121d4c386876f102a0dbc37b916b07022d1c51c809b0026076c04486f704060fa41b780a30ef227ca101c0130136076c04480130b8232bc00b8bd9020a35741c09287249a02d41cd8c3683b70fdc40a85c1211604bc2b881db27be1dbc1ce85fb0b3614049e286490e164a9469c40898406026c40a924f17524ad42538089168d080e51c820306de026c1029287256a1dbc3868ced04331bec2a59225035e45aa102ca310406028c1f4836f07761bec2a5854f080620ac3c389c50e8e1c5433d867d040a) (ReplayFast.packedGroup 6 0x4dc0398c9e82ab04dc0398179074d038ea3e84e5063251a40b789bf1306033446f84cd005226ac0db80450716099ca59821d0a7d027e09b85d90bbe0fe40f68177013e235203cc6a507960f94169836714d9009e33e8be10cfa13940a9818f01c20e9c0f08027224e0b4403c87950415009e0ad831902aa205433d84e50bbe038c9ce87230342099c2b7816f05da26ac1138027028d038e0ad80730ede0f7c18c815509ca19f40a988150cf603841d380e30bea092ca24946905f60e9407292df0d85092e64f82d100960e1c86840e38ede19f4071817985a2327a0adc0730cfa13940a9881501c20e9c0bc815b28d21c8c07691250e62449c2fa910c82b70e9c039867d02f213940a98319102a063c07081e1019a056c03c87930f96082489380e301ca17d4788910d039a1cdc3988f9b2246449407585c71ad5038e2df92c522021c8c071417985a20b3c60640e38da21b5c88e91250ebe1cac071415b80e61dbc19a40f78da6449a071d2010dae448a039c77f02b601cc33e80bd06a60bdc1d388fb163633046698c21125a3232039c15b07ea01cc929877f017a0d4c17b83a702f2038c6308c71190224b458440e382f2038c1ca815b06a603dc64d8a8f034a182207bc17907860e9c13782cf09ca0384071877f017a0d4c17b83eb05be092c59b89d7037a38cc07b424b87860e9c13782cf07ea01cc92983530e961bdc17c8429118a1c3471b8db682f3038c1ca88fb02b60fd4039925306a60bdc5788c0b181230cc53f842906ca1abc61440e391f6056c1fa807324a60d4c17b80e315e2302c6048c3312b20d9437b83972511038e1d382f706a64a2c0a583f500e6494c0ad88fb01c61dfc05e817919ea2cb44968c9482f301cc272815b01c20e9c17b83532516052c1fa925311f6038c35882cf0efe44541da90f50e46449421b871b1919038e66b8c8f19ba2c846388c250e360d943a580e282cb449436a920282b701cc1be84110efe03342a685df2232056c33d867d04da01040228aa3089a03ba0adc0731b3a0f442ef911928fa0fd4929835302b6332c5518cd3184231bc2ac860882b70e9c1a983f500e6494c2ef91191b3a0f440b2947d03d2139407082f702f212d42118c79185633d459682cf02b505e666b8aa919ba31c461285550c1105964eb86b1049621b46388c250ad21082039c3a7094a1264272928b0efe05e41fa81e902ca03342a6817701c21a2406883fd03c2473402a848b0416130432387cb23e23c9c3c9845300e5122e0ce8fc1008e466c2278be082cb05e4272877f019a4a2c1fa83a702ca10e416584990e4603843448bf10916129633e8be089331ac45f3448b9f8248c40ce939a82cb4a2c3bf816501a21304528438f90720e3a0bcc4c10efe4a2c0bc80d114a1122602180ee889b17d421d4423898205621d3c3a7084610a62609268884710a41fa81e909ca0d4c2608c4d18a6316c62584b5086e19f48d9868924a630e495386f723710e9e21184e5150a11341d3842905ee13940878afa889b139462743a789ca313421482f709ca2bec21184e5150a113427287610dea12244658865074e067ca3e8c4118960dac33e86ae891311341e685b5023a1514214877f017a108c3b086f5118a232c46792cb10ca1e2c1d384e11a1607542c38583095a12bc25a848906d61abc02a8862891304742bb84e528fa30ea226c42906a6139462d44298852177c22681ed09124aca226c4e50732122c718844c891713942118a848913108c2728a8509ca10a419a876f0a3211360ff8afa885313946244423884615bc08e442389ca314c626831925e6312c25a843709ca314c40a8c4109821c8c99f42ad854e003c15644218cfa18221d8c60b1a410a6e0e380d30c8e002a037c00b00de0ec41cf801f0d3e0a6c457437586ea1d5220fc6f5054d102e0cb8fea85ef0bdc205809a8837068c8b2440b8eae0bdc201c00f0ed90ffe17083c986e602721e3c22f060a07d419f43c590b2239c36786d72451000e00183c114d90e4e22d839284ab1d341ed88f907f2177c0e285bf05ce187430a86990d361c7c7558cc30b5a1ba42678357112a00741bc8254856b130415a4003800627fa1ddc0031add0ee600189768767000c4b9400f8006003a03dc00300f50eb6001865e8727000c3184377800633921b0c00314c50d260018b60868b000c62a4341800633da19fc00316610cc60018c86865f000c556432d8006339a104c0030411082e001820a862f000c5bb431180062dba183c003173d0c160018cb48607000c60242ff80062a22177c00318e50bae0018c6685c7000c63d42e180062ae216bc00315690ade0018ab6855b000c4f742a7800630b214fc00316a50a460018c26851b000c539428180062eea13ec003176509d60018bf484bb000c581425980062b7a128c00317e5093e0018b1c848f000c622424380062cba11dc00319c508de0018aa4845f000c5d0422b800633e210ec68b2551086e7219262840b04d4382850284074a940ba8a82835328740fc89ce82bf1704938806c82b310dc25a91b6825f047c18c862282571d3c3a880928247012c04e411d8b7a1bca04ac98f1209012e0018095009604740078c77165233bc1b79289118a2344405883103ea0c6c5cd8c51083e0c74649812d10f10476025811d09ca31e46298cf31996))))) (q (q (q (ReplayFast.packedGroup 6 0x46ca064c0c9197504762c99488822349a4a3140cd819a119c44640f392762fc2071c01b19bd036600d8cf281ab185c08a40cd911a116c2299172819327e462440a38b2a4f4203dc5952729016e2b7801796262cac00d807b00b60b5c06684c126ae0a6400b8a6480b7006c02d80a30486137418340a38036104c00d857100b6142c5678b1f102a0c6464c92f301922c6202dc07b0036142c1fe8017014616fc845857101e608142cd80a88037016c59a81f50035033603d8a4e803733445d3822b0036016c1fe850b01e62054285872306324bcc66d843719320da438d9143070e2fe200dcba7157607fc00d405b8456016c0668545039601ec1fe80d519d6036495a92af025e2e9a06cc4c50c8631fc28d8d0309be2e9206aca65066a4d5c3b740cd80b608ac08e8ba681931c6c0f8405b839601ec9ab801799fa2cd405183e90c86016c1fe83c118fe0dbc63f86f7098238c42098d0327760e6c1cc870d020a06bc0d5801703b633148a58c9908a60d5c3d5914080b7190c63f86f70612142c1fe8a7d098202bc68193bb020a005c557813909f213dc93a8aa1154e1a7c1d88dfb086e016c3be40a384860b5ca1f800f07fa1ddc63f836f082608ec38682191a0501ee00d81f9174d016e2209067050a3c6a00dca3900b6028c00d83f904ae2cd200dca3900b6028c00d8c99166a05441b3818f0ab233ac38d83e114725244285872307fa04ec0938c7f071a1b0c64e91571fea3d7440589130bea345445b914d228601ec3a240a387fa1dbc1b9855900b6063c28583fd0146032464c871b244e45b41c68b35027615da064c50b166a032456b40a38a161c8c1fc850f21ae0d348a2915901460326331857681472c7c21b8b1880b7006c0c7850b07fa090c11d800f07921ddc09d8663068231fc64c838d0dee016a00dc22b00360fe459a855704ae31fc0888cfc803713942628c9912362cd462c830918620ef4166836719b6175c00d851c80b71c6c8b686e722d500ae2ee856f1031008601583f500b600840f480d5001e018401380ed01ce12143b680a280b7003c3b680e1077200ac00780271b0e1044893805b23be115c919807f247a0324130908f050e07da064c155050101fe1d8935e80b7032497892fb076248cc369923c8057003c03080270ee6016c1dc80e102b2449c066924f005612d4902807f0d3e120c04b820712a223344568547235611849194097860a0b441a2407f801e1dcc8938061247a44a4369923304c20ffc8b3405b801e1dcc15283fb01aa056c95192a502d609cc160839127e2036413f802703c202c4894876501c63dec8e98f2b00b601fc0168123012d03669f8802722521d9406c416b82f20184103808f001e080406a831d02d608b405580e682f3035405780e682b70184193839d1c62056a0b5c5b902d5056e0ad820682d70b840fb809d00f207020adc2e103fe02720acd127025b04b40fb402b805608dc0ff824e825b0b3c169824682474ff43d140e38da6115c8ed40d9a1f2115c88d40a38af249e2030c0610b320382030c0611a02028a066c7730259018603080cd0146038452381228147018405183b907f6035418e948301ce02ac10f40a380c2003c3b98027014646ac230844f2466477ca59866928d21102051c061001e1dcc8938027014648cc23386d3240a120c91e40a380c2003c3b9912701464f5c7e680d91e62073428d820681b3123c242923d0daa4812066c0610146003c06680ab0142087c06c93c8819b0184051800f01ce033406cc6c3072a0fd43b6857301b2103a066c02700c2039c06a80e107720e541fa81e9014603342188572819b0fd4007834303da23a4066935f07624e646c340cd819a115c227919a819b473423091768147009c030800f01460e54523816f28d2260c3b983b901c2034406684cd244200a445a845f2355028e03080e3001e1db40514155859e09f2051c46f1c3a104430283ad0145038e03080e30247146c09140e380c2003c3b9802712fe038c0dc9267036e03e4098816b03ce087c361864724f24db4a658840825b0ecc89340e3870e0eb439180a3825a1a2491c406180c215bc40a802701c60e9c2b8831909ca038497980a30ade1c8c1688155192a335c20c81bf116631e44189373165a0efc40d415592da323c21b81590bea477a051c2d10d62067c0a98cd506d21c6c3dc8851014622fc66e8c71106216fc938881b077e2c82030c02700e6038c1d382d1102a1394030872302aa067c0a985551a81055627280e1221a0c6403092f309ca038422a90f482a71ac46474137a13e46441598f6081c7205403983a709ca009c2de84c1258a27e4070872301c612d465440e3a406027e2028cb280c315bc071402782b604dc01383091636027c0aa807300c207fc5514061991a0da418484e502de012c665872301c2054c38d9165070e2f82013c09f191a04dc1d3815b02aa30841de811d0a8a05e458d8369103620ac3c381ff154605bc0138061199505e609b83a7184209bc04f8c8d02b60f9c16893570c86334c63786a5051d027e09b83a702b60f9c16884e507f24acc0a980bd013e30849dc87f3105a2054551831b03fe0db458d855718dd05560aa81370bbe07ac05e81ed07f20f8c1d28399052e01cc1d3815b191a0cd4718876f16360efc40d88270fde4ee425d8c2082b7) (ReplayFast.packedGroup 6 0x336066802682b326cc01341258ad2009a08dc17f1a0a1a549978de482271dac9918970804f06d4512802719a104364528ed881eb083c01080f481d7026c007876d08de07f2069c11318fd023e0458200811b02341db408b801e026a03dc08b09d900be47d84e500f600bc0da407b8982217c49c402f81a61304934809509ca023c0c383f300f60e74204827b075603b407780bd057619bc01780cd09ee010c47f893c805f49a41af83f320ee1a240178baf02ca067407540d3811e130493483f300f60e74204827b20ee139404a80ed017a034c0be82bb0cde06d40918689175e0474934835f0b7619bc091802f254e140c08280eba4d20594391810d015231fc0ac8184811f1304934807b073a13942b891a70cde1a2409181b480f7130404a926909ca01ec8fe818705d2241203dc0eb00f616ec03f83f320ee15c4482811d0a06071c004808f12021c2c19e8da9254a101c1f682c681d72414934809509ca061c03f807b07e641dc0e388ff09920ebc17880ed0aea03ac2f5811b1b7603ba086d269024a04640f98b75021a06fa08dc4f5254e0752075d47712021c2a047cc0728ee141c2f5829280f7130493483f309ca03b407780d30aea00fc323812900f613dc04782390c820752047c4c101de01fc03d85eb01da0a6c00484ed08fe034c32383f311c2101c27b8129011e03ac01f92690aea084404a87232192041483b84e5054a0ff40ea868902360684313816503e202a409281f316ea0dc40df41f18e4631fc0f8812502b307cc0ac41f1801a102c20d81b505b21fec4509451050e001c229906882cb1c8c08c80a9149e1f9c53240a9801a059436486c7220901ee26080ed01a603bc32380fd025200fc1f985bb00fe41dc04a80a900f6167c6fb88e1080e07c42478c0709fd07c6934872311e613f421781a10d12029a0d0c26d285e098a0accb7906ca068208dc11b25464ca411c826480ff0fcc208840f073601fc2608249120a17fc2cd81ad035e040a03fc3f3081e0e6c272809500fe0e3c43e81590b7a13041248fdd0146166c0c384930206191a0eac0cd036905661f9840f012a0e3c43e807f073613940ac808f0b7a130412480291fba166c56c41598086235203fc24902b226841f992cf1072050c2ce85e909ee0fcc967883902861174207839d0aea139452c9077036a342403f80cc837f2dec0d0c2df1a922ea20c2cacf16561f1464c415b811207cc37b86fb164904ae3079306812b075404a8bf882271bdc37d8ce8812b07540ad809507e641dc5fd4095837e1bdc864815b07e641dc2728095066e13040ea812b20e2044c96981f0822713042de86f7258a177493480a90e1a050c57286890a8a2fb40898491036a3f0c22c8fb2825707540ad84c10b7a06fc37b90c907e641dc04a833706960d1c10c829b02562444161839d081e0614101926903422b920f8c203030b199c37183b103e104ae1f9866d25a64a8c9528fdd0256101c0c24219858225f41624203a84e1c7c30788210d0607c61e288e7222e1b2c89141d587e609141be8d9d073a0a548d241bfa19224dc19b81bf02b613940ea837d167906fe0ea837f037d07561f98095066e10241cd839d03aa2f2423d82032349075619b815b09ca2dd40dfc33703e62a2a0ccc1fb02db07cc103415b82b607f20b5c1990605056e2018d5a812b05ac04a815b07e641dc1bf81bf02da15420dfc3f320ee2af20b6c1f302b613941f990771751056e04a837f066e056c0df816d03e6056419b809506fe056c0df816d07e641dc272835f01a6086415f821d03e24a94951870b098249a45ba85b9079a043437b88331a92233c16e878b06ba07549d580911f6610f436a8fc6843b13945d34219812a0df40f884c109ca1a240da8687168a0f14473820ba2261b1c88a41f189820cdc2728b7502b60f342dc869f0eb6233c3c58337012a0dfc0df816d021a1e5a0b6ca8b098249a42dc83cd15660d7c37b87591576232c3c3816d1545076e2df800e82d702540ad837f06fa072c0b541bf82b6072c3a9809506fe0cdc0a1870d037e076c0f8837704160864177420b866e1d4c1bb870d03960dfc0a1810f1f9d07c60ed81bf066e1d4c04a870d02b6072c1bf814309ca07c41058219821a3f3a105c7530e1a3f3c08781f316d907c627281db02b60cdc3a981f30111076e0df8337012a056c1bf81db098216f481685fe83b71d4c38681cb02860ddc17f87d9065d06fe04a837f06fa06fc146809502b606fc19b875306ee1c340e5837f06fa050c2bd80e90c323eea0dfc09502b613040d0c4e5080e0cdc3a9870d03960dfc0a185b906be0fdc15281a118fe1bdc41988cb119e20143c587410616150c08984f305ba3e746c78d8d076e1ed414282730d5e29f20d0c4e5066e1d4c38681cb06fe050c1be835f03422ac40f98b98834329dc37a86af021e3ecc36b8f9c82b702541be90c915c902561fb8a7102b61944572815b0ca24e241fb839d064e2d1c0d081f314ee130404a41a182b619440fe419985c61a9463f415b87ee29c49c4839b06aa0d5c12282bf02b2056c0b54179862207cc12e416b84a2008429d415b8462039a0acc4c101d9055632e843282a305448048199227905460d3819b1fdd04e6897844f227504be1679126824f3fc40cd91468247048c23384650571048e52e846908aa)) (q (ReplayFast.packedGroup 6 0xe3c1cb82050c7e19041c784b1072e182c4b3862704f6436c82982870062074455f82a50fa64ea4451850922ed0e5e31d863f0c160e5a1c7c38f07210e5e258896706dd0e4e753925287230a64515438f896218fc31d860b2546259c1c5c36f0daa1b1c14a90e486df09ec14a917486db13049ee436983f202121b3d013052a3ff21b2c265052a46da1aed1eb04ae0a5413d920f23224e3c8e14357a01209ec808434d84f647021a5c265200d0d1e0f381b2868b09ec14a917c86130c248dc8265230d0d0e14a91ee8683079c0ac433fa32209f48bb42ff85fe0ae48cd90a11ec6016419ed36f04990cd614b8b98864f0c9c140825d23810cbe14d917a864f483413e91ca863f476c13291a8863b485c13e91d486370c6c8c7825d23310c6e14d82b92419023604685ac86330c448c7827d22e90c4615c826523810c2e8e88265233d0c2614a827b22f1006e00d8bee8193006c07080c9194a06d48ee42e385c633ca173d14d04f6450a166d1e9236a1ef480a41218242012a12ac28904064422127d0eb04ca43e20f7c26523790786260812f930203b208cc475088d033e4b08a38818b139c13e817e810b26b4039c11915760314533817d150a04bc53f826f00e62a6c16683bd05c20cd426085bd06be078406787f10fe61fa4416876f10360dbc3a68a8f151651f412a83db05ce230c04288f883c30b840628a670bbe01cc54d81ef07f20da454741199576080c08c40cf957604bc53f807315360314533817d150a0f9c067411980e6031453382e1066a1dbc54d812f14fe0ef40be8a85059a4d0441387ef03c220ac3c3882d115a2aec26085bd272615143a387450dde04649348ab10df62a2c125869f12ca1b6a0f0cabb025e29fc0398a9b018a299c0be8a8507ce0b842ef83f903de033e0678aa8825f23ec17040c580e62a6c170812f14fe078418480c483c30784039812f061629fa097c12f157a01cc54d83e9157607d452989ad0c86165c545412f935a01cc54d9357018b07d4529407385c20c4453f824f150a01cc55e876b157603844b2812e80e72aec1278a85155201cc53380c507de0c4453f82e1044e128c529424f86222aa41708319157626b4260807f005e093c55892d1157a0ec437a829904064d7c8f9431985c2180c55e831114fe2aa44d684c1005e2aec55886a505321bd410191fb043647ba188c2e111f626b2039cabb00e626b2185d24f03a50c1e13290de860b138c4cf42ff8572097478b42fba5320f3c1d18ea7063e04d410d42f985f21cd43968f5a85f33e0c39d8f5c85e74a8ca3142f1800a28ca0d3c389034e23da177d18904ca46ea176c72525510ba613581a784da149c0d342e38e36326216ec479090e4d52161c3870d11090614682b921b9087e02f820d043e1a2412f825b058609f415c90f7212a436c330848505ca3c3487a848321e605fc31982210d1e09043e787190ef50b0e333827d0572062c86d425b851a09f4876421f8d12097c15c821f271e424a10fc2c305720a34334812500be08349c790dd29663d44340860d0c76087c785937d04b5087e334926321ce1cb487486810c76438c30794b31c32097c14b81250512087c16e80e9155611e4297881e85bb3d441c3838125424394162865d00b20acc34787e50de230d210fc5350012087c38142c385724e3c875425b849a1e443c793010d7e088402c911c80bf017c822825d04fa0ae48239041271e40fa116c22d138d09662ee8d1680bf0b0c823805f04ae001a02fc2dd0586411c02f82812081017e171903f090211d402f8dc50d6e096412d872684b33714171903f08ea120402f86b70a4e0b0c13384851f1a3c0c0ec81cd04b10b8e161829b208d0b7e1be877485b3100c26142c385be0b6400382c32082099481f848527ae026c0078f031f1a073424193a720920a74115833f0d4a2bc216fc2d9000e0b762fa904c85b30b0c13d904085af0044a3142c385861eac82542c38d1251347e886690586097c0c59035207e00cc22542c3a7e2098a10ac25301d9055e8f9827b239d043e0878156810b0854042849685831a2414c81b5040646ca0abc1570f010aee1018a3880bb1a3c02e40178406005c16081f505750b061018bd68577080c5a2402788d6009a15cc45f004d0a6e2308026853312d401342978abe009a14ac45b004d0a3e22c8026851b119401342898aaa009a141c549004d0a0622b802684fb1154013427b88a6009a139c451004d0996227802684bb11a4013425788ce009a0b4c56d02d1095612a808a840b00cc1c9404b87fa012a0aac5c5040901b61fe806c80b301640aa42518a661bb2039c0730041093e408800e849707547554245803a261a0d3c8a50199049e0d3812684871584013423ba59219141794169898e23649f68169097d08de4dc81f5143908b650a81f51369086610c8a38844f0a0c05789ac843f11e468b420b878a239c10588e70d961b4488e421d842210ea10cca2b0d622802107c8fb001d080e33e80268337066c40b8ff8834f069c47a41fd876a03b209cc139004d07c6007876b082107961f680ee83b7079401340d981b2027a071c0e3195507560ed85bf013506fe23a8d16836b10dc01341858c5a28ca0bfcbbd02fe3c141438f1882ff0a141449062827304e422d84532259048e091802682fb13940b2c0210455) (q (ReplayFast.packedGroup 6 0x4e0c81e80c32752423a012c027006601c4a26825f0c82009481e8fd908961eac848402580e252cc01b809b01ce08ac010800f0c8218ec3bb9129015e0e2401283cb059e02da08bc0270c820ae48408037004e0ae412f90c300e21834143811726fa4882035c027006601c4a59825f0c7601ac7a683bd289a3ce410fc44b0f560032035c02700660ae403894b3006e097c320806b1e7a3d2c540944d0fae3ccc1ad805128f5030e029821e80d7014c0138033057201c4a5980370c821c0ca5f80c30a460f2c03581eb043f0aac364818d1cfe07e45b140c39e863cdc03bc197029901ae03894bf004e52cc01b86410f560f2c9d48f451e763e041438638804f01c4a59803704be190431f863b004e3cfc7b28f4700a605340cb94bf1e69009e0618071007600dc12f82050c8218fc31d860d00d641648518031004e06940c6937d2345009e21a867b004e463c42685f5289a22ac1158fff123e1b62035c04f018601c401d803704be190431f860b00d6087c018814d157e063c0cb87cf0d7e01dc86b8ec10a56465484f8661114d01de7ed8ffb114e01dc33085292005087e82b85f5289a08ac04d8fd3001e00840cb81e30eee0e241b0406b80e2182c97880370c8218fc02781a5029a18f482d807100d63f4c0f1807100d61514061803b296618fc31e8703060e17949c18334829b00c496a8abe8187030c038803704be190431f90a720ba0a1c08b91ab07964ea2061c63f0c7646a2038c0c30c7e01c431d8641006e00ec0a6917520a600c455f87cf0d7e196497e9176817702ec16a40c3833601c401d863f0c7609f4061918f0bea130c0cd803b0bea100a061c27d033618ec31f8641006e00ec038814d043e17d482b8031050e045c55f80c32321087e045876d033701c431f917d0c7618fc038819b2351030e3e786bf0185066e03886410c7e417431d863f006e00ec038814d00622afc3e786bf02ba196415293a92355053612f90a3214e097c84d827d213e17d411586c925fa4292038c03b006e097c31d8265033601c4857814d25fa42c20a6c6c9045617d485940718336099401d80370c82053497e80710bea41ac03491de829b014c0cd803304ca00ec31d860f029a01c426191db2752087c00782a5001a1ddc3308389047e4a44026414d8c76066c01d863f076501c6029819b0066099401b86410c7608ac0a687910fba19648ea82290fae20ec026818f00e10536115819b0066099401b86410c7618f496393010452475c831804d029a06bc7d5422995021b24832421f85be4a820cdc265057200dc12f86410c760c44855906115021f3c35f865925fa470a026c6270af61344216403b8c7e081412f80370c82001c0cd804d043e18f41848ee30c76021c55f87cf0d7e08a43eb883b04ca00ec7d34229a13a45bc32c815d0176461210fc19b009a190410280070c7e18f4a26821f230e3e8c15e8ff8843f066c21a804d0a8a190410280070c7618f4305821f23f60b3401c8fb0843f081412f819b289a087c02686411dc6001c01b863d0c4e2afc14387d706b620ec038818f085a13442bb85290452136c1e142299f2a3e143488fb4843f014c0288fde83371904102863f1dc6001c01b825f0c76183c0cd80b9057242d48f48abf0f9e1afc32c91eb069e3da411e88a70656198495091ec833702e48bf9183213a2afc14387cf0fae1afc1ad8659230a0d3c7af88a700ae1984121918921ae066a05cc0b922fe09f48b740b9857209948d84087875e460a026c21f035e1904102863f1dc6001c01b825f0c76189c24a803f048215ec2bb80b927d214b410880f92746021c17780ed0052278c17a8383009a088c4f887cf054a1afc6b082288483189c268822904821f7432c822727520a940ae91b522de42b455f4241a58e4c042168abf230502e612f821f032a18ec31f8641040a001c01b80b9032a08a412083af04ca0a1c9c292fd236d09060cb8ff88453427413290a8844f0d948c240c382ba02ee15293a8817318fc31d8495035e15ec9f480870c82081477180070c4e02e493a814305ea030a05cc03f006e18ec05d80b902860e0c1898229019d02ee11380ba843f51340d78641040a18fc00380370c76182c24a83290e064bc43d5801d048214f410f8d3b13c602bc113c2270609090630589670135087e00e803f035e14f469d89e3028a02bc9c18383075a0a1c4de81f913d103762918440806f0814320863f0c7a017c01b90dd2206090487d83c1289a3f9c01c8f99035e01760cb80848073136c0c98038806f0174320863f0c76087c06e94bf1fd2017c018870304be42640298e2721be38940cb844b00e2443c3c882dd2602139c01b43078986003c3bb8389070643241bb82450a09017616c830707964ea4a59805d07770eec89342d98bea0b621e5d4b304be4bf416243078c7e0c1c2fa824e860f18fc2618403049d037610f8081860e43ba02ec25f0c1a01741e485f50982020202ed44d04be081431d863d0c4e43fc8818fe70f56441497e909701ba01748804081a89a4e0c3058bad1eaa3fb40cb808087934df416243c5a6aa1fda1e1c193202d0f0613290ec877f182c4b343bd85723dc21dcc5f30e910ede13291c4876717d418f43af84ca46d21d6c19720290eae09286f712610e9e1c3804a872f1904131438f850e308a102c38f1472) (ReplayFast.packedGroup 6 0x22c07282ad028a32f4169805f01ba448414583c7015e3c520a2c05901160394117868903020e2415b81f3040e06943b140e583ee06043448261001e066c11586a5034a448484682851e5e026c34086650cd20b140728144834b022c3b6419b8c76022c0cd8e050d5a1a64928808e8337022c6d0808e831b022c04d8c5d04ee084a0c0c08f02f3022c91d416d840e16e402c81f302f21f5418b416b879a06f43a5849e827f07cc09f416580b2022c11781f9056d05463348966827f01640fd411f84b609ec877408f813a022c1158773027e022c3b9808f013a054402c816503f6026c115808b03ea081c11281f70d4a44841d88dcf1c62340c9758399073a047c49e82c682cb08ac04e815100b2026c16981fb03ee08940fa8206827f04fc16880b682430894090415180b202740fd81f905c1004e04590d9070e004a0a2d1ff04f6476a052c3d3061e02920a0c26304d601149c840a5a5864ffc34980a501f24e8c014817305e104fe07083ba824f27cc13c8a38822f1a241c0800f0186126c34040e985324eda06ec08b0ee1030e344800f255100f61a2803c817707cc4e7408786e20eaa036d37300d902068de834504ae474c029c489282d00ce2b88033237a095c1a291d3282e010c0778039872228e2019c571010e00cc040917c8067063c14d80330072474c8a28689001e4aa434091e50cd642cc02984452715021e2f48248807306bc7d681ad201e15c414d91d3264a1a24835819b070e00e4340947923c502062428483114a41ac78e91db05160a744f9407d848e07d41a4407182a209ec093406b86de021a02cc1650135015e344800f0d01013e2468524807746ac13291de806f3ddc3978f74804b1b24026402191de43ea007c025040a190431f863b0c7a003c0038021006e4fc40268309010e00ec17e92fd044e1b2463f824b1d4e494c3b74021840a003c31f802127e200f2026c3c121b900f60f7918a8043003c0128205004100ee89782652275008632080070c7e18f4313918b2176453c01e82230f9e1afc31e92090c7647fc3208007041a182c31392fd240a197434780590ef63db43728329241646f494d868a801f0094320863f0c76189c01b93f1009e026c0078021063e0c6403e804d09a200ec89f8265226500ee02b90d30075015e831826520b101363bb857b05f60dda01dd17500aa068c0354021809e026c31d8641225208ac010800f006e4fc4012863f0c7a00ec02b804d235a45e4873905b0eee015414390c9029a05b414f40578136003c1159139209e433c3bb8031157e1b2414383fd0fa644d43fe80ba809b003c01286410c7e18f402682a700ae0bf4143816b049e0e4c3bb40578eda4172026c22b004a190431e86a50dee1bd41488303064a0ffc3b6840c8077013c04d863b0c8244a4007803727e218fc31e86270572013401d808101860a1c20f8056809b18f431f8641004a013c01b822b05b2013202bd1d91501013e01b93f1004a190431f863d009e17d403880dd01d201369f8824f00ae1b24026826523be0afc9d440e9849e44e482e81a3029a01548be40dd8bea18ec9f8863f063d01f631d863d23ae099403e404f806e4fc401286410c7e18ec31e92fd009e01c62608a38809f013c15c833f063209f436490da809f020418c804f0d9201548e1404f807601c402781a300d6415c061c26520c101c615c827d034a44b4829806b80624b54a5e404d806609947b3914520d652f43e882a28077013401d4057a35a09948f1404fa262099489e404d84fa0ae48bc403b876e464a01bc025072d00d697e876f0ce20e64946402787e6102497e928c804b01ac0138037057200941548034804b01c4a5f860b25e21c0c31d802500d6009c12f86410c7a189c85f8fe3218e40ec01980391f2e06bc01d82f50302088a01dc011003a18fc31d863d109204fc2f286e10eda432a01ac63d0c7601c40138025297e0ae401980352432087c8154035804e189c31d8071004a52fc01b806b057200cc01a842d106a20f435f8799114e015c330800d0f56065c80e40358c7600ec0388027004a1c0ca5f860b25e20ae400c84d109b600d46da901d1f1206bc4248d3b0af60c4c960847904e100d601384db09a218ec3208071004a01ac30592f1057200cc0c0803520f23e4c3d583cb035e212469d800d06f20c4c19d8e3113e900d6019862703bd009601382b9004e00dc0278a810fa61f2c3e786bf050e00ec0128117009a17cc035800900e252cc12f863f0c7a182c313870325e252fc2f29383006a030c7f08dad1dfe229c23c866126aa407a061c1e30186065c26089948187063c1c381b30412072c710404f804a013401b806b004e01c4a59825f0c8218fc31e860b0c1e0ae483e903900661c0c97894bf0bca00740088fd72706078c225819720fe013c0c68381254241ea027c04f028205143218994809f10ac7c884db14c101360128117006e01ac01380710076097c320863f0c7a189c04d800f0eee0ff41c48383009a0ae483e830725f5013604d800f007a2a0414387d30fae1ff441d82d5085a0aa426880e906ee4302012c03700d6009c01d80712966097ca268033009e0094540814d0fae063c41d804d0c1603740f581970c1a17d41e48fe501864ea48184025804e00cc038944d006e00eca59825f0c82183401285f50792)))) (q (q (ReplayFast.packedGroup 6 0x14c4006901d067617c43f087e327960d6ca27824d1f6e3dc402380650651014612b8019003a072c12d850b028a14a429588a5001a40540038ee327e2014431790b7067617c43ee87e126024f2c111944f02c20bd47d880f100e9096e00c801d043a13d48fd87ab1a350876979821d0881072e096813f03964bcc10ec60b05ad007605b816508ea0aac3a4851f25e6110400e8e5083cb095c33d831b23060b648d44195832a46641409174832b0a6c154417985020cba08fc28104ae46ea084c16b00e503de13e825d23a103768d7826523c900ee97e803a81730bbc040c29504f645ea038c60b00ae03d403980b9254603d403980b1010201c414091f68173229432080cc80ef095c8e9407181ee09cc038922f22360e3c844407184e61284919400181ea0004076406984ce2fba010c6cf0ff1000607a80b901de026c06e812302f2123c04192fd00ae1a24335807104c201dc08482a500d203d405c80ef0136037409180570cd64bf4247835d000243ec8f490b5000e008414387f8800303d407780b901360374058848f023e0d34367821d050e074400081e480ef03d405c80ef0136037409180570cd64bf4058848f032a01a41ab835d00ee047c1a681e5050e087613d906083cb1b3c6119385094242aa03bc0f521f647a403b800680d303d412d828d000e09f407a91b5236e01a4854407181ea03bc04d80dd03ca021410e8070817303d4153814f0171037607a80dd02da0852153c0f503b5093e2638270807700ec127424385b20c7a07bc24301ee0a9a155c11102ca13a43a4403b8d9200ea154c26523950a9e91e86cd2241090e91780f784861b1407b4243a4661b2488d414f8cd2015a051c0a323a60a6c8be412f8b4e169409740a38502028a097c4eb0dd103ae0da803280b7016c65887bf18fd028e13291a080e70814075813f054e02140398b9d048607cc5964073840a03ac09f82a701462e4c075813f00e602140a780a3082204bc1be8be6825f0814075813f054e01cc09782150e4627ec806820501d604fc1538073025e09ec80c40a381d606d4102813f054e01cc0978085042a065c8074073840a0aac03982050552028a039c0eb027e01ca155c2a901d604fc1538b88814707cc0518b16855303ac09f807301d604fc15381f903fe2b44051c0eb0222028c3ed412f80fe04ba153c10b01d6039c0888576804b0e2c113806b07160092151c2f1030a06640fa429f842a033203dd3a700f6173a14cc1c5031a07b4033825307f6227c35b429182be07d2142c203241d08869098281238d07761449212812f025c87082b92211074e0ff89b8817302e41468284835306a40e9415d8c66088414587cf0fa61afc451815d03ba5142142c0b904f60a548b840b382da02cc2998274842706040cd84c708ea084a13cd0bd241e0acc7b7403785f200dc7ab4277853228e213ac09b03924a3a138c16d00ae030c29c426f898e4b6212cc05701861a5a0fac237139d01b603689d282f74984053406d83ea05ec56a400380da000a019c033000509261dc8002848f4fd4001424386da000a01ac0350005090612c800283c3078400141138226000a0afc15f000508fe47d8002805f00bc001407f80fe000a11ec353000508be7ee8002805700ac00140a38146000a115c2b50005047608e800280b7016c0014229932e000a112c9710005087e3c180028427207c001420d8dd6000a104c8190005081e29e8002840b109c00142018d66000a0fdc2cb000507de199800283df179400141eba516000a0f1d0770005077e3bf800283af135c00141cb975a000a0e0d2c5000506f63018002834b4acc001419b88ba000a0ccc815000506369c18002830349a40014179a726000a0b6c5dd000505ae2f5800282cb17a400141458ad6000a09fc571000504b62b78002822316ec001410b8bbe000a083c76b000503d6260800281d717fc00140e78bfa000a072c5fb000503762fc8002818317cc00140b78bde000a056c5ed000502762e08002813716f4001409784ba0a6c86f404f8006177426080ef015603b40668111091e11f4305860d04161a84027408f93be375a045c029121e041c563405f80be0a6c14a91f480cb182ca31405fa33e095c8c44059a5f65172001c08b0402023c001805f0136025c103841d1c5201640e0836306590166032808f00be01640cc81790136022c49483a500060f5c05681d7062a084a001c003040e025e09f805e8007022c0478837016e08ac0fb82cf0456000c04582030eda446a02fc05f011d000e001807d8cd6015a009c3f124ae3d02001c09b00064324344800303020df41c1820700260d7c0b6805f81d60212009c08b04ea0164045822f071207cc15b400380be06041af822b00b2037404b812d00260274103810b01ea0ce42dc807d07020e1c352800304de0cc40b582ea813b026c0578d0301ce52cc12790f927ae09f4888401386be0164045809b04ea32f41e381650826004a04bc18101ba017c1af822b00b2026c045809d04ea025c65e83c702ca38a4009409d8302017c1af80e50d3e0304103809d0b7208ac02c800305a201f2060c63b01360f7405680c10319039604d80e507ba02b414e80c18182075a072c059013644a4130810a80bf06040cd868904c2017c46d83d1011d017e0c0868904c2066c11580590136) (ReplayFast.packedGroup 6 0x7d2055c12d039602aa062d1e504f6482a040c0c503220202084c1b502c503f60858d7e810302048058257200d032e065834b1ff1032e13d82951fed02fe23a8748812f3e8c1328fa6812705140ed80fd02b209bc04981ef098e04440b6874908e211cc23b8479012e091421f80bf25861dbc0cd4097828a09bc0f781db02b24fc407a92f1019619cc3718207037a1c4c02281a902360e34134829d024e025a049c1ef0e02131c0a2811102520b2409e816d04e20564049874901fb03f475a82b91cc903f612e829b1cc1024e2388473012610fc01440898112056c0f98aff0dea2c1a071c07113c103160628fa904f63eba06ac07120de28cc51c82c11455012e0258576818b0a0412b8fa68177047c8fa827b23a101c605d804b01de010e02194630c1e41d406280ed0012018c0dd944502d6123c03840c58a563b04305806a817741bc06640b186ce0a6c12b8ff880bf03cc391805e81571c0c3fb805e814302ec4dc404b80962782040c27b0502404a03bc08104f601da040d1f7050246f2032c0f5009f0194026404b81ea03b407a813f0096071c2d5801f0d3e3b1c11580631ace0212025c0f50012012c34480ef004203d423180cc809703d4018c145042900b607a80ee804303d4084401b81ea04b400d81fd027e014c025802105da015c0328031010210043978309068a390c0b58225013d006e07a812d053e04b409f802100da03d40778091114a12249308dd7015e013c016801b18fe0c845eb406d81ea0ba2035c0f50912518a025c02101ea012c3448117001e05c40b381a101de03b40208a4c80970084025806b1e8204fc09680f50912518c0958443046203ba025c021027e03d403688a5091249846eb80ef01da013c04880af014208c402581b11d4e306c2e3406d804201ae09680f501de03b4066852700ce4b5c339823106b1016e012804a804303d40778091035e04fc0968d0300420e241c2805b091e00940168c7e80b700841c4812d0c0a0dfc07a868901e6017a010c0f501de02ac058813f00b622940108235070e0ac202dc0f501de06bc68181ad025a016c247829f01ea03bc24781fd0d12045c17683a700d5016e07a80ef015606bc6818091027e0084a0b804f00da012e096804b027e016c071406d81ea03bc055813f28c61e14a0b81af035a04b41c3837b0e4a087407980f5023e409c7e29235057a421a010c0f501de02ac05881af1a0603b40d6813f025a1c1c10a80cd00ca00841c3837b1c8e2414361806d278601ae04f808080630a5413d912c804303d407694b3004a09ec07a805300ca03b497e8019052a45dc0189053093a085c9c8909b04fe0082018c031050e2afc0e887f90fa60a9484d87fd1dda0b6c12f8adc80cb0a5413d90da809f006400486d10daa03d4105827b21e2013c93b402581ea009410580ed069e0194066404f81ea013a032c0f5004a082c24482f2809f03b41a7804e804b03d497e80570cd2014c012402d95c22fa43df8bee80330194016803500d6031404d94170086291406a801901cd035601a802d01aa46d413e91e881ab00b4146834c803300d4032802d00d6031404d94170086125c2d48047114a006403a80fd04f6035207ed3a7236a3c7c7d881cd033a26d44c981b5025a28ca062c0fd018a00d413d827d23d2051451981b5005a01ac03293d71f6204fc0ce89a281fb0194016803500d646d4146834d27ae04fc7d580f1833a021206ac29d02fe27ca062c02d006a01ac03280190002035474480c481ab0194000802d006a01ac00c827b1d4a0316039807582d6014c23180ee80cb00d4016806504ae09ec8e54065a3de0a048da4035805a00d4193819500320144032807501ea12149d38085025a28cc06282bb2395031614081b51e4a07344da4051801202dc0b2804709ee121423a85f70e92183c02880fd025a133a03ac0b702ca00640c7819d00ca13dc242847500a21d22032cfbf05023eaa01ac02d006a090c18c403581ea0b9403a80d5005a121400c821908ea0194056824901e2015c335803509de229446380c513e503c602b866b0d124aec01389f304c2031206ac02d063901d631f801902ca02dc03a812d027e11d402b80d50e9101d624293d7274e0b64016807501ea3f2c0e6936680eb121478c827d1e420b647974065a3b609f490e4051808e03f44698e9e805b00b4212814f0636014414d82d9245d01460a7802d05360d0a016c05100ea03c40b093f1218a006403281cb20de1eac811800d067617c43ee87e126024f2c0c9850b02da147c0a2944f288a22947df8f2521061c9c01686270c16088c97882f51091064e03287ab001a4fc4862906f204617c43f1835b043a13dc4218fbe80cb4fc4862809b00320004906828d23de11d4032800d0326079c51985132045064e00c850b02da16b42989023067617c43f093cb289e1cb47df94cb24550586078805100ea006438192fb0022505c1208475030103c6028814f233101d67648e6b0c7e1932032c09b08ea0f12028c25703ca014403280750032007410e84f71f62064c837901480eb014412b80190a5600741d6406580020aea028c25704ba01448f480650a4e42fc0f387f704a6407400684851ee217c419e8f2080cb097412b805123d23aec00c816d037e4fc485f84851e4205b42858ebb0032026c23a85ad26aa)) (q (ReplayFast.packedGroup 6 0x3a40da91ba80571cfc45b8855146240dc2eb8a2a8037053c0618013025a0a8c05c401780261dbc00b401980da038a00bc007035a04fc00d802b114a09b409f801b0032004c09680f51466005c0198027036a06645e68be517c621445e9402b8036005c051401b8032004c09680f5002e001c09f868900ae030c00786170cd6006c15180dc8037059405b9417003600440c14019802e04fc009809b01ce042c03b803d00a6047a00bd06f000f004c00b815f000e07140fa4007802604b400b82a3000e015c30b814f0d12003c061813f003202dc16c816501ba006e08a80be8033004c09680170546001c02b8617029e1a2400780c325fa002409f80b9022a28e405480c502d60a4a00bc007029e1a2400780c325fa045c09f812d002603d400d806b009a02e411382e3013e0474169812112b1001e009812d000e03d40b280270332063444981ed05461c8c1298399074a049c16c80f5027e004c4528483090a0a844f8912a800f04fc0968013000e006406688a5005603bc057806b01da02442478037002e01b41c3805a806f182c09f812d002606640be80d100c21c9497380d9019201a2015c2bb000d00660968253031a085400a4007800e006c0968019002604b4003801b054600fa003c12d000e1eac8fa8215002604b41514007802604b4003802b054647d2015c007025a00660238014800f46cc09f818f21fa03340778055114a123c003814d0031009e16c801302be04b4519822d01d6004c15d87f7054648e200ac291002700ac03f807100b2004c00a8027027e017c02b92fd066e19ac7218a07006e0b6401c82192401017e013807d05b2017a03ec02b00fa016400980150072038410c91f10e664522015c07f00e201640098015004e04fc0158449018604ac40480390432023416c8d07140e4912046d1f122921ce4900407d8026005403e802680ff004c01581850056009c3918013002a01f601c80e10432480c16c924680e3041c02fc41100b3004c20b403f815602ea009c027005603d4009838906fe1a2430280f300be072c05d4013804e03d4004801b002a04fc01584110d3a00fc0d380ed00ea0ed402b80c301c2089c05c866b0026047201fc03f004e03d43448071036100fe07a8015004e04fc01581ab01de03b40f58083007e1a2454680f528ae03cc02f8723043a02ea01fc0f5004e03bc01f80ed03e21a742088009027e00ac0d38075076a030c10d812902721cbc05c401587e6078c00a402582ca11dc3a44015804e009416c8e1d004e009416c846f07e62b2452c801500b2009c09f870d005601f43d58a07057603cc91a407d8e1a026c03f85a3046601f424284830032281c15d90851e520a2c4f9407d8e1a281c03e407f82ca1c345038009013601f423a85ad1d9e0a04747407d8576473c132919c804b009400a8038804b0164012949b004a0164013813f0056035403e88e50e1901f601280270012005402c813f00fa0f3c2a0892e80fb0aec50391f280b30fcc02b868925fa19ac94691a6804b009c09f802523fa1c32012c02b0e4600548fe8025030a481a012c027027e281c00ac027027e00ac07a801b012a01fc8fe8905047e00240b581c7002a19bc02c8025011e0ec402b80cc80b31c3439182e301a6481a023c1990e45011610181dc804f0004013804511ee2782022c059004e00ac1bf81b708220114056812321ae149c0094045808a0dfc0dc88c9066e011c0db80f9028e13c40b880291e820e8413a4059804e00ac000852701ee28ca022c02b004e056429388f7008900de1f883550736073a013c037004e0dfc03e8012804f053c344802b0712000401b805725fa19ac0138219030a477413e921e806f00ac391866700560dfc7a081b9036e0f441a89459066e0502015c12d00561a2401b802b0d120e24096825904e2015c33584cd049e000405282630c4206e201bcbaf006d00ae015838913c204b4000404583b603d44f0402b801204b40b681b9036e05cc0158111079e171c04d8275045214c402c815907460432015c12d036e05cc0dc80f900020024015839502da063c3e18045026605a2022c70d028e011c01f804501b605649f8904304d2035c15d82ff2421016609681b9036e05cc2e38131079e05d40048059016605ea02cc1c902da05640ed85310a6e030405380fb011900de00082190002016438a803680b30e140008d0101be1044083833701c2044402c8aeb12123d647bf873b1ee501661c28411020e0384088921f22ca1cf439d92310436490a01bc219066e06141c2841102a603040b68135079e4a641d18e830752340406f81070d3a04440db817300b216b42658709006d054e04d81c0826b04d4070838522b61cd4907413581c20e1410c87330e62454a08ec19f0e360b8c0a98c40822304440bf813f19860554241811c822304d409f81b9070a1dbc0884169816605a2088c1a9027e000409a8111287e08a40eb8a33033a0e141a3819483530b0c0cec13f24cd065600082bb045a06d414491be83271dbc072417f827e04d413781b903660e1c3448340806f242401b417981ea28e20b1c09d0386014424281d882c341bc14c4093898e09c4049415b8aee000207bc7230c5a03dc11041578546471a09ec1b5145504a6184941702ae0a0412b91b8824f05e4185411f825a0bc40fa411b8216) (q (ReplayFast.packedGroup 6 0x1c8c5198045036a053c8e3400b831e000c0e28005000e00c40008a33000200340048003000e0ff40ff89b9005e493c10f89f080130044003800d07fa026c0c94005801a0ff404d800300120014042876f003d00160008a31001228ec2da800d000600140e98001001a28e4927947d13e601e450840098002000c518800500120214000800d0016087c0e9400b800200342b1800714722804168821901c24432004c001000e28e4523816f0432038412c82970509000e000800d07fa273c0fa8001001a000c1b44005801a00240008a33139e00041fe81f9046e00140424009800e002400080e1043228cc5188a2b14020a0c0da91c30e06149c129821d0015002600083fb03d2003c5158011000228cc0da827714620a0c00683fd00120714003809b112607dc0a580bd03fe00b4042846d0b5a09440ab400f8002004400683fd000e026c07289b9043e1dba003c00d00260054003800f0002009a003c001000e00744d640158002003400d81ff1372000400683fd0012006c0a28013000e04ec00b801506e61c8c0c2838d22da44dc16c82952299004e006800707fa0092006c001001a2874008800107e2004c04d808500320084072803706e227849298a0c80430064a3e8145066e00440008a31002602145068371007100660088001004228ec08383d504121be400c4021800228cc0098085004228c401589b927fe493c08280c713e500860008a39002602145198559040600844dc85b9010e0cdc5064021800228e4101924f027627cc3048a0c801b00040108013142202141b5800d03be07ac11e83f505ee018c51d89b9006628cc0c28439004606242ac802b20da07ec07f810114621bbc37b9477141a00a400c40338002003411e8a3b038a004c0428a1106d600cc01a8a30801b00440008013010a28441b5800d006e066c5188039806a28ec08980a0806f00040098085024a28e41018107147600dc16c80351462093c0498eb5042500d60008013010a049451c8203006900de00081071476004c04281251472080c0c08a31006b1bd42da86af06ea26e4352924f13e500ce0a280318426024a017c00114720a2412a80570cd204f4877400d80020614006402d85060422015c3cd021d007e0038200802f00440e183f9182603f40d28177016a01ea00ac01109d213dc00f401180020054008810b014200ac00a80110ab200044f08001002a0f4c0158017005a00441be8d7d0df208640b581a322a500b600080150022042c050801507a6038401580171afa00044f0402b800205b45194017800200540b6810b0c5a003200ac00102da0054178811a802b005c085801480530f3c191400f800e15da006c00d002225340008a32801b1c8c0098187001e40647f5800114721b5c36786d5204e40bc94b800c801f004c0c387230022049480f82d9001d009600b80148043000450e401d8002074a00bc00106d2287200ac001139d002e13c829b026d000607a93dd002e00840058001002a03d407780ed0106019c012821520de259c9f881450a3e185c305826704d61274014802b028608e4387808b041e0074042402b861a0c540814025802e03d40a8401781ea03bc012800b01ea005c00580f501da00540428211032e032a012c01501e10086344800101ea038c005801500ba02c2005c015010a03d407780af0042002401680250912000400a800b08c651140218e9f0101002e07a80ed002a0abc015800a8043000400a816d0042056a016c00101ea00c407a83bf00d500ae0318d66804b03d40298001002a02149eb8145004213a4012802f001200b4a2281c503c2359a012c001004213a4004895709ea03d401282471a1e0e7c03a40258ede000400a80f500e615dc04d822e803b022400e81911f4a3ecc1478fc2803b4094800828f202d00460098084801f0074814800f029e403a007c01d2052004480d8dbd1b7e1a2413e8265001e4084802800702ca1214028818b09064bf42fb80251e023e2c3358035206201240e68fe502ba3f6200ec01d0502403a00ec011003a406a008c01104f6403a008c02b052a401425892fb0e06004410294168057095c814401d9b7a097414d9021003a4012013c02705ee00240b6809d0056001c0a282d90ede105410f80330196065c067804e80674ad4a48809d03861c5c290402b8a560a62013c00902da0274106802702f2058c0158161014500ae106924f00ae053c1d8803b0069009e991820c804b070c2428301274e0f6408c8098803f49f40e194448037001c0424019800e012a005c1c70016191c0374017812e0a5413d8fa0802b0004003c013025a04fc00381ad002a03d407780ed0086020c03180170d12030c007814f034202e40328139008210040148167013d005e07a8018802b001c09680130036005416c82a3002e0664391906f0175005e009811e802b005c0ea801f01ce042c00a401f8036005c003812d004a007c013402582ca075424184d908ea04bc123401f825a001c0cc872320de006c009812d0546049a00dc01b002e015c30b81d50d12003c09f802b04761a7c0039075003e009200dc689001e001c0d6813f003622940d0402b802604b4151816b000e04fc02b861720ea004c00482d9003604b433580c3282e00440c18293029e005c33d8a33035a052c2a282e7147200ac377824b276e) (ReplayFast.packedGroup 1 0x8009000600140038289024a28cc0a48084800f00040048a2b000600140038a39001602140cc8149030a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34242 : (runProg 6 (evenMask 217) (s34242,get4 s34242 0) p34242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h16 h20 h60 h63 h64 h68 h80 h88 h100 h102 h103 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34242 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,Z7359,(R u1 Z3 1)⟩,⟨(R u16 Z790 16),(R (R (R Z4825 u8 8) u63 63) u127 127),Z7812,(R u16 Z790 16)⟩,⟨(R u16 Z1623 16),Z5432,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2487 u80 80),Z6426,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z218,Z3756,(R Z7551 u64 64),Z218⟩,⟨Z1096,Z4967,Z1096,Z1096⟩,⟨(R u102 Z1961 102),(R (R Z5652 u63 63) u127 127),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6576,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4074,(R Z7663 u88 88),(R u65 Z447 65)⟩,⟨Z1327,Z5121,Z1327,Z1327⟩,⟨Z2184,Z5935,Z2184,Z2184⟩,⟨Z2982,(R Z6931 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z558,(R (R Z4672 u63 63) u127 127),Z7742,Z558⟩,⟨Z1447,Z5261,Z1447,Z1447⟩,⟨(R u45 Z2301 45),Z6208,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3321,Z7168,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7382 u64 64),(R u65 Z27 65)⟩,⟨(R Z906 u20 20),(R (R Z4863 u8 8) u100 100),(R Z7829 u64 64),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6462 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3811,Z7591,(R u102 Z277 102)⟩,⟨Z1146,(R (R Z5017 u100 100) u120 120),Z1146,Z1146⟩,⟨Z1983,(R Z5725 u103 103),Z1983,Z1983⟩,⟨Z2738,Z6608,Z2738,Z2738⟩⟩,⟨⟨Z488,(R Z4175 u120 120),(R (R Z7681 u64 64) u88 88),Z488⟩,⟨Z1355,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1355,Z1355⟩,⟨Z2219,Z6074,Z2219,Z2219⟩,⟨(R (R Z3047 u124 124) u127 127),Z7017,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u4 Z580 4),(R (R Z4741 u8 8) u100 100),(R Z7758 u64 64),(R u4 Z580 4)⟩,⟨(R u93 Z1488 93),Z5305,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6254,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3370,Z7248,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R Z7503 u88 88),(R u65 Z67 65)⟩,⟨(R Z960 u20 20),Z4906,(R Z7848 u64 64),(R Z960 u20 20)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5531 u63 63) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2552 113),Z6496,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z315,Z3866,Z7615,Z315⟩,⟨(R Z1195 u88 88),Z5058,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 Z2071 102),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6646,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z507,(R (R Z4274 u20 20) u100 100),Z7702,Z507⟩,⟨Z1384,(R (R Z5198 u20 20) u100 100),Z1384,Z1384⟩,⟨Z2240,Z6118,Z2240,Z2240⟩,⟨(R (R u60 Z3074 60) u64 64),Z7087,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4771 u8 8),Z7777,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1504 29),(R Z5340 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),Z6350,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3460,Z7279,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,Z7532,(R u1 Z104 1)⟩,⟨Z1030,Z4930,Z1030,Z1030⟩,⟨(R u4 Z1834 4),(R (R Z5597 u63 63) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u49 Z2590 49),Z6542,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z351 u103 103),(R Z3991 u8 8),(R Z7646 u88 88),(R Z351 u103 103)⟩,⟨(R u29 Z1260 29),(R (R Z5084 u20 20) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2159,(R (R Z5842 u63 63) u127 127),Z2159,Z2159⟩,⟨(R Z2866 u64 64),Z6681,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z536,(R (R Z4512 u63 63) u127 127),(R Z7722 u64 64),Z536⟩,⟨Z1414,Z5230,Z1414,Z1414⟩,⟨Z2257,Z6158,Z2257,Z2257⟩,⟨Z3197,Z7130,Z3197,Z3197⟩⟩,⟨⟨Z724,(R (R (R (R Z4798 u8 8) u20 20) u63 63) u127 127),Z7794,Z724⟩,⟨(R u93 Z1536 93),(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),Z6382,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3503,Z7325,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3570,Z7363,(R u1 Z7 1)⟩,⟨(R u16 (R Z799 u8 8) 16),(R Z4833 u8 8),(R Z7816 u64 64),(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5442 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),Z6434,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7556 u64 64),(R u65 Z232 65)⟩,⟨Z1111,Z4986,Z1111,Z1111⟩,⟨(R u102 Z1966 102),(R (R Z5662 u63 63) u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6584,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z465,(R Z4084 u100 100),(R Z7667 u88 88),Z465⟩,⟨Z1332,(R (R Z5126 u63 63) u127 127),Z1332,Z1332⟩,⟨Z2188,Z6038,Z2188,Z2188⟩,⟨(R Z2993 u124 124),Z6952,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z562,(R (R Z4707 u63 63) u127 127),Z7746,Z562⟩,⟨Z1456,(R (R Z5267 u63 63) u127 127),Z1456,Z1456⟩,⟨(R u45 Z2307 45),Z6218,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3335,Z7183,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R Z7387 u64 64),(R u65 Z34 65)⟩,⟨Z922,(R (R (R Z4879 u8 8) u103 103) u120 120),Z7833,Z922⟩,⟨(R Z1735 u38 38),(R (R Z5493 u63 63) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2523 49),(R Z6470 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z285,Z3827,Z7597,Z285⟩,⟨Z1154,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1154,Z1154⟩,⟨Z1998,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1998,Z1998⟩,⟨(R u102 Z2777 102),Z6616,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z495,(R (R Z4188 u63 63) u127 127),(R (R Z7686 u64 64) u88 88),Z495⟩,⟨Z1359,Z5178,Z1359,Z1359⟩,⟨Z2223,Z6084,Z2223,Z2223⟩,⟨(R Z3051 u127 127),Z7024,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z594,(R (R Z4747 u8 8) u120 120),(R Z7762 u64 64),Z594⟩,⟨(R u93 Z1492 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6262,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3376,Z7259,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R Z7507 u88 88),(R u65 Z71 65)⟩,⟨Z970,(R Z4913 u103 103),(R Z7852 u64 64),Z970⟩,⟨(R Z1817 u103 103),(R (R Z5541 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),Z6508,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3875,Z7625,(R Z323 u8 8)⟩,⟨(R Z1199 u88 88),(R Z5063 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2844,Z6656,Z2844,Z2844⟩⟩,⟨⟨Z511,Z4316,Z7708,Z511⟩,⟨Z1394,Z5208,Z1394,Z1394⟩,⟨Z2244,Z6130,Z2244,Z2244⟩,⟨Z3105,Z7099,Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4777 u8 8),(R Z7781 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),(R (R (R Z5351 u20 20) u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6358,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3470,Z7285,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,Z7537,(R u65 Z128 65)⟩,⟨(R Z1039 u68 68),(R Z4938 u20 20),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u4 Z1838 4),(R Z5604 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u113 Z2604 113),Z6550,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R Z4027 u8 8),(R Z7650 u88 88),(R (R Z401 u68 68) u80 80)⟩,⟨(R u93 Z1286 93),Z5091,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2164,(R Z5848 u120 120),Z2164,Z2164⟩,⟨(R u113 Z2927 113),(R Z6688 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z542,(R (R Z4551 u63 63) u127 127),Z7730,Z542⟩,⟨(R u60 Z1420 60),Z5236,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2262 60),Z6172,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3209,Z7145,Z3209,Z3209⟩⟩,⟨⟨(R Z771 u80 80),(R Z4802 u8 8),Z7798,(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5399 u20 20) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2466,Z6394,Z2466,Z2466⟩,⟨Z3528,(R Z7336 u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,Z7370,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4848 u8 8) u63 63) u127 127),Z7820,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5457,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),Z6444,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3767,(R Z7566 u64 64),Z247⟩,⟨Z1119,(R Z5002 u100 100),Z1119,Z1119⟩,⟨(R u102 Z1971 102),(R (R Z5692 u63 63) u127 127),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u49 Z2687 49),Z6592,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z475,Z4124,(R (R Z7672 u64 64) u88 88),Z475⟩,⟨Z1344,Z5143,Z1344,Z1344⟩,⟨Z2198,Z6052,Z2198,Z2198⟩,⟨Z2997,(R Z6978 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4732 u63 63) u127 127),Z7750,(R u16 Z566 16)⟩,⟨(R Z1464 u124 124),(R Z5290 u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2313 109),Z6228,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,Z7208,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3619,(R Z7394 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z930,(R (R (R Z4888 u8 8) u63 63) u127 127),Z7838,Z930⟩,⟨(R u102 Z1756 102),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2528 49),(R Z6478 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3831,Z7601,(R u102 Z289 102)⟩,⟨Z1165,(R (R Z5041 u63 63) u127 127),Z1165,Z1165⟩,⟨Z2030,(R Z5739 u120 120),Z2030,Z2030⟩,⟨Z2797,Z6624,Z2797,Z2797⟩⟩,⟨⟨Z499,(R Z4215 u100 100),Z7690,Z499⟩,⟨Z1368,Z5185,Z1368,Z1368⟩,⟨Z2230,Z6092,Z2230,Z2230⟩,⟨(R u60 Z3060 60),(R Z7033 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4753 u8 8),Z7769,(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1496 93),(R Z5321 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6272,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3405,Z7267,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3680,Z7514,(R u4 (R u1 Z90 1) 4)⟩,⟨Z982,Z4919,Z982,Z982⟩,⟨Z1824,Z5572,Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6526,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,Z3879,(R Z7636 u88 88),Z331⟩,⟨Z1210,(R (R Z5072 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2136,(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),Z2136,Z2136⟩,⟨Z2852,Z6664,Z2852,Z2852⟩⟩,⟨⟨Z522,(R Z4405 u120 120),Z7712,Z522⟩,⟨Z1406,Z5215,Z1406,Z1406⟩,⟨(R u60 Z2248 60),Z6138,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7108 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4784 u8 8) u20 20),Z7785,(R u16 Z685 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z5362 u20 20) u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z6368,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3489,(R Z7308 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z162 4) u8 8) u20 20),Z3721,Z7541,(R (R (R u4 Z162 4) u8 8) u20 20)⟩,⟨(R u29 Z1056 29),(R (R Z4944 u20 20) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u113 Z2614 113),Z6560,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,(R (R (R Z4047 u8 8) u63 63) u127 127),(R Z7654 u88 88),Z406⟩,⟨(R u93 Z1299 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,(R (R Z5856 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u60 Z2950 60),Z6696,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z546,(R (R (R Z4587 u63 63) u100 100) u127 127),Z7734,Z546⟩,⟨(R u60 Z1429 60),(R Z5243 u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2281,Z6184,Z2281,Z2281⟩,⟨(R (R Z3313 u124 124) u127 127),Z7153,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z776,(R (R Z4809 u8 8) u120 120),Z7804,Z776⟩,⟨(R u93 Z1580 93),(R (R (R Z5407 u20 20) u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2473,(R Z6404 u88 88),Z2473,Z2473⟩,⟨Z3538,Z7345,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z7375,(R u65 Z23 65)⟩,⟨Z883,(R Z4854 u8 8),Z7824,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5463 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6454 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3794,(R Z7571 u88 88),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1142 u88 88),(R Z5008 u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1975 102),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2714 113),(R Z6598 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z482,(R Z4159 u103 103),(R Z7676 u88 88),Z482⟩,⟨Z1349,(R (R Z5153 u100 100) u120 120),Z1349,Z1349⟩,⟨Z2210,Z6066,Z2210,Z2210⟩,⟨(R u60 Z3003 60),Z7004,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u4 Z573 4),(R Z4736 u8 8),Z7754,(R u4 Z573 4)⟩,⟨(R u93 Z1484 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z6242,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R Z7230 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,Z7494,(R u1 Z43 1)⟩,⟨Z934,(R (R (R (R Z4900 u8 8) u63 63) u120 120) u127 127),(R Z7842 u64 64),Z934⟩,⟨Z1788,(R (R Z5520 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u49 Z2532 49),(R Z6484 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3860,Z7608,(R u102 Z293 102)⟩,⟨Z1187,(R (R Z5050 u63 63) u127 127),Z1187,Z1187⟩,⟨Z2047,(R Z5748 u120 120),Z2047,Z2047⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6634,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z503,(R Z4240 u120 120),(R Z7696 u64 64),Z503⟩,⟨Z1377,(R Z5193 u20 20),Z1377,Z1377⟩,⟨Z2236,Z6102,Z2236,Z2236⟩,⟨(R u60 Z3067 60),Z7063,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R (R Z4767 u8 8) u63 63) u127 127),Z7773,(R (R Z617 u68 68) u80 80)⟩,⟨Z1500,(R (R Z5330 u20 20) u100 100),Z1500,Z1500⟩,⟨(R u45 Z2339 45),Z6280,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3427,Z7274,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,Z7526,(R u1 Z100 1)⟩,⟨Z988,Z4923,Z988,Z988⟩,⟨Z1830,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1830,Z1830⟩,⟨(R u49 Z2586 49),Z6534,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z343,(R Z3979 u8 8),(R (R Z7642 u64 64) u88 88),Z343⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5077 u20 20),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2155,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2155,Z2155⟩,⟨(R Z2861 u64 64),Z6674,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z530,Z4427,(R Z7717 u64 64),Z530⟩,⟨Z1410,(R (R Z5221 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u60 Z2252 60),Z6148,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3181 u64 64),Z7124,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4791 u8 8) u20 20) u103 103),Z7789,(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),(R (R (R Z5372 u20 20) u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z6374,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3496,(R Z7319 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u20 20),Z3735,Z7547,(R (R (R u4 Z166 4) u8 8) u20 20)⟩,⟨(R u93 Z1082 93),(R Z4956 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1954 102),(R (R Z5642 u63 63) u127 127),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2626,(R Z6568 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),(R Z4057 u20 20),(R (R Z7659 u64 64) u88 88),(R u65 Z434 65)⟩,⟨Z1316,(R Z5111 u120 120),Z1316,Z1316⟩,⟨Z2178,(R (R (R Z5865 u63 63) u120 120) u127 127),Z2178,Z2178⟩,⟨(R u60 Z2961 60),Z6704,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z551,(R (R (R Z4647 u63 63) u103 103) u127 127),Z7738,Z551⟩,⟨Z1441,(R Z5254 u120 120),Z1441,Z1441⟩,⟨(R (R Z2293 u100 100) u124 124),Z6196,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3317,(R Z7157 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4816 u8 8) u100 100),Z7808,(R u16 Z783 16)⟩,⟨(R u93 Z1591 93),(R (R (R (R Z5414 u20 20) u63 63) u120 120) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2483 u80 80),Z6416,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3545,Z7354,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,Z7360,(R u1 Z4 1)⟩,⟨(R u16 Z793 16),(R (R Z4828 u8 8) u100 100),Z7813,(R u16 Z793 16)⟩,⟨(R Z1628 u64 64),(R Z5433 u100 100),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2490 49),Z6428,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,Z7552,(R u65 Z221 65)⟩,⟨Z1106,(R Z4969 u100 100),Z1106,Z1106⟩,⟨(R u102 Z1962 102),(R Z5653 u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6578,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z455,Z4080,(R Z7664 u88 88),Z455⟩,⟨Z1328,Z5122,Z1328,Z1328⟩,⟨Z2185,Z6030,Z2185,Z2185⟩,⟨Z2989,(R Z6947 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z559,(R (R Z4691 u63 63) u127 127),Z7743,Z559⟩,⟨Z1450,Z5263,Z1450,Z1450⟩,⟨(R u45 Z2302 45),Z6210,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3325,Z7170,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,Z7383,(R u65 Z28 65)⟩,⟨(R Z907 u20 20),(R (R (R Z4864 u8 8) u100 100) u120 120),Z7830,(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5484 u103 103) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6464 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z281,Z3813,Z7592,Z281⟩,⟨(R Z1147 u88 88),(R (R (R Z5020 u63 63) u100 100) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1984,(R Z5727 u103 103),Z1984,Z1984⟩,⟨Z2743,Z6610,Z2743,Z2743⟩⟩,⟨⟨Z489,(R Z4176 u120 120),(R Z7682 u88 88),Z489⟩,⟨Z1356,Z5172,Z1356,Z1356⟩,⟨Z2220,Z6078,Z2220,Z2220⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7021 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),(R (R Z4743 u8 8) u103 103),Z7759,(R u16 (R u4 Z582 4) 16)⟩,⟨(R u93 Z1489 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6256,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3372,Z7249,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R Z7504 u88 88),(R u65 Z68 65)⟩,⟨Z962,Z4908,Z7849,Z962⟩,⟨(R (R Z1813 u100 100) u103 103),Z5535,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),Z6498,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z316,Z3868,(R Z7617 u64 64),Z316⟩,⟨(R Z1196 u88 88),Z5059,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z5769 u100 100),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6648,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z508,(R (R (R Z4310 u20 20) u63 63) u127 127),Z7703,Z508⟩,⟨Z1385,(R Z5203 u20 20),Z1385,Z1385⟩,⟨Z2241,(R Z6122 u88 88),Z2241,Z2241⟩,⟨(R (R u60 Z3075 60) u64 64),Z7088,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4773 u8 8),Z7778,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5342 u20 20) u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6352,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3462,Z7280,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,Z7534,(R u65 Z125 65)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4932,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1835,(R Z5600 u103 103),Z1835,Z1835⟩,⟨(R u49 Z2591 49),Z6544,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4011 u8 8) u100 100),(R Z7647 u88 88),(R Z352 u103 103)⟩,⟨(R u29 Z1261 29),(R Z5086 u20 20),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2160,(R Z5843 u120 120),Z2160,Z2160⟩,⟨Z2893,Z6682,Z2893,Z2893⟩⟩,⟨⟨Z538,(R Z4516 u100 100),Z7725,Z538⟩,⟨Z1416,(R Z5231 u120 120),Z1416,Z1416⟩,⟨(R u60 Z2258 60),Z6162,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3205,Z7131,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z729 16),(R Z4799 u8 8),(R Z7795 u64 64),(R u16 Z729 16)⟩,⟨Z1553,(R (R Z5390 u20 20) u103 103),Z1553,Z1553⟩,⟨Z2435,Z6384,Z2435,Z2435⟩,⟨Z3505,Z7327,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z7364,(R u1 Z8 1)⟩,⟨(R u16 (R Z802 u8 8) 16),(R Z4836 u8 8),(R Z7817 u64 64),(R u16 (R Z802 u8 8) 16)⟩,⟨(R Z1654 u88 88),(R (R Z5453 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2506 113),Z6436,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,Z7559,(R u65 Z233 65)⟩,⟨Z1114,(R (R Z4990 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u102 Z1967 102),(R Z5666 u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6586,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z466,Z4104,(R Z7668 u88 88),Z466⟩,⟨Z1333,(R (R Z5137 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨(R Z2994 u124 124),(R Z6972 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z563,(R (R Z4708 u63 63) u127 127),(R Z7747 u64 64),Z563⟩,⟨(R Z1461 u124 124),(R (R Z5269 u100 100) u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2309 45),Z6220,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3337,(R Z7187 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z7389,Z35⟩,⟨Z923,(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),Z7834,Z923⟩,⟨Z1736,(R (R Z5498 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2524 49),(R Z6472 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3828,Z7598,(R u102 Z286 102)⟩,⟨Z1155,Z5036,Z1155,Z1155⟩,⟨Z1999,(R Z5734 u120 120),Z1999,Z1999⟩,⟨(R u102 Z2780 102),Z6618,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z496,(R Z4192 u20 20),(R (R Z7687 u64 64) u88 88),Z496⟩,⟨Z1360,(R Z5179 u120 120),Z1360,Z1360⟩,⟨Z2224,Z6086,Z2224,Z2224⟩,⟨(R u60 Z3054 60),(R Z7026 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z595,(R Z4749 u8 8),(R Z7765 u64 64),Z595⟩,⟨(R u93 Z1493 93),(R Z5313 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6264,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3382,Z7260,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3653,(R Z7510 u88 88),(R Z87 u68 68)⟩,⟨Z971,Z4915,Z971,Z971⟩,⟨Z1819,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2557 113),Z6512,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3876,(R Z7626 u64 64),(R Z325 u8 8)⟩,⟨Z1200,Z5066,Z1200,Z1200⟩,⟨(R u109 Z2121 109),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,Z6658,Z2846,Z2846⟩⟩,⟨⟨Z512,(R Z4330 u100 100),Z7709,Z512⟩,⟨Z1395,Z5209,Z1395,Z1395⟩,⟨(R u60 Z2245 60),Z6132,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7100,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z671,(R Z4779 u8 8),Z7782,Z671⟩,⟨(R u29 Z1509 29),(R (R Z5353 u20 20) u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6362,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3471,(R Z7286 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3715,(R Z7538 u64 64),(R u65 Z129 65)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z4939 u20 20),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1839,Z5606,Z1839,Z1839⟩,⟨(R u113 Z2605 113),Z6552,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4029 u8 8),(R (R Z7651 u64 64) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1287 93),(R Z5092 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2165,(R (R (R Z5849 u63 63) u120 120) u127 127),Z2165,Z2165⟩,⟨(R u113 Z2928 113),Z6692,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z543,(R (R Z4552 u63 63) u127 127),(R Z7731 u64 64),Z543⟩,⟨(R u60 Z1423 60),(R Z5239 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2269,Z6178,Z2269,Z2269⟩,⟨Z3306,Z7148,Z3306,Z3306⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4803 u8 8) u100 100),Z7799,(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5401 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2467,Z6396,Z2467,Z2467⟩,⟨Z3531,(R Z7341 u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,Z7371,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4849 u8 8) u100 100),Z7821,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5459,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R Z6448 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3773,(R Z7568 u88 88),(R Z268 u8 8)⟩,⟨Z1127,(R Z5004 u103 103),Z1127,Z1127⟩,⟨(R u102 Z1972 102),Z5693,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2688 49),Z6594,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z478,(R Z4128 u20 20),(R Z7673 u88 88),Z478⟩,⟨Z1345,(R Z5144 u120 120),Z1345,Z1345⟩,⟨Z2199,(R Z6054 u88 88),Z2199,Z2199⟩,⟨(R Z2998 u124 124),(R Z6979 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u4 Z567 4),(R Z4733 u8 8),Z7751,(R u4 Z567 4)⟩,⟨(R u29 Z1473 29),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),(R Z6232 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,Z7210,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3620,Z7395,(R u4 (R u1 Z39 1) 4)⟩,⟨Z931,(R (R (R Z4893 u8 8) u63 63) u127 127),(R Z7839 u64 64),Z931⟩,⟨(R Z1762 u100 100),(R (R Z5508 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2529 49),(R Z6479 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z3832,(R Z7604 u64 64),Z290⟩,⟨Z1167,(R (R Z5046 u63 63) u127 127),Z1167,Z1167⟩,⟨Z2035,(R (R Z5742 u63 63) u127 127),Z2035,Z2035⟩,⟨Z2803,(R Z6628 u64 64),Z2803,Z2803⟩⟩,⟨⟨Z500,Z4227,Z7692,Z500⟩,⟨Z1369,(R (R Z5186 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2231,Z6094,Z2231,Z2231⟩,⟨(R u60 Z3061 60),Z7055,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4757 u8 8),Z7770,(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1497 93),(R Z5322 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z6274,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3413,Z7269,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3682,Z7522,(R u4 (R u1 Z91 1) 4)⟩,⟨Z983,(R (R Z4920 u63 63) u127 127),Z983,Z983⟩,⟨(R u4 Z1825 4),(R (R Z5576 u63 63) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u49 Z2577 49),Z6527,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z332,Z3881,(R Z7637 u88 88),Z332⟩,⟨Z1216,(R Z5073 u20 20),Z1216,Z1216⟩,⟨Z2146,(R (R (R Z5788 u63 63) u100 100) u127 127),Z2146,Z2146⟩,⟨Z2853,Z6666,Z2853,Z2853⟩⟩,⟨⟨Z524,(R Z4407 u120 120),Z7714,Z524⟩,⟨Z1407,Z5217,Z1407,Z1407⟩,⟨Z2249,Z6140,Z2249,Z2249⟩,⟨Z3158,(R Z7110 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z686 16),(R (R Z4785 u8 8) u20 20),(R Z7786 u64 64),(R u16 Z686 16)⟩,⟨(R u93 Z1529 93),(R (R Z5365 u20 20) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2384 45),Z6369,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3491,Z7310,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),Z3722,Z7542,(R (R u4 Z163 4) u8 8)⟩,⟨(R u93 Z1070 93),(R Z4947 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5633,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u113 Z2615 113),Z6562,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4048 u8 8) u63 63) u127 127),(R Z7655 u88 88),(R u1 Z408 1)⟩,⟨Z1304,Z5104,Z1304,Z1304⟩,⟨Z2175,(R (R (R Z5859 u63 63) u120 120) u127 127),Z2175,Z2175⟩,⟨Z2953,(R Z6699 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z547,(R (R (R Z4588 u63 63) u100 100) u127 127),Z7735,Z547⟩,⟨(R u60 Z1432 60),Z5245,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6186 u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R Z3314 u120 120) u127 127),Z7154,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u16 Z778 16),(R (R (R Z4812 u8 8) u63 63) u127 127),Z7805,(R u16 Z778 16)⟩,⟨(R u93 Z1581 93),(R (R Z5408 u20 20) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2475,Z6410,Z2475,Z2475⟩,⟨Z3540,Z7349,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7376 u64 64),(R u65 Z24 65)⟩,⟨Z900,(R (R Z4855 u8 8) u120 120),Z7825,Z900⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5466 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6456 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z3795,Z7588,(R (R Z273 u8 8) u38 38)⟩,⟨(R Z1143 u88 88),(R (R Z5011 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u102 Z1976 102),(R (R Z5707 u63 63) u127 127),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2726 113),(R Z6600 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z483,(R Z4160 u103 103),(R (R Z7677 u64 64) u88 88),Z483⟩,⟨Z1350,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1350,Z1350⟩,⟨Z2211,Z6068,Z2211,Z2211⟩,⟨(R u60 Z3009 60),Z7006,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u4 Z574 4),(R Z4737 u8 8),Z7755,(R u4 Z574 4)⟩,⟨(R u93 Z1485 93),Z5298,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6244,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3363,(R Z7234 u88 88),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,Z7496,(R u1 Z44 1)⟩,⟨Z936,(R (R (R Z4903 u8 8) u63 63) u127 127),Z7844,Z936⟩,⟨Z1789,(R Z5522 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2549 113),(R Z6486 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z294,Z3861,(R Z7611 u64 64),Z294⟩,⟨Z1190,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1190,Z1190⟩,⟨(R (R Z2053 u8 8) u38 38),(R (R (R Z5749 u63 63) u120 120) u127 127),(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6636,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z504,(R (R Z4251 u63 63) u127 127),Z7697,Z504⟩,⟨Z1380,(R Z5194 u20 20),Z1380,Z1380⟩,⟨Z2237,Z6106,Z2237,Z2237⟩,⟨(R u60 Z3068 60),Z7064,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z618,(R (R Z4768 u8 8) u20 20),Z7774,Z618⟩,⟨(R u29 Z1501 29),(R Z5335 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z6286,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3452,Z7275,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,Z7528,(R u1 Z101 1)⟩,⟨Z1017,Z4924,Z1017,Z1017⟩,⟨(R u4 Z1831 4),(R (R Z5586 u63 63) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u49 Z2587 49),Z6536,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z348 u103 103),(R Z3983 u8 8),(R Z7643 u88 88),(R Z348 u103 103)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5078 u20 20) u100 100),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2156,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z2156,Z2156⟩,⟨(R Z2862 u64 64),Z6676,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z531,Z4451,Z7719,Z531⟩,⟨Z1411,Z5224,Z1411,Z1411⟩,⟨Z2253,Z6150,Z2253,Z2253⟩,⟨(R Z3182 u64 64),Z7125,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4792 u8 8) u20 20),(R Z7790 u64 64),(R Z720 u80 80)⟩,⟨(R u93 Z1533 93),(R (R Z5376 u20 20) u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2397 45),Z6376,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3498,Z7322,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u20 20),Z3737,Z7548,(R (R (R u4 Z167 4) u8 8) u20 20)⟩,⟨(R u93 Z1083 93),Z4961,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1956 102),Z5645,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2628,Z6570,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),(R Z4058 u20 20),(R Z7660 u88 88),(R u65 Z440 65)⟩,⟨Z1321,(R (R Z5114 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2180,(R (R Z5868 u63 63) u127 127),Z2180,Z2180⟩,⟨(R u60 Z2962 60),(R Z6708 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z555,(R (R (R Z4648 u63 63) u103 103) u127 127),Z7739,Z555⟩,⟨Z1442,(R (R Z5257 u63 63) u127 127),Z1442,Z1442⟩,⟨(R (R Z2294 u100 100) u124 124),Z6198,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3318,(R Z7162 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4818 u8 8) u103 103),Z7809,(R u16 Z784 16)⟩,⟨(R u93 Z1593 93),(R (R (R Z5417 u20 20) u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2484 u80 80),Z6418,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3546,Z7355,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R Z7361 u64 64),(R u1 Z5 1)⟩,⟨(R u16 Z796 16),(R (R Z4830 u8 8) u103 103),(R Z7814 u64 64),(R u16 Z796 16)⟩,⟨Z1639,Z5438,Z1639,Z1639⟩,⟨(R u49 Z2491 49),Z6430,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,Z7554,(R u65 Z226 65)⟩,⟨Z1107,(R (R Z4978 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u102 Z1963 102),(R Z5655 u103 103),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2677 u100 100) u120 120),Z6580,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z459,(R Z4081 u100 100),(R Z7665 u88 88),Z459⟩,⟨Z1329,(R Z5123 u120 120),Z1329,Z1329⟩,⟨Z2186,Z6034,Z2186,Z2186⟩,⟨Z2991,Z6950,Z2991,Z2991⟩⟩,⟨⟨Z560,(R (R Z4692 u63 63) u127 127),Z7744,Z560⟩,⟨Z1451,(R Z5264 u120 120),Z1451,Z1451⟩,⟨(R u45 Z2305 45),Z6212,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3328,Z7180,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7385,(R u65 Z30 65)⟩,⟨Z920,(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127),(R Z7831 u64 64),Z920⟩,⟨Z1712,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R Z6466 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3818,Z7593,(R u102 Z282 102)⟩,⟨Z1148,(R Z5031 u103 103),Z1148,Z1148⟩,⟨Z1987,(R (R Z5728 u103 103) u120 120),Z1987,Z1987⟩,⟨Z2749,Z6612,Z2749,Z2749⟩⟩,⟨⟨Z491,Z4183,(R Z7683 u88 88),Z491⟩,⟨Z1357,Z5176,Z1357,Z1357⟩,⟨Z2221,Z6080,Z2221,Z2221⟩,⟨(R Z3049 u124 124),Z7022,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 (R u4 Z583 4) 16),(R Z4744 u8 8),Z7760,(R u16 (R u4 Z583 4) 16)⟩,⟨(R u93 Z1490 93),(R Z5308 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6258,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,Z7254,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R Z7505 u88 88),(R u65 Z69 65)⟩,⟨Z967,Z4910,(R Z7850 u64 64),Z967⟩,⟨(R (R Z1814 u100 100) u103 103),Z5537,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2554 113),Z6500,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z320,Z3873,Z7618,Z320⟩,⟨(R Z1197 u88 88),Z5060,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z5770 u100 100) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2841,(R Z6652 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z509,(R (R (R Z4312 u20 20) u63 63) u127 127),(R Z7704 u64 64),Z509⟩,⟨Z1389,(R (R Z5204 u20 20) u120 120),Z1389,Z1389⟩,⟨Z2242,(R Z6124 u88 88),Z2242,Z2242⟩,⟨(R (R u60 Z3077 60) u64 64),Z7091,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4774 u8 8) u100 100),Z7779,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5345 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),(R Z6354 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3463,Z7281,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,Z7535,(R u65 Z126 65)⟩,⟨(R Z1037 u88 88),(R Z4933 u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u4 Z1836 4),Z5601,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u113 Z2602 113),Z6546,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z383,(R (R Z4012 u8 8) u100 100),(R Z7648 u88 88),Z383⟩,⟨(R u29 Z1266 29),(R (R (R Z5087 u20 20) u63 63) u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2161,Z5845,Z2161,Z2161⟩,⟨(R u49 Z2895 49),Z6683,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z539,Z4527,Z7728,Z539⟩,⟨(R u60 Z1417 60),Z5233,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2259 60),(R Z6168 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3207,Z7132,Z3207,Z3207⟩⟩,⟨⟨Z750,(R Z4800 u8 8),(R Z7796 u64 64),Z750⟩,⟨(R u29 Z1554 29),(R (R Z5395 u20 20) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2450 16),Z6386,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3506,(R Z7331 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,Z7368,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4837 u8 8) u63 63) u127 127),Z7818,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1655 u80 80),(R Z5454 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),Z6440,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R Z7560 u64 64),(R u65 Z239 65)⟩,⟨Z1116,(R Z4992 u100 100),Z1116,Z1116⟩,⟨(R u102 Z1968 102),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2681,Z6588,Z2681,Z2681⟩⟩,⟨⟨Z471,(R (R Z4119 u63 63) u127 127),(R Z7669 u88 88),Z471⟩,⟨Z1335,(R Z5138 u100 100),Z1335,Z1335⟩,⟨Z2191,Z6048,Z2191,Z2191⟩,⟨(R Z2995 u124 124),(R Z6973 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z564,(R (R (R Z4719 u63 63) u120 120) u127 127),Z7748,Z564⟩,⟨(R Z1462 u124 124),(R (R (R Z5276 u63 63) u100 100) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2310 45),Z6222,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,(R Z7203 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3617,Z7390,(R u4 (R u1 Z36 1) 4)⟩,⟨Z924,(R Z4884 u8 8),Z7835,Z924⟩,⟨(R Z1737 u38 38),Z5501,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2525 49),(R Z6474 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z287,Z3829,Z7599,Z287⟩,⟨Z1158,Z5037,Z1158,Z1158⟩,⟨Z2001,Z5736,Z2001,Z2001⟩,⟨(R Z2782 u120 120),Z6620,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z497,Z4203,Z7688,Z497⟩,⟨Z1362,(R (R Z5182 u63 63) u127 127),Z1362,Z1362⟩,⟨Z2225,Z6088,Z2225,Z2225⟩,⟨(R u60 Z3055 60),Z7029,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z601,(R (R (R Z4750 u8 8) u63 63) u127 127),(R Z7767 u64 64),Z601⟩,⟨(R u93 Z1494 93),(R Z5314 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6266,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3384,(R Z7264 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3654,(R (R Z7511 u64 64) u88 88),Z88⟩,⟨Z972,Z4916,Z972,Z972⟩,⟨Z1821,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6514,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z328,Z3877,Z7630,Z328⟩,⟨Z1203,Z5068,Z1203,Z1203⟩,⟨(R u109 Z2122 109),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2847,Z6660,Z2847,Z2847⟩⟩,⟨⟨Z513,(R (R Z4367 u63 63) u127 127),Z7710,Z513⟩,⟨Z1396,Z5211,Z1396,Z1396⟩,⟨Z2246,Z6134,Z2246,Z2246⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7102,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4782 u8 8),Z7783,(R u16 Z682 16)⟩,⟨(R u29 Z1510 29),(R (R Z5355 u20 20) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),Z6364,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3472,(R Z7289 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,Z7539,(R u65 Z130 65)⟩,⟨(R (R Z1041 u68 68) u88 88),(R Z4941 u20 20),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1871,(R (R Z5607 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u113 Z2612 113),Z6554,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R (R Z4035 u8 8) u120 120),(R Z7652 u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1292 93),Z5097,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2166,(R (R Z5852 u63 63) u127 127),Z2166,Z2166⟩,⟨(R u113 Z2933 113),Z6694,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z544,(R (R Z4575 u100 100) u120 120),(R Z7732 u64 64),Z544⟩,⟨Z1425,Z5240,Z1425,Z1425⟩,⟨Z2272,Z6180,Z2272,Z2272⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7151 u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4806 u8 8),Z7801,(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z5402 u20 20) u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2469,(R Z6400 u64 64),Z2469,Z2469⟩,⟨Z3534,(R (R Z7342 u64 64) u88 88),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,Z7372,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4851 u8 8) u103 103),(R Z7822 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5460 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6450 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3774,(R Z7569 u88 88),(R (R Z269 u8 8) u38 38)⟩,⟨Z1138,Z5006,Z1138,Z1138⟩,⟨(R u102 Z1973 102),(R (R Z5697 u63 63) u127 127),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2708 113),Z6595,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z480,Z4148,(R Z7674 u88 88),Z480⟩,⟨Z1347,Z5146,Z1347,Z1347⟩,⟨Z2204,Z6058,Z2204,Z2204⟩,⟨Z2999,(R (R Z6981 u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z568,(R Z4734 u8 8),Z7752,Z568⟩,⟨(R u29 Z1477 29),(R Z5294 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z6238,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3355,Z7219,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z7489 u88 88),(R u1 Z41 1)⟩,⟨Z932,(R Z4896 u8 8),Z7840,Z932⟩,⟨Z1765,Z5514,Z1765,Z1765⟩,⟨(R u49 Z2530 49),(R Z6480 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3854,Z7605,(R u102 Z291 102)⟩,⟨Z1169,(R Z5047 u120 120),Z1169,Z1169⟩,⟨Z2036,Z5745,Z2036,Z2036⟩,⟨Z2806,Z6630,Z2806,Z2806⟩⟩,⟨⟨Z501,Z4235,Z7693,Z501⟩,⟨Z1370,(R (R (R Z5189 u63 63) u120 120) u127 127),Z1370,Z1370⟩,⟨Z2232,Z6096,Z2232,Z2232⟩,⟨(R u60 Z3062 60),Z7058,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4760 u8 8) u103 103),Z7771,(R Z614 u80 80)⟩,⟨(R u93 Z1498 93),(R (R (R Z5326 u20 20) u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z6276,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3417,Z7270,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3684,Z7523,(R u4 (R u1 Z92 1) 4)⟩,⟨Z985,(R Z4921 u20 20),Z985,Z985⟩,⟨(R u4 Z1827 4),Z5579,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u49 Z2578 49),Z6528,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z334,Z3946,(R Z7639 u88 88),Z334⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5074 u20 20),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2150,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2150,Z2150⟩,⟨Z2856,Z6668,Z2856,Z2856⟩⟩,⟨⟨Z525,(R (R Z4419 u63 63) u127 127),Z7715,Z525⟩,⟨Z1408,(R Z5218 u120 120),Z1408,Z1408⟩,⟨(R u60 Z2250 60),Z6142,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3179 u64 64),(R (R Z7117 u64 64) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z696,(R (R Z4788 u8 8) u20 20),Z7787,Z696⟩,⟨(R u93 Z1530 93),(R Z5368 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z6370,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3493,Z7312,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u20 20),Z3724,Z7543,(R (R (R u4 Z164 4) u8 8) u20 20)⟩,⟨(R u93 Z1076 93),(R (R Z4948 u20 20) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1951 102),(R (R Z5637 u63 63) u127 127),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2616 113),Z6564,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4052,(R Z7656 u88 88),(R u1 Z420 1)⟩,⟨Z1307,(R Z5107 u103 103),Z1307,Z1307⟩,⟨Z2176,(R (R Z5862 u63 63) u127 127),Z2176,Z2176⟩,⟨(R u60 Z2958 60),(R Z6700 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z548,(R Z4627 u103 103),Z7736,Z548⟩,⟨(R Z1434 u20 20),(R (R Z5246 u63 63) u127 127),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2291 u124 124),(R Z6188 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7155,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4814 u8 8),Z7806,(R u16 Z780 16)⟩,⟨(R u93 Z1582 93),(R Z5410 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2478,Z6412,Z2478,Z2478⟩,⟨Z3542,Z7351,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,Z7378,(R u65 Z25 65)⟩,⟨Z901,(R (R (R Z4858 u8 8) u63 63) u127 127),(R Z7826 u64 64),Z901⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5467 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6458 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z275,Z3799,Z7589,Z275⟩,⟨(R Z1144 u88 88),(R Z5015 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1978,(R Z5712 u100 100),Z1978,Z1978⟩,⟨Z2731,Z6602,Z2731,Z2731⟩⟩,⟨⟨Z485,Z4163,(R Z7678 u88 88),Z485⟩,⟨Z1353,(R Z5167 u103 103),Z1353,Z1353⟩,⟨Z2212,Z6070,Z2212,Z2212⟩,⟨Z3015,(R Z7008 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R u16 (R u4 Z576 4) 16),(R Z4739 u8 8),Z7756,(R u16 (R u4 Z576 4) 16)⟩,⟨(R u93 Z1486 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),(R Z6246 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3366,(R Z7235 u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R Z7500 u64 64),(R u1 Z45 1)⟩,⟨(R Z957 u20 20),Z4904,(R Z7845 u64 64),(R Z957 u20 20)⟩,⟨Z1791,Z5526,Z1791,Z1791⟩,⟨(R u113 Z2550 113),(R Z6488 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3863,Z7612,Z300⟩,⟨Z1192,(R (R Z5056 u63 63) u127 127),Z1192,Z1192⟩,⟨(R Z2055 u8 8),(R (R Z5752 u63 63) u127 127),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6640,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z505,(R (R Z4252 u63 63) u127 127),Z7698,Z505⟩,⟨Z1382,(R Z5195 u20 20),Z1382,Z1382⟩,⟨Z2238,Z6114,Z2238,Z2238⟩,⟨(R u60 Z3072 60),Z7082,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4769 u8 8),(R Z7775 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z5336 u20 20) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6290 u64 64),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3456,(R Z7277 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,(R Z7530 u64 64),(R u1 Z102 1)⟩,⟨Z1019,Z4926,Z1019,Z1019⟩,⟨Z1832,(R Z5588 u100 100),Z1832,Z1832⟩,⟨(R u49 Z2588 49),Z6538,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z349 u103 103),(R Z3984 u8 8),(R Z7644 u88 88),(R Z349 u103 103)⟩,⟨Z1254,(R Z5081 u20 20),Z1254,Z1254⟩,⟨Z2157,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2157,Z2157⟩,⟨(R Z2864 u64 64),Z6678,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z533,(R (R Z4467 u63 63) u127 127),Z7720,Z533⟩,⟨Z1412,(R Z5227 u103 103),Z1412,Z1412⟩,⟨(R u60 Z2254 60),Z6154,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3183,Z7126,Z3183,Z3183⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4794 u8 8) u20 20),Z7792,(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5377 u20 20) u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z6378,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3500,Z7323,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z194,Z3739,Z7549,Z194⟩,⟨Z1091,(R Z4962 u120 120),Z1091,Z1091⟩,⟨(R u102 Z1957 102),(R (R Z5646 u63 63) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u60 Z2645 60),Z6572,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4059 u20 20),(R Z7661 u88 88),(R u65 Z441 65)⟩,⟨Z1322,(R Z5119 u103 103),Z1322,Z1322⟩,⟨Z2182,(R (R (R Z5871 u63 63) u120 120) u127 127),Z2182,Z2182⟩,⟨Z2965,(R Z6712 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z556,Z4655,(R Z7740 u64 64),Z556⟩,⟨Z1444,(R Z5258 u100 100),Z1444,Z1444⟩,⟨(R u45 Z2298 45),Z6202,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,Z7165,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z787 16),(R Z4821 u8 8),Z7810,(R u16 Z787 16)⟩,⟨Z1606,Z5418,Z1606,Z1606⟩,⟨(R Z2485 u80 80),Z6420,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3547,Z7356,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,Z7362,(R u1 Z6 1)⟩,⟨(R u16 (R Z798 u8 8) 16),(R Z4831 u8 8),Z7815,(R u16 (R Z798 u8 8) 16)⟩,⟨Z1645,(R Z5439 u120 120),Z1645,Z1645⟩,⟨(R u49 Z2497 49),Z6432,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,Z7555,(R u65 Z227 65)⟩,⟨Z1108,(R Z4981 u100 100),Z1108,Z1108⟩,⟨(R u102 Z1965 102),Z5658,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6582,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z460,(R Z4083 u100 100),(R (R Z7666 u64 64) u88 88),Z460⟩,⟨Z1330,Z5125,Z1330,Z1330⟩,⟨Z2187,Z6036,Z2187,Z2187⟩,⟨Z2992,Z6951,Z2992,Z2992⟩⟩,⟨⟨Z561,Z4703,Z7745,Z561⟩,⟨Z1453,Z5266,Z1453,Z1453⟩,⟨(R u45 Z2306 45),Z6214,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,Z7181,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,Z7386,(R u65 Z32 65)⟩,⟨Z921,(R (R Z4878 u8 8) u103 103),(R Z7832 u64 64),Z921⟩,⟨(R Z1734 u38 38),Z5489,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2522,(R Z6468 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z284,Z3823,(R Z7596 u64 64),Z284⟩,⟨Z1149,(R (R Z5032 u103 103) u120 120),Z1149,Z1149⟩,⟨Z1996,(R Z5730 u103 103),Z1996,Z1996⟩,⟨(R Z2757 u38 38),Z6614,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z492,(R (R Z4187 u63 63) u127 127),(R (R Z7684 u64 64) u88 88),Z492⟩,⟨Z1358,(R (R Z5177 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2222,Z6082,Z2222,Z2222⟩,⟨(R (R Z3050 u124 124) u127 127),Z7023,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u4 Z585 4),(R Z4746 u8 8),Z7761,(R u4 Z585 4)⟩,⟨(R u93 Z1491 93),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6260,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,Z7257,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7506 u88 88),(R u65 Z70 65)⟩,⟨Z968,(R Z4911 u100 100),(R Z7851 u64 64),Z968⟩,⟨(R Z1815 u100 100),Z5540,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2555 113),Z6502,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3874,Z7624,(R Z321 u8 8)⟩,⟨(R Z1198 u88 88),Z5062,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5772 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,Z6654,Z2843,Z2843⟩⟩,⟨⟨Z510,Z4314,Z7705,Z510⟩,⟨Z1390,(R (R (R Z5207 u20 20) u63 63) u127 127),Z1390,Z1390⟩,⟨Z2243,Z6126,Z2243,Z2243⟩,⟨(R (R u60 Z3078 60) u64 64),Z7097,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4776 u8 8) u103 103),Z7780,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5350 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),(R Z6356 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3464,Z7284,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,Z7536,(R u65 Z127 65)⟩,⟨(R (R Z1038 u68 68) u88 88),(R (R Z4936 u63 63) u127 127),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u4 Z1837 4),Z5603,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u113 Z2603 113),Z6548,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R Z4023 u8 8),(R Z7649 u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1281 93),Z5089,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2162,(R (R Z5846 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u113 Z2921 113),Z6684,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z541,Z4547,(R Z7729 u64 64),Z541⟩,⟨Z1419,(R (R Z5234 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u60 Z2261 60),Z6170,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3208,(R Z7144 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z768,(R Z4801 u8 8),Z7797,Z768⟩,⟨(R u29 Z1555 29),(R (R (R (R Z5396 u20 20) u63 63) u103 103) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u64 64),Z6388,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3527,(R Z7335 u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z7369 u64 64),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4844 u8 8),Z7819,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5456 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z6442,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3765,(R Z7563 u64 64),Z244⟩,⟨Z1117,(R (R Z5001 u63 63) u127 127),Z1117,Z1117⟩,⟨(R u102 Z1969 102),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2682 49),Z6590,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z472,(R (R Z4120 u63 63) u127 127),(R Z7671 u88 88),Z472⟩,⟨Z1343,(R Z5140 u103 103),Z1343,Z1343⟩,⟨Z2197,Z6050,Z2197,Z2197⟩,⟨(R Z2996 u124 124),(R Z6975 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z565,(R (R Z4731 u63 63) u127 127),Z7749,Z565⟩,⟨(R Z1463 u124 124),(R Z5285 u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2312 45),Z6224,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,Z7207,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3618,Z7393,(R u4 (R u1 Z37 1) 4)⟩,⟨Z925,(R Z4887 u8 8),(R Z7836 u64 64),Z925⟩,⟨(R u102 Z1755 102),(R (R Z5502 u63 63) u127 127),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2526 49),(R Z6476 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3830,Z7600,(R u102 Z288 102)⟩,⟨Z1160,(R Z5038 u120 120),Z1160,Z1160⟩,⟨Z2003,(R (R Z5737 u63 63) u127 127),Z2003,Z2003⟩,⟨Z2787,Z6622,Z2787,Z2787⟩⟩,⟨⟨Z498,Z4212,Z7689,Z498⟩,⟨Z1363,(R Z5183 u120 120),Z1363,Z1363⟩,⟨Z2229,Z6090,Z2229,Z2229⟩,⟨(R u60 Z3056 60),(R Z7030 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z607,(R Z4751 u8 8),(R Z7768 u64 64),Z607⟩,⟨(R u93 Z1495 93),(R (R Z5317 u20 20) u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),Z6270,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3385,Z7266,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3656,Z7512,(R u4 (R u1 Z89 1) 4)⟩,⟨Z979,(R Z4917 u120 120),Z979,Z979⟩,⟨(R u4 Z1822 4),(R (R Z5571 u63 63) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2575,Z6524,Z2575,Z2575⟩⟩,⟨⟨Z329,Z3878,(R Z7633 u88 88),Z329⟩,⟨Z1205,(R Z5069 u120 120),Z1205,Z1205⟩,⟨Z2133,(R (R Z5784 u100 100) u120 120),Z2133,Z2133⟩,⟨Z2850,Z6662,Z2850,Z2850⟩⟩,⟨⟨Z519,(R Z4382 u100 100),(R Z7711 u64 64),Z519⟩,⟨Z1400,(R Z5214 u103 103),Z1400,Z1400⟩,⟨Z2247,Z6136,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7103,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z684 16),(R (R (R Z4783 u8 8) u63 63) u127 127),Z7784,(R u16 Z684 16)⟩,⟨(R u93 Z1527 93),(R Z5357 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,Z6366,Z2382,Z2382⟩,⟨Z3488,(R Z7291 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3718,Z7540,(R Z139 u68 68)⟩,⟨(R u29 Z1044 29),(R (R Z4942 u20 20) u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1886 45),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2613 113),Z6556,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R Z4043 u8 8),(R Z7653 u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1293 93),(R Z5098 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,Z5855,Z2170,Z2170⟩,⟨Z2946,Z6695,Z2946,Z2946⟩⟩,⟨⟨Z545,(R (R (R Z4586 u63 63) u100 100) u127 127),Z7733,Z545⟩,⟨(R u60 Z1426 60),Z5242,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2275,Z6182,Z2275,Z2275⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7152,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4808 u8 8),Z7803,(R Z774 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5404 u20 20) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2472,(R Z6402 u88 88),Z2472,Z2472⟩,⟨Z3536,Z7344,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,Z7374,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4852 u8 8),Z7823,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5462,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6451 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3793,(R Z7570 u88 88),(R (R Z270 u8 8) u38 38)⟩,⟨Z1140,Z5007,Z1140,Z1140⟩,⟨(R u102 Z1974 102),(R (R Z5701 u63 63) u127 127),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u113 Z2713 113),Z6596,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z481,(R Z4151 u100 100),(R Z7675 u88 88),Z481⟩,⟨Z1348,(R (R Z5147 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2209,Z6062,Z2209,Z2209⟩,⟨(R u60 Z3002 60),Z6995,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),(R (R Z4735 u8 8) u20 20),(R Z7753 u64 64),(R u16 (R u4 Z570 4) 16)⟩,⟨(R u29 Z1483 29),Z5296,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z6240,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,Z7222,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7493,(R u1 Z42 1)⟩,⟨Z933,(R (R (R Z4897 u8 8) u63 63) u127 127),(R Z7841 u64 64),Z933⟩,⟨Z1770,(R Z5517 u120 120),Z1770,Z1770⟩,⟨(R u49 Z2531 49),(R Z6481 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3858,Z7607,(R u102 Z292 102)⟩,⟨Z1172,Z5049,Z1172,Z1172⟩,⟨Z2038,(R (R Z5746 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2810,Z6632,Z2810,Z2810⟩⟩,⟨⟨Z502,Z4236,Z7695,Z502⟩,⟨Z1374,(R (R Z5192 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2235,(R Z6100 u64 64),Z2235,Z2235⟩,⟨(R u60 Z3066 60),Z7061,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4763 u8 8),Z7772,(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1499 93),(R Z5328 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),Z6278,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3422,Z7273,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3686,Z7524,(R u1 Z99 1)⟩,⟨Z986,Z4922,Z986,Z986⟩,⟨(R u4 Z1828 4),(R (R Z5580 u63 63) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2579 49),(R Z6532 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,(R Z3976 u8 8),(R Z7641 u88 88),Z340⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5075 u20 20),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2151,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2151,Z2151⟩,⟨Z2859,(R Z6672 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z528,(R (R Z4420 u63 63) u127 127),Z7716,Z528⟩,⟨Z1409,Z5220,Z1409,Z1409⟩,⟨Z2251,Z6146,Z2251,Z2251⟩,⟨(R Z3180 u64 64),Z7121,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4789 u8 8) u20 20) u100 100),Z7788,(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5369 u20 20) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),Z6372,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3495,Z7313,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u20 20),Z3733,Z7544,(R (R u4 Z165 4) u20 20)⟩,⟨(R u93 Z1077 93),(R (R (R Z4951 u20 20) u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1953 102),Z5638,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2617 113),(R Z6566 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z429,Z4056,(R Z7658 u88 88),Z429⟩,⟨Z1315,Z5109,Z1315,Z1315⟩,⟨Z2177,(R Z5864 u120 120),Z2177,Z2177⟩,⟨(R u60 Z2959 60),Z6702,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z550,(R Z4631 u103 103),Z7737,Z550⟩,⟨Z1440,Z5253,Z1440,Z1440⟩,⟨(R (R Z2292 u100 100) u124 124),Z6194,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7156,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4815 u8 8),(R Z7807 u64 64),(R u16 Z781 16)⟩,⟨(R u93 Z1590 93),(R (R (R Z5411 u20 20) u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2482,Z6414,Z2482,Z2482⟩,⟨Z3543,Z7353,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,Z7381,(R u65 Z26 65)⟩,⟨(R Z904 u20 20),(R (R (R Z4860 u8 8) u100 100) u103 103),Z7828,(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5469 u100 100) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6460 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z276,Z3800,Z7590,Z276⟩,⟨(R Z1145 u88 88),(R Z5016 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1982,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1982,Z1982⟩,⟨Z2734,Z6606,Z2734,Z2734⟩⟩,⟨⟨Z486,Z4172,(R Z7680 u88 88),Z486⟩,⟨Z1354,(R (R Z5168 u103 103) u120 120),Z1354,Z1354⟩,⟨Z2217,Z6072,Z2217,Z2217⟩,⟨(R (R Z3046 u124 124) u127 127),Z7011,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u4 Z579 4),(R Z4740 u8 8),Z7757,(R u4 Z579 4)⟩,⟨(R u93 Z1487 93),(R Z5303 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),(R Z6248 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3368,Z7241,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R Z7502 u88 88),(R u65 Z66 65)⟩,⟨(R Z959 u20 20),(R Z4905 u20 20),Z7846,(R Z959 u20 20)⟩,⟨Z1811,(R Z5528 u120 120),Z1811,Z1811⟩,⟨(R u113 Z2551 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z314,Z3864,Z7613,Z314⟩,⟨Z1193,(R Z5057 u20 20),Z1193,Z1193⟩,⟨(R (R Z2056 u8 8) u38 38),(R (R (R Z5764 u100 100) u103 103) u120 120),(R (R Z2056 u8 8) u38 38),(R (R Z2056 u8 8) u38 38)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6644,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z506,(R Z4265 u20 20),Z7700,Z506⟩,⟨Z1383,(R Z5197 u20 20),Z1383,Z1383⟩,⟨Z2239,Z6116,Z2239,Z2239⟩,⟨(R (R u60 Z3073 60) u64 64),Z7085,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4770 u8 8),Z7776,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R (R (R Z5339 u20 20) u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),(R Z6292 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3458,Z7278,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,Z7531,(R u1 Z103 1)⟩,⟨Z1024,(R Z4927 u100 100),Z1024,Z1024⟩,⟨(R u4 Z1833 4),Z5593,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u49 Z2589 49),Z6540,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z350 u103 103),(R Z3990 u8 8),(R Z7645 u88 88),(R Z350 u103 103)⟩,⟨(R u29 Z1255 29),(R Z5083 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2158,(R Z5839 u120 120),Z2158,Z2158⟩,⟨(R Z2865 u64 64),Z6680,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z534,(R (R Z4511 u63 63) u127 127),Z7721,Z534⟩,⟨Z1413,Z5228,Z1413,Z1413⟩,⟨(R u60 Z2256 60),Z6156,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3195,Z7129,Z3195,Z3195⟩⟩,⟨⟨Z722,(R (R (R Z4795 u8 8) u20 20) u120 120),(R Z7793 u64 64),Z722⟩,⟨(R u93 Z1535 93),(R (R (R Z5378 u20 20) u100 100) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z6380,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3501,Z7324,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3741,Z7550,(R u1 Z195 1)⟩,⟨Z1095,(R (R Z4965 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u102 Z1960 102),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2651 u20 20),Z6574,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z446 65),Z4065,(R Z7662 u88 88),(R u65 Z446 65)⟩,⟨Z1323,Z5120,Z1323,Z1323⟩,⟨Z2183,(R Z5906 u88 88),Z2183,Z2183⟩,⟨Z2978,Z6925,Z2978,Z2978⟩⟩,⟨⟨Z557,(R (R Z4671 u63 63) u127 127),Z7741,Z557⟩,⟨Z1445,(R Z5260 u103 103),Z1445,Z1445⟩,⟨(R u45 Z2299 45),Z6204,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,Z7167,Z3320,Z3320⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4822 u8 8) u120 120),(R Z7811 u64 64),(R u16 Z789 16)⟩,⟨(R u16 Z1620 16),(R Z5427 u120 120),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2486 u80 80),Z6424,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3550,Z7357,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34242 ok34242)
