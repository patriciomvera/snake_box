import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s36219 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3195205) (lf 7969876223440722624526) (lf 548869)) (node (lf 88859811120685952352403462) (lf 954870336271843392) (lf 8560226107782356140102) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 7822194193255813709854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 963875879145537600) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 109961364447366) (lf 3178869) (lf 7674728322658879438870) (lf 109961364447366)) (node (lf 1433647) (lf 1144031961552699427) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 9371900839435329765406) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826438324271) (lf 9372026969911710318676) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004465171) (lf 900805692213452828) (lf 130856380121176) (lf 29139004465171)) (node (lf 64324987412517) (lf 83567984427032) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 9371954890327439704108) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 7305658325498614562824) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330573011789929414664) (lf 1008913530458210348) (lf 118758396592166) (lf 10330573011789929414664)) (node (lf 1466539) (lf 7822203199355556839452) (lf 1466539) (lf 1466539)) (node (lf 122060556353738) (lf 9371810779537410097204) (lf 122060556353738) (lf 122060556353738)) (node (lf 3375377) (lf 114358605185036) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3391829) (lf 101165002326036) (lf 1597579)) (node (lf 3825606693) (lf 1008916280780783688) (lf 3825606693) (lf 3825606693)) (node (lf 118210990497927) (lf 810734797969588254) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 9371954901322555981888) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3441021) (lf 1343524) (lf 42334217805837)) (node (lf 131403384971407) (lf 85772107743256) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448841) (lf 810742494550982700) (lf 5436448841) (lf 5436448841)) (node (lf 1144045712696983726) (lf 6493893499862860808200) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108257235077) (lf 774706000279396382) (lf 8707610890496253411364) (lf 117108257235077)) (node (lf 134702591025317) (lf 8855337958876459368472) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 1144009971319881774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280365782) (lf 7674674271766769500168) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 972878684850667656) (lf 963865983540641827) (lf 107763951239216) (lf 972878684850667656)) (node (lf 12685058221) (lf 10469425180) (lf 12685058221) (lf 12685058221)) (node (lf 193520556769360) (lf 139650057355316) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522845) (lf 101164465455116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 7305739396888977145876) (lf 11074183301)) (node (lf 3154468875) (lf 131954482479180) (lf 3154468875) (lf 3154468875)) (node (lf 48933166964745) (lf 1008893184392478750) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742795) (lf 8855401035659521736776) (lf 7315742795) (lf 7315742795))) (node (node (lf 86871016292486) (lf 878300893584719896) (lf 130853695766576) (lf 86871016292486)) (node (lf 62126769446959) (lf 8264852997332330070040) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151123) (lf 1008900880973873196) (lf 5839151123) (lf 5839151123)) (node (lf 132507057856689) (lf 7231799291609604079624) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 30238247673863) (lf 10940039198) (lf 9002902910864219226148) (lf 30238247673863)) (node (lf 65424633258007) (lf 9371909843336049639448) (lf 65424633258007) (lf 65424633258007)) (node (lf 12691792317210438565960) (lf 954858784151928878) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 134155989614776) (lf 9076689871766028861448) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 157234323775502) (lf 954862082686738484) (lf 7674728341350577111096) (lf 157234323775502)) (node (lf 12953575583) (lf 7896107269240841109532) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 1144019866924613686) (lf 1990885) (lf 1990885)) (node (lf 3375405) (lf 8781325797102559870990) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 127553416003606) (lf 13355835527)) (node (lf 90673421184014633310388236) (lf 17046986878) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119311039013063) (lf 8855337962174994251806) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693645) (lf 1080987063388209228) (lf 7315693645) (lf 7315693645))) (node (node (lf 10035389090457404407816) (lf 963853888912908312) (lf 127556503011396) (lf 10035389090457404407816)) (node (lf 131953275027628) (lf 783709903146827800) (lf 131953275027628) (lf 131953275027628)) (node (lf 12544308434414017740820) (lf 954857684640301100) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880275) (lf 129751499767816) (lf 16577880275) (lf 16577880275))) (node (node (lf 963857191877664914) (lf 94568939175980) (lf 8707655927592038826022) (lf 963857191877664914)) (node (lf 4362543129) (lf 6420241642551826022428) (lf 4362543129) (lf 4362543129)) (node (lf 123709622493337) (lf 8855446057362144362542) (lf 123709622493337) (lf 123709622493337)) (node (lf 1148553160883421374) (lf 5534662810227242549260) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3557138469) (lf 117658683621430) (lf 9003074058645175894072) (lf 3557138469)) (node (lf 869299194305118384) (lf 8265096193911231774748) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 17046683702) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 6789149494732342476814) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 8560181040999756775438) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 1144019866924638272) (lf 8560262136579375169606) (lf 126455045701766)) (node (lf 117111478853765) (lf 9371720695450234617886) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 116561118134336) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033287691) (lf 3211639) (lf 7969930271034297679894) (lf 5033287691)) (node (lf 61026049810471) (lf 1080987068958376032) (lf 61026049810471) (lf 61026049810471)) (node (lf 128656485138570) (lf 8855446048566051340318) (lf 128656485138570) (lf 128656485138570)) (node (lf 140203907735787) (lf 9372026976508780085344) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004465157) (lf 10940022812) (lf 1900648) (lf 29139004465157)) (node (lf 64325255864341) (lf 1008889885857595416) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 98967723868206) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975162455) (lf 8707610875103090622472) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 101715094462613) (lf 1144008874291871788) (lf 129753513033766) (lf 101715094462613)) (node (lf 4362575917) (lf 9371729701549977747484) (lf 4362575917) (lf 4362575917)) (node (lf 123160135106716) (lf 8855337974269622157364) (lf 123160135106716) (lf 123160135106716)) (node (lf 3277077) (lf 1146892) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 118757188632596) (lf 1409392645)) (node (lf 7046897701) (lf 622659) (lf 7046897701) (lf 7046897701)) (node (lf 1035937878814244998) (lf 98966650126366) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 963880277192048712) (lf 15503777959) (lf 15503777959))) (node (node (lf 85771370446980) (lf 3359103) (lf 114360350015526) (lf 85771370446980)) (node (lf 8781442908838841073806) (lf 8855139800492854706200) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192777) (lf 98967589650476) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 7969633025762309292040) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136348821) (lf 810734798842003486) (lf 8560081973902582349860) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 1008889885857775640) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 7822284274044454305838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798361) (lf 9002839845076273135624) (lf 16577798361) (lf 16577798361))) (node (node (lf 156134677913620) (lf 1008913530592428078) (lf 9076689893756261417008) (lf 156134677913620)) (node (lf 1564735) (lf 1144000075715231772) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 8265105214304626065460) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473695) (lf 7969885229540465754124) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 7674737328758622568468) (lf 4764803079)) (node (lf 11611234443) (lf 139651063988300) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 864777994974527518) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 14227767372) (lf 15906726059) (lf 15906726059))) (node (node (lf 783713206178758790) (lf 864774695835664408) (lf 107764488110136) (lf 783713206178758790)) (node (lf 4362477613) (lf 6641602569237720039448) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 105564659515436) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 8559964864919107715080) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 47830836371463) (lf 954870333990141982) (lf 9076770951952484466724) (lf 47830836371463)) (node (lf 93696104730989123407855638) (lf 6420178592157042720796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 1144009971320061998) (lf 123709622509781) (lf 123709622509781)) (node (lf 25502253116) (lf 8707800026287440527368) (lf 25502253116) (lf 25502253116))) (node (node (lf 122058542669974) (lf 1080971125033140276) (lf 7969885253729721565240) (lf 122058542669974)) (node (lf 17114325151) (lf 10469605404) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 1080973869248479286) (lf 1990887) (lf 1990887)) (node (lf 3506477) (lf 96766553096206) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 7969732112650693017622) (lf 7305658333200028598407)) (node (lf 97318390292645) (lf 963886881576763476) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 963857187447865374) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873069) (lf 123159530176596) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1543675923) (lf 1080947480969371672) (lf 114362497499206) (lf 1543675923)) (node (lf 1466419) (lf 8264925054926368129048) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 116559775957036) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 6493992579054663139336) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 900827139401121836) (lf 7969822193439333613606) (lf 1253401)) (node (lf 12953526425) (lf 7379472334386467536924) (lf 12953526425) (lf 12953526425)) (node (lf 15101272265) (lf 900818886352879668) (lf 15101272265) (lf 15101272265)) (node (lf 3219847) (lf 7305550241306580729868) (lf 3219847) (lf 3219847))) (node (node (lf 125906229502117) (lf 123158389325878) (lf 7674737355146901635140) (lf 125906229502117)) (node (lf 106115490054320) (lf 8855401011470265925660) (lf 106115490054320) (lf 106115490054320)) (node (lf 7852564517) (lf 1080981565829988406) (lf 7852564517) (lf 7852564517)) (node (lf 3473723) (lf 91268994875406) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 8781623034677966864398) (lf 1335429)) (node (lf 2617548809) (lf 13422362691) (lf 8560262142076933308496) (lf 2617548809)) (node (lf 1026930679425286276) (lf 7379481342685233922078) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 139650862661696) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3309943) (lf 91270471270436) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 5829873772398985314328) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162573) (lf 7084333445201925619756) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735727) (lf 6789032397843495747592) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516071190675) (lf 954870333855924252) (lf 1998964) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 105563317338136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511405016791359471638) (lf 864786790262161454) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13798700558169410289718) (lf 7231916385199915925512) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 101715094446217) (lf 95661135872035) (lf 7674674293757002055728) (lf 101715094446217)) (node (lf 4094074909) (lf 810733699934355484) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 963869282075770932) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 8707610877302113878028) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3211609) (lf 1212436) (lf 4630814725)) (node (lf 7046832137) (lf 116553870311491) (lf 7046832137) (lf 7046832137)) (node (lf 44535120453701) (lf 8855247890182446678046) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960349040712) (lf 116561655005256) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171471) (lf 3506559) (lf 130853024677926) (lf 1171471)) (node (lf 1450033) (lf 6641539518842936737816) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 8855247897879028072492) (lf 132506252353737) (lf 132506252353737)) (node (lf 111225344864161882050265136) (lf 81372987424776) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7822230220957885309074) (lf 86865915330590) (lf 8560118002699601379364) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 117657945423896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603545) (lf 9371810776238875213870) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443580601) (lf 7969876220142187741192) (lf 16443580601) (lf 16443580601))) (node (node (lf 103364630315148) (lf 878307492533633076) (lf 114361021104176) (lf 103364630315148)) (node (lf 8523358271) (lf 7822284264148849655836) (lf 8523358271) (lf 8523358271)) (node (lf 123709823844560) (lf 9371954894725486215220) (lf 123709823844560) (lf 123709823844560)) (node (lf 3309861) (lf 8707908114877520871436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 7969930269934786052116) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 14362001475) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 8265006123018195828766) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941613) (lf 17046683724) (lf 1941613) (lf 1941613))) (node (node (lf 3288457225) (lf 83567984533528) (lf 127555697705016) (lf 3288457225)) (node (lf 7583834161) (lf 94568200896536) (lf 7583834161) (lf 7583834161)) (node (lf 64327135158293) (lf 8855301941074556616748) (lf 64327135158293) (lf 64327135158293)) (node (lf 1085497268139327664) (lf 91268592222216) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118207768879251) (lf 1008893184392585246) (lf 127554355527716) (lf 118207768879251)) (node (lf 3825655861) (lf 7379409283991684235292) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509769) (lf 131953073193006) (lf 123709622509769) (lf 123709622509769)) (node (lf 1720444884563640382) (lf 8707836055084459556872) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 319523) (lf 109955995164726) (lf 7969930289725995352120) (lf 319523)) (node (lf 11806208975238779568176) (lf 1080949679992700956) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 117653516156982) (lf 1925315) (lf 1925315)) (node (lf 3277107) (lf 114358739402766) (lf 3277107) (lf 3277107)))) (node (node (node (lf 598025) (lf 3244399) (lf 7305703369191469744150) (lf 598025)) (node (lf 103915728511117) (lf 1144030864524427348) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 116558836432926) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218402152620) (lf 131955757547606) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013707411) (lf 1144021517937393688) (lf 1622086) (lf 12013707411)) (node (lf 12148170899) (lf 7084360455804573614104) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 139649520484396) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852564533) (lf 7969732104954111623176) (lf 7852564533) (lf 7852564533))) (node (node (lf 31337759301641) (lf 11544059948) (lf 101166210285606) (lf 31337759301641)) (node (lf 516139) (lf 7895981168451274506268) (lf 516139) (lf 516139)) (node (lf 8265118743802991411352) (lf 1008905279020384308) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3326211) (lf 82472767504396) (lf 3326211) (lf 3326211))) (node (node (lf 1026915284114751620) (lf 139651063988278) (lf 7969930296323065118788) (lf 1026915284114751620)) (node (lf 680003) (lf 9372026939125384740892) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 900825483691229248) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 7674638246268285353998) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 7674521155976508391444) (lf 1335431)) (node (lf 7046832167) (lf 954873085252239432) (lf 130855843250256) (lf 7046832167)) (node (lf 56630687883271) (lf 7895990176750040891422) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577798375) (lf 9371900858127027437632) (lf 16577798375) (lf 16577798375))) (node (node (lf 1946263557) (lf 3219847) (lf 114360215797796) (lf 1946263557)) (node (lf 97318524477583) (lf 702645108377616408) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124496039062568972) (lf 7895990184446622285868) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9372026984762366017710) (lf 7969624018563054534664) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 86321931657349) (lf 1008913529384468508) (lf 7231871364596804927524) (lf 86321931657349)) (node (lf 103916265447589) (lf 9371810764144247308312) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 954858784151748654) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 8560081958509419560968) (lf 17114783959) (lf 17114783959))) (node (node (lf 828746454143238280) (lf 900827139535339566) (lf 7305793455477668479024) (lf 828746454143238280)) (node (lf 499741) (lf 9371756723147742019612) (lf 499741) (lf 499741)) (node (lf 193520556769360) (lf 116560312827956) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391773) (lf 7969786150348663422988) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 7305703368091958116372) (lf 13221568645)) (node (lf 10920940896786848202760) (lf 123156241842252) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 48933703852103) (lf 86866519310366) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241481) (lf 139651399532616) (lf 15638241481) (lf 15638241481))) (node (node (lf 25840603750407) (lf 878288798956634136) (lf 114361021104176) (lf 25840603750407)) (node (lf 62125695688749) (lf 711652309108768792) (lf 62125695688749) (lf 62125695688749)) (node (lf 131956429430984) (lf 94563100704812) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192107185) (lf 8559955857719852957704) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 900806791725080606) (lf 7305793448880598712356) (lf 1237015)) (node (lf 65424767508531) (lf 8855392002071987912728) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332287332425) (lf 7896107279136445759534) (lf 53332287332425) (lf 53332287332425)) (node (lf 135256306679992) (lf 7674737322161552801800) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 990895282651824268) (lf 107214463926324) (lf 127555160834096) (lf 990895282651824268)) (node (lf 4228243487) (lf 9371810766343270563868) (lf 4228243487) (lf 4228243487)) (node (lf 942147) (lf 954868679756480566) (lf 942147) (lf 942147)) (node (lf 3195179) (lf 8781316789903305113614) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 101165136543766) (lf 11208302727)) (node (lf 59926672416781) (lf 16107044899) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135164195684672269221896) (lf 109961766567966) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7584194661) (lf 1144030862041055308) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435924489) (lf 10201096216) (lf 1507384) (lf 5435924489)) (node (lf 132503030849709) (lf 9371720692151699734552) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327135043605) (lf 7822320301741961707564) (lf 64327135043605) (lf 64327135043605)) (node (lf 7718199347) (lf 108860778528776) (lf 7718199347) (lf 7718199347))) (node (node (lf 118208171532435) (lf 1144001175226966046) (lf 6789194543922755797030) (lf 118208171532435)) (node (lf 3825655833) (lf 7895918118056491204636) (lf 3825655833) (lf 3825655833)) (node (lf 119311441666201) (lf 9371900848231422787630) (lf 119311441666201) (lf 119311441666201)) (node (lf 140204243271902) (lf 9076842994153359736840) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1368227) (lf 1335350) (lf 8560262128882793775160) (lf 1368227)) (node (lf 1441187618913452080) (lf 123155772080156) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8929278100447367282850) (lf 14227767350) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 1163278) (lf 3359031) (lf 3359031)))) (node (node (node (lf 83572078723204) (lf 3375473) (lf 7305739397988488773654) (lf 83572078723204)) (node (lf 8707655931444491223180) (lf 1080981565829988387) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769540) (lf 139648580960286) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 139654083887216) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 878297595318222876) (lf 130855843250256) (lf 14161436819)) (node (lf 31339638579237) (lf 8855247886883911794712) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834291348) (lf 8265105209906579554348) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662517) (lf 90169080578056) (lf 16443662517) (lf 16443662517))) (node (node (lf 48929945329673) (lf 954857689941966892) (lf 108862791794726) (lf 48929945329673)) (node (lf 1548467) (lf 783712100693688348) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 105565196386356) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 96766418878476) (lf 3482023) (lf 3482023))) (node (node (lf 3691372583) (lf 12885450816) (lf 8560262135479863541828) (lf 3691372583)) (node (lf 1728707) (lf 7084324430306089467934) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 8855337980866691924032) (lf 15906676901) (lf 15906676901)) (node (lf 3506497) (lf 96766553096206) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548871) (lf 3260741) (lf 8560172033800502018062) (lf 548871)) (node (lf 95668720124038) (lf 963875879145463872) (lf 8707800060372300988486) (lf 95668720124038)) (node (lf 97926681115941660810297348) (lf 7895981169550786134046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1008911876090331200) (lf 1892455) (lf 1892455))) (node (node (lf 109961364447364) (lf 3228021) (lf 8560172038198548529174) (lf 109961364447364)) (node (lf 26941189349391) (lf 1144031964036055126) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443753096) (lf 8265105202209998159902) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438291503) (lf 8855446079352376918102) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 29139004497941) (lf 900827138327379996) (lf 134154915053656) (lf 29139004497941)) (node (lf 64324987412501) (lf 10200989720) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 9372026947921477763116) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 7674593206973476683784) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 1080958479508570156) (lf 8707908129171172032550) (lf 10330573028832560988168)) (node (lf 104466222563498) (lf 7895990175650529263644) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101305045) (lf 109963242962996) (lf 15101305045) (lf 15101305045)) (node (lf 3408145) (lf 118756651761676) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3424597) (lf 107762072190996) (lf 1335443)) (node (lf 3288637449) (lf 1080973874818842696) (lf 3288637449) (lf 3288637449)) (node (lf 127008023044231) (lf 7084360459103108497438) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 9372026958916594040896) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 3473789) (lf 96768163708966) (lf 95118293049483)) (node (lf 131403384938639) (lf 7822122132363240767512) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 7084360466799689891884) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 7231763262812585050120) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 774708756708950046) (lf 9002758795676143108132) (lf 117110136316053)) (node (lf 134702591025301) (lf 10201169944) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 7379562416274619760686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896681) (lf 7969822176946659196936) (lf 16577896681) (lf 16577896681))) (node (node (lf 972878684850651272) (lf 1008901980485435427) (lf 7674737344151785357360) (lf 972878684850651272)) (node (lf 12685058205) (lf 954848888547098652) (lf 12685058205) (lf 12685058205)) (node (lf 123710025179345) (lf 7896161325630509187124) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359007) (lf 7305793435686459179020) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 7674674278363839266836) (lf 13221666949)) (node (lf 7181033515) (lf 139646433067043) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 1080950779504148510) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 8855446071655795523656) (lf 7315742763) (lf 7315742763))) (node (node (lf 95667109314694) (lf 89620398653464) (lf 134152230699056) (lf 95667109314694)) (node (lf 7583703087) (lf 8855148807692109463576) (lf 7583703087) (lf 7583703087)) (node (lf 14430150867) (lf 1080958476085542956) (lf 14430150867) (lf 14430150867)) (node (lf 132507057660081) (lf 7305586267904576503816) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 47832447000599) (lf 10603749406) (lf 9076689887159191650340) (lf 47832447000599)) (node (lf 65424633159703) (lf 8855446045267516456984) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691760790363645214744) (lf 963865983540887598) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 25502318700) (lf 108860778528776) (lf 25502318700) (lf 25502318700))) (node (node (lf 1288063580368977934) (lf 963869282075697204) (lf 8560172056890246201400) (lf 1288063580368977934)) (node (lf 17114341567) (lf 8265042150715703230492) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 13422362678) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 82472901722126) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 135249997512726) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 17046683715) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035271) (lf 9371846796239801221150) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693613) (lf 1144037459110920268) (lf 7315693613) (lf 7315693613))) (node (node (lf 1225023082331226124) (lf 1008913529116033048) (lf 129755526299716) (lf 1225023082331226124)) (node (lf 1080969475564880044) (lf 95667712540696) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 119311307530389) (lf 963864884029259820) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880243) (lf 134149546344456) (lf 16577880243) (lf 16577880243))) (node (node (lf 963853893275631750) (lf 864785697394393132) (lf 96768163708966) (lf 963853893275631750)) (node (lf 106115288703129) (lf 6641602571436743295004) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368585) (lf 9371954891426951331886) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 78074720927756) (lf 3162371) (lf 3162371))) (node (node (lf 3557072901) (lf 117653516083254) (lf 129754720993336) (lf 3557072901)) (node (lf 106115624304824) (lf 8855392004271011168284) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258149) (lf 1008922871206674486) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 7674593210272011567118) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 7969930266636251168782) (lf 1106053)) (node (lf 1035923583015338118) (lf 1144021520621748288) (lf 118760544075846) (lf 1035923583015338118)) (node (lf 125907571875973) (lf 6641611579735509680158) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 117660629778496) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3228023) (lf 8560226081394077073430) (lf 9597722763)) (node (lf 61026049810447) (lf 1144046257687216240) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551710789) (lf 9371954882630858309662) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192090799) (lf 5239505895649074839560) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801187861) (lf 10469531676) (lf 135255768875116) (lf 46732801187861)) (node (lf 64324987297813) (lf 1080947480969265176) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713788998) (lf 7822230230848925761582) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 69826975162423) (lf 9002758780282980319240) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 101715094462601) (lf 1144008871808360492) (lf 134151559610406) (lf 101715094462601)) (node (lf 4362575901) (lf 810733698457960476) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 9371846808334429126708) (lf 15101321431) (lf 15101321431)) (node (lf 3211543) (lf 8707601870102859120652) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 127553281785876) (lf 4630618117)) (node (lf 7046733833) (lf 1597516) (lf 7046733833) (lf 7046733833)) (node (lf 8486466154191170060422) (lf 7822230222052832739358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 1008916274136842312) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 94567463469188) (lf 3383707) (lf 118758396592166) (lf 94567463469188)) (node (lf 8781505959783715651726) (lf 9371648634557661675544) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223433) (lf 7822230229749414133804) (lf 6510223433) (lf 6510223433)) (node (lf 62129856716849) (lf 8559928836122088685576) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283269) (lf 878300893987373086) (lf 96768029491236) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 1080947480969445400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 7896071250339426730030) (lf 1777753) (lf 1777753)) (node (lf 16577798329) (lf 101164197019656) (lf 16577798329) (lf 16577798329))) (node (node (lf 156134677913612) (lf 1080959579020197934) (lf 108863462883376) (lf 156134677913612)) (node (lf 4362592311) (lf 7379562406379015110684) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095064) (lf 8855401024664405458996) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490079) (lf 8707754992490189996044) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543626759) (lf 3490145) (lf 8560181044298291658772) (lf 1543626759)) (node (lf 15772000427) (lf 14228414548) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 105563719991326) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943819) (lf 14362001484) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739465) (lf 900809545872900120) (lf 108863999754296) (lf 1006739465)) (node (lf 62126769446957) (lf 774702702415675416) (lf 62126769446957) (lf 62126769446957)) (node (lf 8929188018558074372242) (lf 7822284272944942678060) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8892402629997261095088) (lf 9002686722688942260232) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 47832447049751) (lf 963857187447791646) (lf 118758262374436) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 6641539521041959993372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441764553) (lf 116559910174766) (lf 119311441764553) (lf 119311441764553)) (node (lf 208914994790460) (lf 9076734907762302648328) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 122058542669966) (lf 1144013269854871604) (lf 8560181064089500958776) (lf 122058542669966)) (node (lf 1144019871287591070) (lf 954848888547278876) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892547) (lf 1144024264971190326) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 101164599672846) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3342701) (lf 9076536757075279380502) (lf 1122313)) (node (lf 97318390292621) (lf 1008922877850550356) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035269) (lf 1008893184392658974) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057823917) (lf 131955623329876) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3422724115) (lf 1080971123154092056) (lf 118760544075846) (lf 3422724115)) (node (lf 3691421747) (lf 8855220865286147522584) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206597) (lf 117659287601196) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679253) (lf 6789140484234552836104) (lf 7852679253) (lf 7852679253))) (node (node (lf 13745439023113) (lf 94563100622883) (lf 8560118003799113007142) (lf 13745439023113)) (node (lf 105565532881048) (lf 774704902915325980) (lf 105565532881048) (lf 105565532881048)) (node (lf 123709622395033) (lf 98961147215924) (lf 123709622395033) (lf 123709622395033)) (node (lf 3227907) (lf 7674485122781442850828) (lf 3227907) (lf 3227907))) (node (node (lf 125906229436549) (lf 131954482479158) (lf 7969885260326791331908) (lf 125906229436549)) (node (lf 565315) (lf 9371909845535072895004) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1144031961552699446) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 6789194530728616263694) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 127552879132686) (lf 1597573)) (node (lf 7046750245) (lf 13423370312) (lf 118761215164496) (lf 7046750245)) (node (lf 8412670170696942895236) (lf 783713201681711134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 7896161332227578953792) (lf 7986798663) (lf 7986798663))) (node (node (lf 909820592747806859) (lf 3342711) (lf 96768029491236) (lf 909820592747806859)) (node (lf 91277957880799342247591950) (lf 6346382606463792283672) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928551661581) (lf 783720898263105580) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485231) (lf 7231754255613330292744) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235091) (lf 963856087936163868) (lf 2015350) (lf 117108257235091)) (node (lf 101716973740197) (lf 7896071238244798824472) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419007622332438) (lf 900815587817996334) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783987) (lf 7305703361494888349704) (lf 17114783987) (lf 17114783987))) (node (node (lf 119307280490633) (lf 107214061092910) (lf 7969822198936891752496) (lf 119307280490633)) (node (lf 499765) (lf 98966515908636) (lf 499765) (lf 499765)) (node (lf 14967038111) (lf 1008905279020564532) (lf 14967038111) (lf 14967038111)) (node (lf 3473689) (lf 91268860657676) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9463472261) (lf 3277145) (lf 7305649324896429572116) (lf 9463472261)) (node (lf 7046897673) (lf 116561319460940) (lf 7046897673) (lf 7046897673)) (node (lf 48933166964805) (lf 9371756724247253647390) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175145191) (lf 117661166649416) (lf 16175145191) (lf 16175145191))) (node (node (lf 2080497675) (lf 3539327) (lf 1359910) (lf 2080497675)) (node (lf 3288719405) (lf 711652307632373784) (lf 3288719405) (lf 3288719405)) (node (lf 15034097864) (lf 9371756731943835041836) (lf 15034097864) (lf 15034097864)) (node (lf 13577312605488510795824) (lf 6493920521460625080328) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7822230218758660702340) (lf 107212987351070) (lf 8707691955289546227748) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 123155503644696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 900815588086579246) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443449529) (lf 8560172030501967134728) (lf 16443449529) (lf 16443449529))) (node (node (lf 120956816359564) (lf 900818892459933748) (lf 8560262124484747264048) (lf 120956816359564)) (node (lf 4228309039) (lf 7896071240443822080028) (lf 4228309039) (lf 4228309039)) (node (lf 827459) (lf 9372026952319524274228) (lf 827459) (lf 827459)) (node (lf 3326245) (lf 127552744914956) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79187223900077411688054791) (lf 3195235) (lf 8560226080294565445652) (lf 79187223900077411688054791)) (node (lf 1417261) (lf 14362894422) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 8855301933377975222302) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584194667) (lf 963886874261880908) (lf 7584194667) (lf 7584194667))) (node (node (lf 5435940873) (lf 107212584878104) (lf 129754720993336) (lf 5435940873)) (node (lf 925745) (lf 7822194189957278826520) (lf 925745) (lf 925745)) (node (lf 64327403610181) (lf 9371810775139363586092) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 96766150443016) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301511) (lf 1008913529518686238) (lf 129753378816036) (lf 87421443301511)) (node (lf 31339772813337) (lf 711654508132024348) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272279) (lf 139649654702126) (lf 15101272279) (lf 15101272279)) (node (lf 210015244697662) (lf 9076770936559321677832) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 352291) (lf 109964249595958) (lf 8560226100085774745656) (lf 352291)) (node (lf 1441187619047702584) (lf 1144000075715411996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 123151745384502) (lf 1925283) (lf 1925283)) (node (lf 3375413) (lf 118756785979406) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4899151881) (lf 3260783) (lf 7969786155846221561878) (lf 4899151881)) (node (lf 130304007577741) (lf 1144030862041055299) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668971721) (lf 117658348077086) (lf 128107668971721) (lf 128107668971721)) (node (lf 131957302050988) (lf 139652339056726) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 14161191059) (lf 711654507528044572) (lf 118761215164496) (lf 14161191059)) (node (lf 16308936883) (lf 7379508360984463310872) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 8265096202707324796972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852433461) (lf 8560027915313891016712) (lf 7852433461) (lf 7852433461))) (node (node (lf 48929945346057) (lf 11543273516) (lf 107763280150566) (lf 48929945346057)) (node (lf 417835) (lf 8264916049926136627228) (lf 417835) (lf 417835)) (node (lf 23220338762) (lf 1080962874132054068) (lf 23220338762) (lf 23220338762)) (node (lf 3350935) (lf 8707538819708075819020) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682161262724) (lf 900825483422752832) (lf 8560226106682844512324) (lf 1026919682161262724)) (node (lf 1614019) (lf 6420241643651337650206) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 109964048269376) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 7969786151448175050766) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 82473304375316) (lf 1597575)) (node (lf 3825524745) (lf 963880277192015939) (lf 134154378182736) (lf 3825524745)) (node (lf 12027736542807803314182) (lf 8264925058224903012382) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 8265105220901695832128) (lf 15638257863) (lf 15638257863))) (node (node (lf 3020136461) (lf 3375485) (lf 118758262374436) (lf 3020136461)) (node (lf 131403519221927) (lf 7084252369413516525592) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124497688531337228) (lf 8264925065921484406828) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1080995317913796782) (lf 78074452492296) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339658901) (lf 1080949679992365084) (lf 7305658340891777351716) (lf 99516339658901)) (node (lf 103916265447573) (lf 900803493458673688) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 963865983540707374) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 96766150443016) (lf 16577781975) (lf 16577781975))) (node (node (lf 972861642219094152) (lf 11678277678) (lf 7674728336952530599984) (lf 972861642219094152)) (node (lf 12953559221) (lf 864776894657511452) (lf 12953559221) (lf 12953559221)) (node (lf 193520556769360) (lf 117659824472116) (lf 193520556769360) (lf 193520556769360)) (node (lf 3440925) (lf 8707655913298387664908) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3473755) (lf 7674638249566820237332) (lf 10000375941)) (node (lf 10920940896786848186376) (lf 123158389325900) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57729796874311) (lf 10603642910) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145161) (lf 8855392028460266979400) (lf 16175145161) (lf 16175145161))) (node (node (lf 96217938911371) (lf 774708756306296856) (lf 118759067680816) (lf 96217938911371)) (node (lf 4362477615) (lf 86871619387416) (lf 4362477615) (lf 4362477615)) (node (lf 131956429430984) (lf 11543167020) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192074449) (lf 81372987424776) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 30238247673875) (lf 900827138461597726) (lf 107763145932836) (lf 30238247673875)) (node (lf 31339772698647) (lf 9371900836136794882072) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332377) (lf 8265042160611307880494) (lf 53332287332377) (lf 53332287332377)) (node (lf 135256306548920) (lf 7969885227341442498568) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1302559) (lf 12080144436) (lf 130853695766576) (lf 1302559)) (node (lf 8523341871) (lf 900805692481929244) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 963875879145439286) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244331) (lf 81373390077966) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 108861718052886) (lf 13355786375)) (node (lf 59926403915789) (lf 16107462768) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 7822320294045380313118) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584194637) (lf 1008923970718318668) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219405) (lf 13087473688) (lf 108864805060676) (lf 5436219405)) (node (lf 132504104607919) (lf 6641611576436974796824) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308436063486623812) (lf 8265042159511796252716) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577896691) (lf 114358336749576) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532423) (lf 1144021518340046878) (lf 7674638259462424887334) (lf 118208171532423)) (node (lf 4362543157) (lf 8264852999531353325596) (lf 4362543157) (lf 4362543157)) (node (lf 14564384921) (lf 8265105211006091182126) (lf 14564384921) (lf 14564384921)) (node (lf 140204243271870) (lf 127552476479496) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1400995) (lf 548918) (lf 9002983986652628320312) (lf 1400995)) (node (lf 106115691389105) (lf 131951865233436) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 14362001462) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 6125057700878335901710) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900803497552822404) (lf 3408241) (lf 7674674279463350894614) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 1080981569252753494) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7969930299079227113608) (lf 7896161313535881281566) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826572574827) (lf 8265105231896812109908) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 945853788350218387) (lf 878300893853155356) (lf 1704016) (lf 945853788350218387)) (node (lf 31339638579221) (lf 9371756720948718764056) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 8855401020266358947884) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 6494001586253917896712) (lf 16443547861) (lf 16443547861))) (node (node (lf 48932092846101) (lf 963864889196724268) (lf 7969930279830390702118) (lf 48932092846101)) (node (lf 1548459) (lf 7084333436405832597532) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 7896071253637961613364) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 101164465455116) (lf 3514795) (lf 3514795))) (node (node (lf 3691307015) (lf 13087801408) (lf 118760409858116) (lf 3691307015)) (node (lf 46734412161093) (lf 7379472335485979164702) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 9371846814931498893376) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 101164599672846) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286739) (lf 3293509) (lf 7674737325460087685134) (lf 286739)) (node (lf 126455515504802) (lf 1080969474624847936) (lf 9076734941847163109446) (lf 126455515504802)) (node (lf 97926681115943859833552900) (lf 8264916051025648255006) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1080969471202000960) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3277173) (lf 7674737329858134196246) (lf 1006739467)) (node (lf 61026184060967) (lf 1144031961552699459) (lf 61026184060967) (lf 61026184060967)) (node (lf 12175328511995280900106) (lf 8855401012569777553438) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13503584177088541573222) (lf 9371954913417183887446) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46731190542357) (lf 107212853313564) (lf 135254426697816) (lf 46731190542357)) (node (lf 31339638464533) (lf 954846689523843096) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 810743594062610478) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975260759) (lf 7969741112153366380552) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10330573028832560971784) (lf 1080958476085649452) (lf 9003056034351061729318) (lf 10330573028832560971784)) (node (lf 1548349) (lf 8264925057125391384604) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 7822320306140008218676) (lf 15101304989) (lf 15101304989)) (node (lf 3457297) (lf 127552744914956) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3539285) (lf 108861583835156) (lf 1597587)) (node (lf 7046832165) (lf 1144024264971190339) (lf 7046832165) (lf 7046832165)) (node (lf 1035945575462789314) (lf 7379508364282998194206) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 13422395464) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 3506557) (lf 101166210285606) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 7895909108658213191704) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223437) (lf 7379508371979579588652) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946281) (lf 7305550239107557474312) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339626117) (lf 774706001822973982) (lf 91270471270436) (lf 99516339626117)) (node (lf 134702859460757) (lf 954846689524023320) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076770979996205891734) (lf 864786791067549742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896665) (lf 8560117987306438590472) (lf 16577896665) (lf 16577896665))) (node (node (lf 1286173) (lf 1008901984982138926) (lf 7969885249331675054128) (lf 1286173)) (node (lf 12684992669) (lf 963856087936057372) (lf 12684992669) (lf 12684992669)) (node (lf 123709890961617) (lf 8855392017465150701620) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408159) (lf 7969876222341210996748) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 7969822183543728963604) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 139648916504652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 1144001175226859550) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960523) (lf 9371954905720602493000) (lf 7449960523) (lf 7449960523))) (node (node (lf 95668115988618) (lf 83567380447256) (lf 135251742343216) (lf 95668115988618)) (node (lf 4362477613) (lf 9371657641756916432920) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 1144008871808253996) (lf 14295916691) (lf 14295916691)) (node (lf 132506789224625) (lf 7674521149379438624776) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 30238650327059) (lf 13087522846) (lf 108862657576996) (lf 30238650327059)) (node (lf 93694038668630720082395158) (lf 9371954879332323426328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691792317210438467608) (lf 1008901980485681198) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 208914994790460) (lf 7969930263337716285448) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 104464276177038) (lf 1008913530995081268) (lf 9002893914660080746552) (lf 104464276177038)) (node (lf 12819226783) (lf 8855337961075482624028) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 963880277192015926) (lf 1876131) (lf 1876131)) (node (lf 3440941) (lf 90169483231246) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 1228822) (lf 13355901063)) (node (lf 90673421238057828838834188) (lf 17047249022) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455614601) (lf 10603823134) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315497005) (lf 1144046255204073548) (lf 7315497005) (lf 7315497005))) (node (node (lf 1225023082331226120) (lf 1080947480969109528) (lf 134153572876356) (lf 1225023082331226120)) (node (lf 131954281685166) (lf 7822203197156533583896) (lf 131954281685166) (lf 131954281685166)) (node (lf 134704470319301) (lf 1008900880974053420) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 1114120) (lf 16309182643) (lf 16309182643))) (node (node (lf 963857191877664902) (lf 864785690951942188) (lf 7231952430489609371686) (lf 963857191877664902)) (node (lf 12953526453) (lf 774704901438930972) (lf 12953526453) (lf 12953526453)) (node (lf 119311307448473) (lf 9372026949020989390894) (lf 119311307448473) (lf 119311307448473)) (node (lf 3187075) (lf 6493893502061884063756) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044026257412) (lf 117660831105078) (lf 130854232637496) (lf 88255274414894044026257412)) (node (lf 106115624304816) (lf 9371900838335818137628) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852630117) (lf 1080980466318344246) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 8560036925811680657422) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 8560226076996030562318) (lf 1138821)) (node (lf 3288653861) (lf 109964249628744) (lf 9076843028238220197958) (lf 3288653861)) (node (lf 1026937276696404162) (lf 783713200205316126) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986864231) (lf 123158187999296) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624254603) (lf 3252619) (lf 118757322850326) (lf 13624254603)) (node (lf 61026049777679) (lf 1144046255204073539) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 9372026940224896368670) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735783) (lf 76974940848136) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980840614172431630340) (lf 13087506460) (lf 1933420) (lf 83418980840614172431630340)) (node (lf 93089501971846011145191444) (lf 1143997876691976216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12617969311018801217558) (lf 7896017207143898185774) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 69826975031351) (lf 91268592222216) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119307280507017) (lf 1144021519279570988) (lf 7231952435987167510576) (lf 119307280507017)) (node (lf 532541) (lf 7084360458003596869660) (lf 532541) (lf 532541)) (node (lf 17114603743) (lf 12080218164) (lf 17114603743) (lf 17114603743)) (node (lf 3326231) (lf 90169349013516) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 129752305074196) (lf 2483200005)) (node (lf 3825606665) (lf 116553870311459) (lf 3825606665) (lf 3825606665)) (node (lf 1035945575395639430) (lf 7896017198347805163550) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 1080973869248512072) (lf 1908841) (lf 1908841))) (node (node (lf 94568470126730) (lf 3408255) (lf 127554489745446) (lf 94568470126730)) (node (lf 8781505959783715618958) (lf 6346391613663047041048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965257) (lf 7896017206044386557996) (lf 7583965257) (lf 7583965257)) (node (lf 62129722695729) (lf 8781289765007005958152) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6641530511650192507012) (lf 86865042759710) (lf 7231952429390097743908) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 1143997876692156440) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 8265006131814288850990) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577667257) (lf 7305793433487435923464) (lf 16577667257) (lf 16577667257))) (node (node (lf 1279055281468375052) (lf 1144021519413788718) (lf 7969930285327948841008) (lf 1279055281468375052)) (node (lf 4362592303) (lf 864776895462899740) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 9371909858729212428340) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522847) (lf 8707800028486463782924) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 8707754996888236507156) (lf 4764852231)) (node (lf 11745452171) (lf 14227767363) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 7822284265248361283614) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943787) (lf 15033172044) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288457229) (lf 900803493190197272) (lf 114361557975096) (lf 3288457229)) (node (lf 7583703085) (lf 7084324427007554584600) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 7896071249239915102252) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 82472499068936) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 84023517546404981246148614) (lf 963877533244899358) (lf 8707908128071660404772) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 711654506655629340) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 117659421818926) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 114358336749576) (lf 2089087) (lf 2089087))) (node (node (lf 999903581552427150) (lf 1144021519816441908) (lf 9002902921859335503928) (lf 999903581552427150)) (node (lf 1581121) (lf 963856087936237596) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 622646) (lf 1892515) (lf 1892515)) (node (lf 3457327) (lf 107761669537806) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204809) (lf 3162479) (lf 90170020102166) (lf 204809)) (node (lf 97318390243469) (lf 1080980469741125716) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 1080950779504328734) (lf 114912455598217) (lf 114912455598217)) (node (lf 131957302051044) (lf 139652204838996) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3422740499) (lf 1144003925751349272) (lf 127556637229126) (lf 3422740499)) (node (lf 7717969971) (lf 9371729699350954491928) (lf 7717969971) (lf 7717969971)) (node (lf 134704470204565) (lf 123156845821996) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679221) (lf 7231862342004387381256) (lf 7852679221) (lf 7852679221))) (node (node (lf 31337759301653) (lf 94568939356204) (lf 8707691956389057855526) (lf 31337759301653)) (node (lf 516157) (lf 94568469331996) (lf 516157) (lf 516157)) (node (lf 15101272217) (lf 12080037940) (lf 15101272217) (lf 15101272217)) (node (lf 3260675) (lf 7969633027961332547596) (lf 3260675) (lf 3260675))) (node (node (lf 810742502000967812) (lf 139648916504630) (lf 8560181070686570725444) (lf 810742502000967812)) (node (lf 581699) (lf 8855446047466539712540) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1080987063388209206) (lf 15906709733) (lf 15906709733)) (node (lf 3522875) (lf 7231916388498450808846) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 130851414065166) (lf 1138823)) (node (lf 3825606695) (lf 954873083104755784) (lf 9076843033735778336848) (lf 3825606695)) (node (lf 1026937276495052932) (lf 95668115193886) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 8265096213702441074752) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3449251) (lf 101166076067876) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 6420169582758764707864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124497688531386436) (lf 95669054717996) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140203773452463) (lf 7305541231908302716936) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 963877533110681628) (lf 6494001601647080685604) (lf 99516339626131)) (node (lf 101716973740181) (lf 8265006119719660945432) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415315) (lf 95662612332590) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 7674638242969750470664) (lf 16577880279) (lf 16577880279))) (node (node (lf 119309428007061) (lf 864786796906020910) (lf 8560118009296671146032) (lf 119309428007061)) (node (lf 4094009373) (lf 8264952078723155656732) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 1080962874132234292) (lf 17114587295) (lf 17114587295)) (node (lf 3490073) (lf 6789194529629104635916) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3293529) (lf 7305658332095684329492) (lf 10000343173)) (node (lf 10920724719606016802824) (lf 117653516156963) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729259987013) (lf 864777994169139230) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 123158724870216) (lf 15638257865) (lf 15638257865))) (node (node (lf 2080497671) (lf 702645109250031640) (lf 101166881374256) (lf 2080497671)) (node (lf 35737416622125) (lf 7084261376612771282968) (lf 35737416622125) (lf 35737416622125)) (node (lf 16107839688) (lf 864785690750533676) (lf 16107839688) (lf 16107839688)) (node (lf 132507192107241) (lf 7305577260705321746440) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822230220957683957892) (lf 864777994370547742) (lf 9002839860469435924516) (lf 7822230220957683957892)) (node (lf 31339772796967) (lf 131951596797976) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 109962840309806) (lf 53332287348761) (lf 53332287348761)) (node (lf 15638143161) (lf 9076680864566774104072) (lf 15638143161) (lf 15638143161))) (node (node (lf 120958896808084) (lf 900818886352986164) (lf 9076770958549554233392) (lf 120958896808084)) (node (lf 4228309023) (lf 8265006121918684200988) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 105558217064502) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 129751768203276) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 90170020102166) (lf 9597689991)) (node (lf 24741897609229) (lf 15033172035) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 9371810767442782191646) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742797) (lf 1008922871206674508) (lf 7315742797) (lf 7315742797))) (node (node (lf 5436219407) (lf 10200834072) (lf 134152767569976) (lf 5436219407)) (node (lf 7583834161) (lf 7895981166252251250712) (lf 7583834161) (lf 7583834161)) (node (lf 48933972254741) (lf 900814488574951468) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679219) (lf 101164197019656) (lf 7852679219) (lf 7852679219))) (node (node (lf 118208171548823) (lf 1080953531370700830) (lf 130852890460196) (lf 118208171548823)) (node (lf 4362543159) (lf 86871887822876) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509721) (lf 8265096203806836424750) (lf 123709622509721) (lf 123709622509721)) (node (lf 210015244632126) (lf 118756383326216) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 417827) (lf 5100822582) (lf 9002947957855609290808) (lf 417827)) (node (lf 1441187619047702576) (lf 116558702215196) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 131948912148534) (lf 1990851) (lf 1990851)) (node (lf 3391797) (lf 127552879132686) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110511187370119) (lf 3285391) (lf 9076590800270807924758) (lf 110511187370119)) (node (lf 6936768500368374268044) (lf 1144030866671910996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311039013001) (lf 123155906297886) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307833233580) (lf 131956428636256) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12013723795) (lf 878288799225069596) (lf 127557308317776) (lf 12013723795)) (node (lf 1089970077883973778) (lf 810731500911099928) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9002984002601856041108) (lf 8855392013067104190508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724904574675183108148) (lf 8707601867903835865096) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48932092846103) (lf 13087637548) (lf 8560181054193896308774) (lf 48932092846103)) (node (lf 1414164371881738282) (lf 9371720694350722990108) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827037) (lf 1144013269854765108) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 90169349013516) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113556504708) (lf 105558217089088) (lf 8707800059272789360708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 6641602572536254922782) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 7822320312737077985344) (lf 16443613413) (lf 16443613413)) (node (lf 3440961) (lf 8560081961807954444302) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3539277) (lf 90169885884436) (lf 1204363)) (node (lf 7046897703) (lf 963880284506996808) (lf 127557845188696) (lf 7046897703)) (node (lf 98531217821732469624815622) (lf 8855220868584682405918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 8855401031261475225664) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167620109) (lf 3391869) (lf 127554355527716) (lf 5167620109)) (node (lf 131404458762415) (lf 7379400274593406222360) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712209) (lf 8855220876281263800364) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374702) (lf 6051171642093026263048) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117108525703317) (lf 1080971123422527516) (lf 7969741127546529169444) (lf 117108525703317)) (node (lf 134702859493557) (lf 109961363914776) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116066455) (lf 1008901980485500974) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 7231952413996934955016) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 972878684850667668) (lf 13087653934) (lf 7969876242132420296752) (lf 972878684850667668)) (node (lf 12953559213) (lf 900805692213346332) (lf 12953559213) (lf 12953559213)) (node (lf 23623114840) (lf 123157382692916) (lf 23623114840) (lf 23623114840)) (node (lf 3473693) (lf 7674674273965792755724) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 96766955749396) (lf 11074117765)) (node (lf 1400875) (lf 131948912148515) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 954849988058726430) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080992019110461640) (lf 9371900862525073948744) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96217938911367) (lf 774702703288090648) (lf 127555160834096) (lf 96217938911367)) (node (lf 401455) (lf 7822131139562495524888) (lf 401455) (lf 401455)) (node (lf 1728595) (lf 954857684640120876) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 82472499068936) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 30238650343447) (lf 86866519416862) (lf 7969885242734605287460) (lf 30238650343447)) (node (lf 65424767508519) (lf 8265105198911463276568) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972287513) (lf 8855337970971087274030) (lf 48933972287513) (lf 48933972287513)) (node (lf 1108019664322756792) (lf 8560181037701221892104) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1288063580368977934) (lf 13087703092) (lf 135251742343216) (lf 1288063580368977934)) (node (lf 8523341855) (lf 109961632350236) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 1008911876090232886) (lf 1892581) (lf 1892581)) (node (lf 3309867) (lf 82472901722126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134610055) (lf 3178857) (lf 114359276273686) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 16107044931) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147973) (lf 7896107270340352737310) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194605) (lf 1080981565829988428) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436219401) (lf 954846689523949592) (lf 114362363281476) (lf 5436219401)) (node (lf 132504104607917) (lf 783709901670432792) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544182333624451366932) (lf 9371846803936382615596) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443662547) (lf 118756383326216) (lf 16443662547) (lf 16443662547))) (node (node (lf 711652314142883974) (lf 783720904101576748) (lf 7969786164642314584102) (lf 711652314142883974)) (node (lf 35737953542169) (lf 8855148809891132719132) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622493385) (lf 8855401021365870575662) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204243140798) (lf 129751499767816) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1466531) (lf 1597494) (lf 118759604551736) (lf 1466531)) (node (lf 106115557171377) (lf 139648446742556) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315726437) (lf 15033172022) (lf 7315726437) (lf 7315726437)) (node (lf 3473719) (lf 90169483231246) (lf 3473719) (lf 3473719)))) (node (node (node (lf 109960357789828) (lf 3457393) (lf 8781478923887937257494) (lf 109960357789828)) (node (lf 8707709974640019669132) (lf 1080981565829988419) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 8265096195010743402526) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574823) (lf 8855401042256591503444) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 89620667088924) (lf 127557845188696) (lf 1220629)) (node (lf 64325255864371) (lf 864774695634255896) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254355) (lf 9371909854331165917228) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443547829) (lf 6789149491433807593480) (lf 16443547829) (lf 16443547829))) (node (node (lf 48932092846089) (lf 963864884029186092) (lf 114360350015526) (lf 48932092846089)) (node (lf 1564851) (lf 783712102170083356) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 8265006135112823734324) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 107761535320076) (lf 3547567) (lf 3547567))) (node (node (lf 6912663591) (lf 954868679756480547) (lf 127556503011396) (lf 6912663591)) (node (lf 55531042086981) (lf 774706002426953758) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 12885524544) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 7305793436785970806798) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548883) (lf 3162439) (lf 7969885230639977381902) (lf 548883)) (node (lf 1035923583015338118) (lf 1080969471201927232) (lf 114362497499206) (lf 1035923583015338118)) (node (lf 125908377215173) (lf 8855211861385427648542) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 1144019866924712000) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885787659) (lf 3162487) (lf 8560181045397803286550) (lf 2885787659)) (node (lf 61026184060943) (lf 1080987063388209219) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772246155) (lf 9371909846634584522782) (lf 15772246155) (lf 15772246155)) (node (lf 13503521126143666995246) (lf 9372026971011221946454) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46732801155093) (lf 10469269532) (lf 1769560) (lf 46732801155093)) (node (lf 64325255864357) (lf 963853888912801816) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 810743595539005486) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975260727) (lf 8560036922513145774088) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 84122774184073) (lf 1080971124496269356) (lf 127554489745446) (lf 84122774184073)) (node (lf 4362575925) (lf 8855220867485170778140) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 8265042163909842763828) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 129751768203276) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 114359142055956) (lf 7158066364012550996100)) (node (lf 3825508361) (lf 1144024269602144328) (lf 3825508361) (lf 3825508361)) (node (lf 963880284776317062) (lf 810734799445983262) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 954873077803089992) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907278172292) (lf 3539325) (lf 108862791794726) (lf 774704907278172292)) (node (lf 8781505959783715651750) (lf 8264843990133075312664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965261) (lf 810742496027377708) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946257) (lf 7674485120582419595272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108525670533) (lf 878296495940796446) (lf 6789194542823244169252) (lf 117108525670533)) (node (lf 134702322458773) (lf 963853888912982040) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 105564793733166) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896633) (lf 8707691939896383438856) (lf 16577896633) (lf 16577896633))) (node (node (lf 156132597465100) (lf 1008901980485607470) (lf 8560181059691454447664) (lf 156132597465100)) (node (lf 864795044384964764) (lf 1008892084880850972) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1013431976714764496) (lf 9371900851529957670964) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440927) (lf 8560172032700990390284) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3440993) (lf 8560117993903508357140) (lf 1105927)) (node (lf 11745468587) (lf 139646433067075) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 7379562407478526738462) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 9372026963314640552008) (lf 16040960235) (lf 16040960235))) (node (node (lf 95668115988614) (lf 107212584697880) (lf 1441840) (lf 95668115988614)) (node (lf 401453) (lf 6420241640352802766872) (lf 401453) (lf 401453)) (node (lf 16309215443) (lf 864785691555921964) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367919587536) (lf 7969669054559328321544) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 47830836371475) (lf 954849988058832926) (lf 8560262117887677497380) (lf 47830836371475)) (node (lf 93696104730989123407855654) (lf 6346391615862070296604) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210304249880) (lf 1080959575597350958) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 25502318652) (lf 8560226073697495678984) (lf 25502318652) (lf 25502318652))) (node (node (lf 122056462221454) (lf 1080962874132160564) (lf 107764488110136) (lf 122056462221454)) (node (lf 17114325167) (lf 9371846795140289593372) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 1008916274136809526) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 91268994875406) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 7305649325995941199894) (lf 13356032135)) (node (lf 90673421238059478307602444) (lf 963886874261880899) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119310502125705) (lf 954849988058906654) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016382146554406048989228) (lf 117661971955796) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1225023082331209736) (lf 1080953530968047640) (lf 1605700) (lf 1225023082331209736)) (node (lf 131954281685164) (lf 7895990173451506008088) (lf 131954281685164) (lf 131954281685164)) (node (lf 121510599237781) (lf 1144008871808434220) (lf 121510599237781) (lf 121510599237781)) (node (lf 1108019665060905138) (lf 6125057697579801018376) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 963857191810515078) (lf 900814488306475052) (lf 7674674288259443916838) (lf 963857191810515078)) (node (lf 12416622745) (lf 7084324429206577840156) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 864790088797044788) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 7231763265011608305676) (lf 3195139) (lf 3195139))) (node (node (lf 99517413499013) (lf 123156241842230) (lf 134152767569976) (lf 99517413499013)) (node (lf 106115624272048) (lf 8265105201110486532124) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852564549) (lf 1144030862041055286) (lf 7852564549) (lf 7852564549)) (node (lf 3440955) (lf 9002758783581515202574) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 8560262105793049591822) (lf 1204357)) (node (lf 3825524773) (lf 13423108168) (lf 127556637229126) (lf 3825524773)) (node (lf 954873085387358340) (lf 7084333437505344225310) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927751) (lf 131954281152576) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 3277175) (lf 9076843001849941131286) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 1144046259834699888) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388872717) (lf 783720896786710572) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058031) (lf 6493884492663606050824) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321931657363) (lf 954848888547205148) (lf 1949806) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 864774696439644184) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788950) (lf 8264952088618760306734) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13798732086116386390102) (lf 6789194527430081380360) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 119309428007063) (lf 878300895061114926) (lf 7305739412282139934768) (lf 119309428007063)) (node (lf 4094074925) (lf 7379508363183486566428) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 954862082686812212) (lf 15101321375) (lf 15101321375)) (node (lf 3408153) (lf 6789149493632830849036) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 134150351650836) (lf 4630683653)) (node (lf 7046897713) (lf 116559171977292) (lf 7046897713) (lf 7046897713)) (node (lf 1646665) (lf 8264952079822667284510) (lf 1646665) (lf 1646665)) (node (lf 7584161865) (lf 1144024264971223112) (lf 7584161865) (lf 7584161865))) (node (node (lf 94568470126724) (lf 3441023) (lf 129753513033766) (lf 94568470126724)) (node (lf 8781505959233624260750) (lf 6420178589958019465240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096337) (lf 8264952087519248678956) (lf 7584096337) (lf 7584096337)) (node (lf 62129722499121) (lf 78074452492296) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822122132367603810436) (lf 89620801306654) (lf 7969822192339821985828) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 116558433779736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603593) (lf 8855301942174068244526) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443580633) (lf 7674728314962298044424) (lf 16443580633) (lf 16443580633))) (node (node (lf 103914386137229) (lf 107214463746100) (lf 8560226095687728234544) (lf 103914386137229)) (node (lf 4362592287) (lf 105563585773596) (lf 4362592287) (lf 4362592287)) (node (lf 123709958062288) (lf 8855446060660679245876) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195173) (lf 8560262104693537964044) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3539297) (lf 8781541973183208931348) (lf 2617434119)) (node (lf 15772016811) (lf 14228676692) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 7896071241543333707806) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071986469458493610) (lf 16107044940) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5435940877) (lf 900827138058944536) (lf 118759604551736) (lf 5435940877)) (node (lf 532529) (lf 774702703892070424) (lf 532529) (lf 532529)) (node (lf 64327403610195) (lf 8265006130714777223212) (lf 64327403610195) (lf 64327403610195)) (node (lf 1085498367650955440) (lf 90169080578056) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 87421443301523) (lf 1008893184392323102) (lf 9003056033251550101540) (lf 87421443301523)) (node (lf 35737953558581) (lf 7084261378811794538524) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764505) (lf 123156980039726) (lf 119311441764505) (lf 119311441764505)) (node (lf 210015244697710) (lf 8560262102494514708488) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 303139) (lf 105557411676195) (lf 108863999754296) (lf 303139)) (node (lf 11806208975238779568176) (lf 1008892084881031196) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 116553870311478) (lf 1990891) (lf 1990891)) (node (lf 3195187) (lf 108861181181966) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4899151881) (lf 3211631) (lf 6789149499130388987926) (lf 4899151881)) (node (lf 130304007577765) (lf 1080980471888609364) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906181) (lf 1144001175227039774) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080994218402152620) (lf 123159664394326) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10134659219) (lf 1143997876692082712) (lf 135253218738246) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 810731499434704920) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406084) (lf 131952938975276) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852564565) (lf 7305649318299359805448) (lf 7852564565) (lf 7852564565))) (node (node (lf 48929945346069) (lf 107213927055404) (lf 9002839861568947552294) (lf 48929945346069)) (node (lf 499755) (lf 7822194192156302082076) (lf 499755) (lf 499755)) (node (lf 14564270233) (lf 963869282075590708) (lf 14564270233) (lf 14564270233)) (node (lf 3293443) (lf 81373255860236) (lf 3293443) (lf 3293443))) (node (node (lf 1026919682631049378) (lf 139646432993334) (lf 108864805060676) (lf 1026919682631049378)) (node (lf 614467) (lf 9371954881531346681884) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1144037459110920246) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 7305703364793423233038) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 82473304375316) (lf 1204359)) (node (lf 3288653833) (lf 954873077803057219) (lf 127557308317776) (lf 3288653833)) (node (lf 1630279) (lf 7822203200455068467230) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 8855392024062220468288) (lf 16040927463) (lf 16040927463))) (node (node (lf 1946263563) (lf 3187075) (lf 108862657576996) (lf 1946263563)) (node (lf 91277957943850287122137102) (lf 6641530511643681980440) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12248998395249496195084) (lf 7822203208151649861676) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1144046262788374758) (lf 7674476113383164837896) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117108525670547) (lf 1008895937198424092) (lf 6789149506826970382372) (lf 117108525670547)) (node (lf 134702322573461) (lf 8855301930079440338968) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 11677384750) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 7969786148149640167432) (lf 17114783975) (lf 17114783975))) (node (node (lf 119309428007049) (lf 900815587817930787) (lf 101166881374256) (lf 119309428007049)) (node (lf 499757) (lf 8855247889082935050268) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 1144013269854945332) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 7674638245168773726220) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 6789194534027151147028) (lf 11074084997)) (node (lf 10920940896786848202788) (lf 117653516156995) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 40136939708425) (lf 900806791724974110) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145189) (lf 131954818023496) (lf 16175145189) (lf 16175145189))) (node (node (lf 3154370575) (lf 711652308504789016) (lf 107763951239216) (lf 3154370575)) (node (lf 3288719405) (lf 7379409281792660979736) (lf 3288719405) (lf 3288719405)) (node (lf 16107962577) (lf 900814488306368556) (lf 16107962577) (lf 16107962577)) (node (lf 132507192107217) (lf 7674512142180183867400) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7822230220957885309060) (lf 878307491057238046) (lf 101166076067876) (lf 7822230220957885309060)) (node (lf 31339772796951) (lf 139648178307096) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106505241) (lf 7822320302841473335342) (lf 48934106505241) (lf 48934106505241)) (node (lf 135256306680024) (lf 107761266884616) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 120958896808076) (lf 900827139937992756) (lf 118759067680816) (lf 120958896808076)) (node (lf 8523341879) (lf 8855301932278463594524) (lf 8523341879) (lf 8523341879)) (node (lf 876611) (lf 12885426230) (lf 876611) (lf 876611)) (node (lf 3457321) (lf 81373390077966) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 96767089967126) (lf 10134560903)) (node (lf 59926403964941) (lf 15033983072) (lf 59926403964941) (lf 59926403964941)) (node (lf 57730333745161) (lf 900806791993557022) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742765) (lf 1080980466318344268) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288440841) (lf 10939990040) (lf 135252279214136) (lf 3288440841)) (node (lf 106114751783085) (lf 8855211858086892765208) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327403610133) (lf 109962706092076) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896947) (lf 107761266884616) (lf 7986896947) (lf 7986896947))) (node (node (lf 118207768879239) (lf 1080971123556745246) (lf 134151425392676) (lf 118207768879239)) (node (lf 35737953558553) (lf 7822131141761518780444) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564384969) (lf 8855392014166615818286) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884563640382) (lf 9003056017858387312648) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1351843) (lf 13086851126) (lf 114361557975096) (lf 1351843)) (node (lf 1441187619047669808) (lf 117658213859356) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 139646433067062) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 135249460641806) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110511187370117) (lf 3342703) (lf 96767089967126) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 1008923977362178134) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035209) (lf 131951999451166) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957302001836) (lf 139653010145376) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 14161207443) (lf 878296495806578716) (lf 129756331606096) (lf 14161207443)) (node (lf 1482805) (lf 98966247473176) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 9371900847131911159852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 9002749773083725561864) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759285257) (lf 954857684640038947) (lf 9002902911963730853926) (lf 31337759285257)) (node (lf 1564861) (lf 6641611578635998052380) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 864790089602433076) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 91268860657676) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 12886237248) (lf 114362363281476) (lf 1368103)) (node (lf 1663171) (lf 774706000950558750) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 8265042170506912530496) (lf 15906676933) (lf 15906676933)) (node (lf 3473729) (lf 8707655914397899292686) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 96766955749396) (lf 1335435)) (node (lf 7046750217) (lf 1008916274136809539) (lf 7046750217) (lf 7046750217)) (node (lf 127008023060679) (lf 9371729702649489375262) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 9371909865326282195008) (lf 16577847527) (lf 16577847527))) (node (node (lf 5167751181) (lf 3416479) (lf 129753378816036) (lf 5167751181)) (node (lf 131403519221903) (lf 702645109854011416) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395977) (lf 9371729710346070769708) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788341934) (lf 6124958618387998687240) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 99516071190661) (lf 1144021518205829148) (lf 8560036937906308562980) (lf 99516071190661)) (node (lf 101716973625493) (lf 7822320290746845429784) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 1080959575597170734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323415) (lf 7305739390291907379208) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7969822186296669536392) (lf 954858784151683107) (lf 8560172052492199690288) (lf 7969822186296669536392)) (node (lf 12953559197) (lf 85767007682588) (lf 12953559197) (lf 12953559197)) (node (lf 23623114832) (lf 131953475846196) (lf 23623114832) (lf 23623114832)) (node (lf 3490077) (lf 9002839847275296391180) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 7231952420594004721684) (lf 13221601413)) (node (lf 3154485291) (lf 131948912148547) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 963857187447685150) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 8265105225299742343240) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206178758790) (lf 810737553325326360) (lf 129754184122416) (lf 783713206178758790)) (node (lf 4362477615) (lf 7895918115857467949080) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 963864884029079596) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 6124994647185017716744) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47830836387863) (lf 107212987531294) (lf 8560181053094384680996) (lf 47830836387863)) (node (lf 65424767508503) (lf 8855401009271242670104) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287234073) (lf 11677564974) (lf 53332287234073) (lf 53332287234073)) (node (lf 135255501242552) (lf 9002902895471056437256) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 157234323775510) (lf 954862087988478004) (lf 7305793459875714990136) (lf 157234323775510)) (node (lf 12953575599) (lf 7822320292945868685340) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 1080969471201902646) (lf 1925349) (lf 1925349)) (node (lf 3326251) (lf 6493929531958414721038) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 118757322850326) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 16107724912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 110514274869385) (lf 8265042151815214858270) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 1144031961552699468) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1225005487863463944) (lf 954870333587488792) (lf 118760409858116) (lf 1225005487863463944)) (node (lf 105564995961004) (lf 7084333434206809341976) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308436063486623764) (lf 11543347244) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443662515) (lf 127552476479496) (lf 16443662515) (lf 16443662515))) (node (node (lf 7895918115861830975622) (lf 810742495423397932) (lf 8560081975002093977638) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 9371657643955939688476) (lf 3825639449) (lf 3825639449)) (node (lf 15101272277) (lf 9371909855430677545006) (lf 15101272277) (lf 15101272277)) (node (lf 140203706269886) (lf 5460875833932270125068) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1351717) (lf 116561319460918) (lf 8707908139066776682552) (lf 1351717)) (node (lf 869299194305118384) (lf 7896161312436369653788) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852597349) (lf 16107044918) (lf 7852597349) (lf 7852597349)) (node (lf 3506487) (lf 6494001589552452780046) (lf 3506487) (lf 3506487)))) (node (node (node (lf 900803497552822404) (lf 3482023) (lf 101165136543766) (lf 900803497552822404)) (node (lf 8707709976289488437388) (lf 1080981571400237142) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262138234951729288) (lf 8855392005370522796062) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826572574767) (lf 9371954912317672259668) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 15944596496403) (lf 107212853133340) (lf 129756868477016) (lf 15944596496403)) (node (lf 29140480991253) (lf 900803493190090776) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587159) (lf 8855446056262632734764) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443416757) (lf 7231871349203642138632) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428896601853558792) (lf 1008900885470511148) (lf 8560262118987189125158) (lf 10330428896601853558792)) (node (lf 1564843) (lf 95667980976156) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 8855301945472603127860) (lf 1728715) (lf 1728715)) (node (lf 3358983) (lf 108861046964236) (lf 3358983) (lf 3358983))) (node (node (lf 56628003266567) (lf 954868679756505152) (lf 7969930297422576746566) (lf 56628003266567)) (node (lf 46734412128261) (lf 94568603549726) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 954868679756578880) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 7674728318260832927758) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p36219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c2ec537f8092184a9bec45d0c794dee3f78892910f226442985ba9103220444b8886a59f062496746b58d6a185c34d446f87e611ba9bcc7990f494dde306868688df010c23753758c3a0822237c46f0825184e1f686130a02107228cc197010109c61e48595039109ae138826b0705145e28c85170b014dce403885c8a4f0fac2f384d308051496292857b0a4d4abe03392aea6e3153c9b7c4c30a454db626a84028d3f0fcc34f5307831a4c1a9b5c03326554da63ae86a0a6cf003c005815ca6cb002c0af442587ea10929b1c06108510cce38c8160865f0ccc1bc832ea6c348f40df535f8b06162c2d4529980ce4a629aec1550b26148a9adc11d0b0e13ca9acc38d072e328a9abc03300f20054055416582ca40840bc90ce82cb05dc0be902882c3059400b8160a6ab4d549ab909d044e43429abc22b046642529aacedf1daa08a47675353a22242841859030a6a33ac4771830b1d9d4d3e0eb803d03d94d361d792f0a6970d7c1a8835b15f94d269a49029219e05b482f5349a69240840ba9016a69305ec0b79058a68f03bc0965345896219de2b485ae8ce719dc2df8672a68716ac23a85aca683027c97b866504c64cfe45187c790fe1f1a99ecb35094e2c8a99dc23f052907d62ff81f4a6730ddc99bc58f03953eb604f8faca66b03bc0af5333895e129c726533181de04ca997c12906594cb604580c2a657022c0555329a4f60e0c37182f481ef03dc2c05323822e4c8a105c62704154bae1df92eaa64f030c124808b04f916c61f98583082916be2d885750b5d1fb61ba87fd0fd922be1a488af0fb722543ed532587e617ec20a858709da06d2991c58703694c862c785a8a63f022c054531d8116030298dc1db0492009a98cc3bf07bd4c5e00c85d8a62b185420dc3ed0835221643a8884a627010c0975311802e0074060530f89b64c364508823912a208a949c1cf2526079244ec3ad07a11dd644e8775261721142ce440187d61002403c897100d4c26984930b215a083484e530b844a08648485309a12642f410990a2a60f015c03d530587261d1236ec6dd0b014c0e98180db019a3f42981cf6301aa3e02980c0ef025d4bfe0aa8593039902be2ca83c90ebd02b6056800d015d4bf625280e2a5e34bc42ce52fb876a04f40df52f987861c4c3ae52d1875a4b4297bc3970cca1d2297ac38d25e7167c978c3d525df212c42687f8a5db163497352eb848e0b5c15552e98cb621ea973c3c30ebd4b9628787770f4d4b8e2ce83e989ae06a209bc2db0d9104c6098800f026d0f9e0eb80370bfa0c840f9408387d20ddc1f340818106002c04047698086103a3b3c0090ed21d9a970c64b091110b6032842ca5bf1c4c3ae857b0dcd4b762cf92db8eaa4b6691d8842a4ff0b5c93f4791912a1e42216c3f50a3a189421652d7878e1d8296ac5f108194b4e2f9863c8413076410444eb8d7a1a72272c4e509d61602103c1d90c3a081a968c38d07a94b3e077816284070764101442787ea109a966c4c30b0121b644b886ca59717fc0228410900b210440247af8d8a0b92230c8990f5d109e28d8461084d4b2623192c78c364b023d9c4d5163d1dce3b987b2906721d441952c581220302961c3f5084d4b061fa8428a577188431482a6a55f0fd495d477d8f5a167c3be884e8f474abc3d152bf8cf20aaa95ec20b0c46189c3b052bb8c5210a295cc62704114ade0ec820aa56b03bc0ae52b38b0a48ba958c3a507b14abe4558842a55b049c08b8026a557044c0908026a553091c15543d98b0e0f62953c625254b0fd421652a39056167a950c3f50c5210b294fc1d90c52082a94ec39f07c94a6e1ce83e28f1321d43c44867911a219a94cc6290411209e4558826a52f1e6442247c3913e1f0a415d24510891dde3bb882a905b20b442687dea52b0e7c0db5293900a21043d85291873a49e22a1c54310022264418528f8fae22543cd528d82aa068291ac5bb246a219243cc8790d654a2e3eb889511414a2612382a6a50f16f42df8696a50b48ac45248a9812a194493c4879915222ac43c487d80da3b4a3bcc77910f94a0e1ca925ca50348ec44d527f873a0f7a93ec381055d49ee0ed81dd070549e6123827a8f6b1ed444b87fea4ef0dec153527580aa01f400680c0a49b0eac9265273a4b20f4a938c7790f0a038a937c7f30f33227c3cc4787a4b20f423bdc77b0f0d49b605e81ca81ef03dc0e447d5913e1f52935c3f707f21602934c4bf0a1d499e189925aa4cb0b541ea526381fa1ba4279526187ea18840328428a4bf1974131525d8cba1d2292dc24707420e0a92cd2450fe5495e1d19255823606d2929c2e504f549460db81b3074604ca689c3ad0756344a927c29506e60d22926c2eb06911a7e2fd84128d3b1a742e3869e818f02dc7e440c5818a0054063485191660f443fdc77d0ff51d963b288510b751f3643f87cca4970a5443c87cb91561f2a924c0ef004d491e26184f290f71acc3a4887b248b227c44e5243838249063f8923f91561e8a91ec8b10f5721343d5523b915622a291cc09504f548de1d08276a46b225c428523387aa48c645488ab0fe148be1d281b6a45b0eb41c582b507aa026c3fc81ab24571dec3cf5229813606ac913c0e3244b1e6444f878287b304740da43d787b20db41eb5223871606a2910c3af037d487e1ab83ab07ad) (ReplayFast.packedGroup 6 0x33baa31c7e9116151862c585530b55517e1df83e4a8bb16149a0545b8e1a1d4aa2cc2eb0fc509961808264a89f162ca275449a892125aa2bc38f0142042c0d654558abe5142a29c56128a3160c2d5544f8a9216aaa26c61d0409512e3c7817ea89320643ce54478c4a10a23f7c7ef1149511624485808f1f1e643c7544389e613bc0218898a883173c336543f808207b27dac6651f6907be2f981eea87b161494a543b83de07b42de800b256d50e62c281b6a86f019496152fd813e02dc15b81c125fa50d63c287a8a86717cc926c03703e111a6234924ca493017492440f181e20bd2a18c05f111950be2c6875ca85b01849d6440389b2100aa15c7e30f82098a9c8c5c9272150a635d863ca84f00f40f854258bfa07baa11c6170c794df62f8937ca81f17fca07540b8082502aa10c5930395507e00581f2a83b002c0f8541b808217f419381f28a1720a42855419807e103aa0bc5ff008a1052a0ac64d04a1504e14c82e0a8230c840f9540f808a104a274c4e90ed150362f8846b10611a7e021869e9023206440854018be25002a05c5f3063e07caa04c065258d501e2f58400a807186ca01540588d618f2a01c4632629500622e841084d309a41c153ff8bfa07ca9e7d3cf00f94ff62ba8522a7f716f496053f9874249e29fbc15101f54fd62f981f0a7e715ec2d453f180ae01e29f7c6ff09e94fb60c38078a7d74a043aa53e98bfe07ca9f3c37f04f54f9623b86c50c794f8e01c846d00f94f862ff81f0a7bf09b40f853dd80ae062c03c53db806e07b29ecc05900f14f5e02d846900f94e3e02d938ea0d700e4238807ca0d30a7c061488d85462232273d0690a0641aa271c4e709c51efe3e387bea7ab16743f38844a7a7093c2ec53d18a0a1c429e7c56f00f113b62768414a28712bc7385067a286419a9e6c3c107c94f2e37f84eea793016c03c480b827a376a309c6130a02202a9e3c79924454f163f587968a8f151c3fe53c38b0613c2970c7ff100e4b826e2c3c90bcf16540e544038bce100a61bcc3718ba04f46e24c37828604fc61b537f80724db62f88410a6830e7c0da514987820712835c509229141a6834850120d5202e40588330a89449e02c807c911f223c89891170432449a8a1c5030a0a450a431c77110c54af62c781c6a4db21743185055a12e426c28190548d3f13b434f525f80b64b0a926c05b10b148a62ca81cc9157015c03e489f8e821b6c39f48998bee104244bc585036522562bd84f2911f223c8948215223d223e10e822f2229223631192b690ff1e24004487590e21a1a42dc6290855216630d842a90af0e54914460f8c1e1a1a42ac397268121360ec92bc90970e5c92f4841806601e241fc05500f107960e781e4880b0fac202483d869e4932100c1d1040110761f6841c90770f1493647fd88964db23f0c7fd0fc11eb63fe87ac8f431ff43d047e9909a1fa240dc84d10951fbe426881a8f2b21343ca476d8fde1db23b8c7ef0ee11f4642087d08edf21043b74835908220d240cc87f1031203e43f880e8f6f21fc3db478590fe1e123ebc8950fad1f9e44f87e68f7b227c3de47eb91561faa029c8ab00a51f6645587d88f7721d43dd483990ea223a242c88d09091ee644687b885df2264177477f91321dfa3f2c8970fc91d8e44b87628b77216c2dd483790b216ea40ac8570b75204e42a85ba8ae720fc2b94811907615ca3f5c8370ae51fa641e85728fcf20e42b94485902612123f2c81109091f4640a848486eb1fac1ba47cf8fce0dd23dfc7e906e91ef63f2837485df1f3c17747bb8fa20bba122c7bd04891ee63dd82448eff1ee4122476d8f7e0912029c77f00a500263b680088ed71dac00447638ec600223b7c76f00111dc63b880088837173c337404d809a106a9afc54926bd4d8e220937ea62b0fd49b141f583ae07d2970c05126290fde1fb92e08ed30fcc3b4527f877e49fa213c065084d4b561f992d4a783018c10453bf8c3a4b4a128c1db04a108160ec820489130fdc24441f383ae07ca0f7c1d703dd07c60eb81f0881f0fcc207441587e61052215c3f508550bd60ee82f489970fe426541ed83ae07b29dec3990e8d10461f98410881b0fcc20653bb80c64ae228ec6250a394ee60319374a53f019c94f52cb87e64b2a9dbc4c30a3d4ed60a78026a767161c099427f8db61c8213cc27906f609fa9d8c05b25494ebe3528630a6db00bc9b653ad8c424b029d5c6470cd94ea62fb88308f3f1e7c1ba884d0fd54e9e0b1801d01854dee2c892d68f1b4dec3c653a580f2003406153a383b2189c10252b983b24ae2410c89f10414db61f585e126d94a8603392a088070fac201420b80c6076410553a1811a16029cfc0612549138e27185808a3b0fd4032851d08554e7631f939b8d0e214e2dd886f1132214a214c3f500b610a2439c88f10ea21ca002c60d0c7e1c44444889311321fbc429878d0b7600140a64871911a21c2237c5f108dd4e662c685ac88df13a423747e391561f8c1ba539787860f929cac3a106614e4e3f7878ca723173c34d538f87ea186c2348428a533076494c538d830e01fa27cc03500f113d627a857709f14e2e01a807e88270fcc20953898b0e06ca9c3c5bf0d354e1619f871090630fcc01f841090030c6c18a83828a8f200426a88991062151a9c1c63f0ccd106e307841aa703)) (q (ReplayFast.packedGroup 6 0x55f4057560ba66643eab04c2772c0f0c4c1c156058b2a0f243b056038dea221440a5601825206e2affc2cf071a0d341eb87f3248a57e2afecb432bc22ca2afcd5f91c9957ee34a85d8abf3578473a55f7857e4b42adcc5872b71574e33295d2abeb0eac93955f38ff60f4aaf8d3bd2a3f03f437484f48acb1594a8f55ef85ca431aaf6c0b1039557ae05b95e9827a06f2af3c69105b21b2242ac38d25ee215445383710ff60f52af2c13903394f7e01e93dea8d30e8ca3455e3829606faaf0c65b0e91577e09184f4abbb20ec01355dba5064a14a9a55d986c20f5aaebc65d221957561c0827caba7027c13155d1874606d2ae7c3a105b207a41238276ab9b027caa155cb8d161a3c2ec52fd87724bf293bc3bf24ed1ece22687b2ab930e34aa4488d80c622322a3c44b0a8d52f61dd94bcab57161cad545dd8c0a1772a48c3a3292151be1c8946eab8f03d40b147bb83aa1eea177c1d505dd09160e982448edb074c3b647b983a61ee23bfc1d30efd12161f784848fa30fbc3e847e587de1f92aa6c3952a99516e1db945aa80f0e640d54fe580b63f929bec031280d100e30d937c805f00bc20154db872e536aa34c58728d157161e09336ab870e7c1ec44ed8bf613b29f0c04527c14dfe238937e90b7019c42d41f5808a07d2ae0c3c12a7d56fe251859eab7b163c2b085aaab770f4c937954ca7534b2c9d48274ab7306d40db808b255956de09381b8ab6b0ef43a9545787321e6492281a928ae4ef2ad9c1052b630e640d455af87120b241e755ada47e48ec0df833f0ea556ae09486ff09e552b61d294acab531a4405752e5a5ca06faad3c35507ad56960e0943501c921fe042802910fd568e09f81beab4314d42d0527785b649dc1f0559f8b3e4b744218679247e4bac05881c0ab3b1674acdd2d90ea556662969268ab2f16541e4875cab2b4bbc2cf55938e321ceaac8c09d0355563e1e386910eb54e0638b9380ab1b0f242ca80af0eba1a349c05229879248a29d7c335051d3f96232957689db010c27645dd8bba4eba755ceab1fca08c410f8fde9fcb3fd410b8fe49d573a7c75082191d553a7674f820d1d39562e00592c0ab13017c98e531780364c5a3d9c1790f65561e9518748ab0b0d9c0b05583910a1bd2ac0c7270a4555fe0978330aafb187c34d557b8b8e19baa76c26f29d950462fe9410aaf31b1425a5577806601f2abac29f018955ce2b18480aae30e643a4556fa4820f4aab6c7f3079d55ae3e387f690ff21fc08655698e32147aab3cc19027a346aab2c0b71a35558e2fb803908da1042ab0c03503391ad632386b4aabf010c9a3555d87e60fd423f555b83ce09d2aacc5c70ce910069498400aaaf2da4aaac09d19a9554e32d8cb0aaa30ebc1e9554f825204741b5554d814206aaaa5c5f70bea13baaa4d2730e91551e32585808123161c0488580a7df04ac9f7554582b2056c0135543858e01b407355418b2605540e3553f8b2605540e4553daa6a4a5c2ce553baa6a54e694b859e8aff15fc2be8522aa6f0704133c7a30b390986133836f04c154d61ca809b035554ce8f98f47086e480228ac5150b0154c625f853109bd54be2ad81a2aa5b046c197552b8c5a1cf2a94c3c7055b1c642c8875c85530ab41bf82a8aa4f04749c454ef874653baa92d47925ed548e3489516aa4352e43a4551f823a13c2a8ec1570341546e3fd8572aa331634a8bc3c70ebd54562c29256aa2748c43a95511878653e23e9c7d90fa5543e2c585aaaa1b059c0d0550b86521bf4a135509847e0adc42a550787860f7a07dc10f099203eaa82c3bf05c1540e01a807caa030efca7fc36929c153f61589480a9f7078418654e7877a1c34a7354f987360d8c1f154f780be080aa69d4d3114153d61de8754a9e71f5c18754f187860f8aa77c11b036153b62fc81f0a8af03f4a46542b872a515c37987a1114e536a370c23f285503ce07986e1099553ae37180f0a9d30e6c1f154e782961d5c91e81c2a57f02c495f47c18fc61f0412f54e586ca0f8aa71c06304051f161c782eb06a2078418687c504cd513e2c1944ea9c30e7c1f154df877e0b6c1f254dd847e0ae413154db8cca1d2a3e2c7d70f895366379928aa9af15b42d754d58b1616b2a69c82309bd534633586690bb1533e37493bca99b0ec43a954cb86b62272a64c3930de61d1aa63c3510621531633f92e8a9870b749cb54c186b652fe16883d0a97b19fc3aa54bba4b21d1aa5cc7e9114952de3c38746a96b49643a454b3905a0d22a58c7ef092952b62c294aca95f16342d554ada56606d401d80a3021e009a945c39325161d1aa55c7db0f4d52a62fd8410a94f188c10254a58d220f1c153805f0555528e2c685a8898b131407d54a18422457a412c7a11049527e1b483dea93b525c13a549b87860e74a4cc36907c5525e2fc81f2a92b0e64a49c6510e91524608d832ca8bf0e7416b945ea91f130c290548d8dd20cb2a45c1f9068d522616e9480a90f162c2aa85aaa90b03f4197548382460cb243cc67f10f151062e09440a9030da4041547f8ada51f625a85aea8f7129c97447dd8f9a1f72a3cc8a510361662a3bc31f008207caa3ac065256921e643c8754a8e70ef43a9923d038151c63128424a8df040c0d4528ba5160c42a36c3df06fe09daa35c58d28a951a609481b4a8cf0d9404154658cca) (q (ReplayFast.packedGroup 6 0xcd61c696b919da1e5c3cc823f0f961f8c3f98291066a0f3ab58c7f30f325ae24bfc97f2d613f860fc8fe092ff25fcb5b56c583d21bf41975271a4e21ea2b61c0e30ef61f22b60c2df0d995afe06282df1f915af6602953516b55aee64d953517095a66b4c8cc0898b053c26256b999da54d45ec56b7815e5ac6b0f96b0ad6b49040df56738fb21f2c0fc83552ce55ace59483cead635ac46ee48ab834622ac0ce56b1818a0d547e5454f8a9e130c9ad486b8c861db44358666ad5f1fcc3f894572d5b0ba43f156ab839600f499556a985e2496ab53c3990c9206a21a5c28f06e60d2ab52c6390dfa1cf2b37c0bd2cdd5a8e0f3811f065d5a8605b83b90381245e7e594f721491c5e0fc90a48c934a149de424f8c92367473b960b049e5a5c48b8716ad3f1f1c3ce4717ac3e5a7c31d856f0e7e1c5c10280c51f8e08747ea569f818a587c7e5569dacea53bab4cd535174d59cea458373051d59865d395911ba558c60f3931ea5bf02bc4bfc3c90b2a5984b3949178792165431d856f25be02bc3a086890d1a5a1437486fd2c620e841d1964b12fe245ca9a87a1114e536c16f9682922f02bc3448919122e5632b18c0af0d1a1bf43449630ad2f093c73b86492c165a5cb0f80c50c763f547e596991fae1cfc2ab81611f7a0cfcb4dc36116115a6638b8205043a3f1ab4bce77049e4e9ab3ac1cb01162172b39c68d0d120e841e4859503962174b18808b2cdb0e8433581e904f95886b1087a4acc3072ca8bc08f10b94f4e08a8125004d4cbe16c9660965349040de4a3ba4de0f5251cd24107a91d161d1932e849f582c73b8691078e0e343248d9d0c7656a496f937b2a2e563cb26857d0e2e093c15882d914760f543f8923f2cea2154594856f0e821ba437e87450ca228e251dc2b12b5259341c688a70ff659f41e74a39947228ea594c333165128ee51d93d30c9e1762594cb291ba6396c1ab966c849f563c38b86912b5259349bd863b078e1b3c36486512d2a5a5c44d923f2cea0b24b39856f0e821bf41278674ad2f0e3467682c92ce615bc3a086e90e9559ceb398475216a42f41198ed2ad2b563c38b8691078e5a4e1239650ad230eb41d78c1aad1f058c0e4568d80f25572426c84d00be179ab45c38d2cce5244b44d659174d5a1e15f82d51ac14e1e2de9386ad0b50c4426806303995a0e6e996791a895a0603192b6acff08f41c1567d86aa3772b3dcd611bda59e60fc835522b159de88791090d4a4432b3accc119f2578c60253d387020dec9e95673866642d485d905702ea2c2459e814b158159c61c0837b065559be05d802681ef072407b8162849f093cb28566d82864162373c2f30dcd2606195832d008207c24bfc97f13021762b35c7950ff14b7e17986f925bd59a62b7873caccf1ba43a35665abc239329bdc71926f53a0e74195e11cb5598e64495e118d5598612383a125120aac9fc827703b2022c02f81e70412496c2e5965f85e2009ab2ec35513d158ae52b962aacb70b3c863565986aa465ab05c4b72c1639d2b2bc35521b159568848229214158fe37e8738ac570e8492d927b05e61762affca570bb119263248e0caa9307e47ef4685872e54d494287488c9339dc6ce95ff0d0a58ac32482df2a9158863cc9534aa9702540dc55498c92592cb1050c3871a5934aa44be18dd20cc2324c691078e2f8436186c12a2e563c2bd85750b221c9c38b872d276217dc33a86492186105440084f2a1874ec40058039254a12025f0c691078e545c057958f0af615d4b1f838d059e0f1c1a687270e2e1cb4b2696510c9219d42fb954b218642ec1e790b70fe6134c3cc8be0aca71dec3fc5651854e5914155562b9cee3674aff86852c56594416f4fc59f8e3f141098fd4ac8706d4b2181b6aca31a441e382b12a2e02bcb2853d3a4f64f4c1c15651871a0d341b3963f2c9a0f3c3f887f3247e1e646ee964f2a6a5644672564f954e4bec5ad564d875e0eac620563f8aea0e8c0da81b7062a00ec1c1824d015558ae73b8d9d2c7e58aab25c2bf0592326ab24c03d27e958d61d69634ac430d9cb10563f9cee58fcaff564780be4ae2b22c05f0411590e01d80aaac8306dc0da803b265558fe348863b0d9158f693783d6ac770b2442a56299a5a0af47e48d2d1b7a53dc0fc82bd21451ae60fc8fc68d0b383434296290d7209bc36082d9015e0314b0f96399f8a3f5411582131d36585c7e35637a6063de485c80cf1f9158d61d58d1cac5b03647bc5629ac5a0d9c05792672c5258ce1e392a8a4cf03141e3824724ce529498e56318b2a0f240e5885d24f6008404785d92c5f0bcc1c1562d8d2258ae1b39629859e5882b13c3f307ea11e2b10d3a72c41589605b81c097c32f84ac88e54ac470e0c93d824b0bb158860629620ac130e84b0456219f92587e6a780b718e9579eab792fa90bb07240e5805d01851a16351842f0c760b3c86395e7221a442488786050bba18fc42e886d0d09579e31d95e706ce1af4a5390fb221242cc9d3957504263f6485080cf04da3e22189d241079d09a61d0831304d14e9e2ca83c92b2e07240e5871900ba4e9ab0ec01d02c5586e25b90faabff57fc70656198cb644329d8c483276211e2b0bc059040558563c287b701ce08ec04a81df04f9499e12383a124ce09d2b09d4b507ad58469228748ac1f0b8c863560dab2e) (ReplayFast.packedGroup 6 0x129c72d554b8f4a5a8251dca3b2b2154be04d8f78aa57025413e484d8792165442654bb813a489aa52d639289a3f1aa49c37f04f952361c59590810f0d9c04353778aee1482999c2d9218d4cbe6a28d550942161caa580e6a4ab0b6492a52bf87921654b4e526780aa01740cd52558d2249549339632a4ab0f1416c82470d225294b0292b925113a26af988b2810f021c1678ced10ab21547264e61a532149271fc15708421492715c8a329b52d6e374952c95131e6416489538fe60f522f3c1dd2cbd093eac88e62810f093c04382cf07620e341ea87f3248a0e34afc4087859e021a11bd4f5257e0702043c2370d46093c1d88281010e0e341d883d50fe649142f3811b0fe248ec16c96c515125a2c1be83a124b649ec1798b5b0cf2572ca7a895296b7524c9974a8987420f14a779255216a028c05285752cba5aa493d95dc8bcf0b64b44424f846e2d6c2f38e8905aa0bdc1278e45095a091c1d08def0c5e01c41c695a706aa1fcc3fb9615248a524a2f3c2cf05ee093c5ad85e7023612ec11b838d1cc22a24b2683d50fe61fdc92287852d8a38fcaf08dd31c560d54256919095130e841e3927b2d521654a7781cb217202949998a892cdd398611b838d13ce3984b2683d49cc32d6c2f3811b05ee093c1c687f30fee49143c296c52cca38fe25d838d1c8637b4730966706aa01c425096a301ce1d2420884932381279e1e38595015e0a7c0e545e7859e179a43dd285280d179e5ad82f7049e08dc71f83ab078e091c1d0838d2c9a37b44f389e91b8e02bc256925b0cf21a5434982f310f6176432881e904ee0a7c2f35253a48a1e64a038749012a19449fc4e3f871a0f543f992450f321fc491f87f716b60bdc1278237048e0e8471f8e8301fa06a45f68bc3174e18bc256807106aa1d2432896149d070e34b3383a12d8a0cb40ee82f31d061a5434995fe9d070e349bd96632cc2578c7414e3fa48a1e6411b83c72d520e841c6927b2cce5a8c71f80fd0bce06a448c966e9c7f08dc1e396c5015e1a54349962a96b72d6c73b4087871a021c1ea4b5b846e0cd616c9694846f08dcb4383352c1d26a692287990742515ca0387490702494a19ac2372d0e0e3419a83b107aa1fcc92289a929de431c13696672a5926a619a83b1046e5a1c1c683d50fe626a41d09457174e0b94b2c49a9871a0ec41ea87f3248a1e641d0838117b2501c9298748866b0cd473b49a5a9760f5243bc24b070508deb1a82372c960e341ea87f3248a21dc4d2961f2c6a592c1c683d50fe248fc0e08c74934b0e8ca7792550aea1d1c37494912a5a0df4b554877846e58d4b2595ec8edb594c0724237ac6a0cd41c689a5046e358c68e8c1b2cfa1db444d88a72b5a57ca3b6c9a9038202cc6a282530d460e343a487470caa1ba4167949107aa0ba43f887e324761db4a7a95b510ee4dda4d4c38d247e1fc4435494f81fa06a211bc9a52c6a0cd41c682bf25a21fc43f987f724761f6492287b7129e26a405b8c8b1882516c1aa81f919061d1c37494912a5a0ba40ef948b046e156c381952a93530e3415f92d10fe649144a787f1247e2694b1a83350e8e1ba4a968e77291a077c37482bf25a21fdc3db87f1247658d4b39870312a238fc2ad873a92a318ecb34494f857e4b443f992450f321fc491d89a50742094cb1a86a3066a0e344d480b71ac2253c4a88c8b18825abcac893bd0e92090c14585e50ea2199c383870b246926a615f92d10fe61e643f8923f071a26a407e81a903822d6a4d4c2bf25a21fcc922838d0fe248fc3a386e92d461fdc3db832f1cee077c4d4948d838231024d4d23b057e26a471f855b115526a631d856f2d061cf24d2c3a12a5e02c4a4689a5135259f4a779255014602942ba81c7276b054c9da567dac6a1a8c1c696c8a91b54bc05883a1071a0afc96887f3248a59f408d92550aea072c3a3837d291959f615f92d10fe61e643f8923b2a5e02c419a838d2cfa03f40d48bef174e516caa08be6aa5f58d419a96c7023653bc04a96cb1ac63474167838d07aa1fc43fb923b0f0a516c06f8d5b00d654bab65d4ef014a028c04a811b071a0afc96887f30fee49143c2874701be1ba403594912a5a06640ee82f104da054c85a965d004d5b1eb1a86a3071a5b1cb64cb85010e21ae16783d4810f0e8412987f32d5e1e6492294072b224ef43a480870bca21aab63d635066a0e3415f92d10fe21fcc91d8799248a59f407e81a917de2e9ca2d966717ce156cb3996b78e061ceab3ec2bf25a21fdc3db87f3248a1fc491d83a1066a0e34b3e96672d460cb4197837d03be5adcb638ddd1c7f0afca2d81f91c7d5b1e97f81550ab6067cb58c05500f938fe71f83552d615ade15f8def1c8a0d540fc96b180e208d2b3ec2bf25a21fcc92287f124760e84b1a838d05ee093c31d856f2cce0cb439e82e90e061d443f182891bba1f64b3e8346acf7197411f825eabdb0e34b5883d4a4a7025432892529ac32d6c05b8b84866b358419a80c52c3e5a1c1728fc89ac316541e495ed066a5a1cb1a82f70e9a093c1c6967b1ac234ec25683d50fee1e1403880e4ad0b28ec0d4567b866a5a1c05792d107921654b4287f3248a59eab41c7032ce559eeb43838d05ca59ecaf09682866b0cd44bfc0c52c3e3f6219ad63512fe592cb5b86790b2a0f24b4e8ddd066a353ab5cc7032b2d)))) (q (q (ReplayFast.packedGroup 6 0xbc134886d07863832436c02f1c1a0d9443646e7898e1c5437c86e6968b1ee43b5486d810609a41e0886d040a53dcb0b861d1d5d21b613483c105ba2d1416e826907820df41d090b310da07e46b1486da16621b486c833d03f20cec10e821b2226306c9d291091dca1c8c0c3832cac6b07e485952e5897e4b9219ed0b3067a4362134c02f04d23832b0acf5b044a3be29e0d3c12c8a0712929c06d06b23c82862c55b0a493c3621a8f3884d30d941344aa79e1a3c6c10c8f5a87bf0e649294269a4fe00bc13483df06ca585455390c4ac5301b475e56159a5a314405b9628ac030fec8fd55fd857a07e477d55f9914e1d2aaf5c1c900ba072aae7c3a1024a02940d854a580f2210401a81b0a7e3226c91ed23b28b53d9699681c49d1f3a847b280d91fe12a1e7508e8f019e3c521efc02f04d20e841ef8e0c84d32a1c862802f06ca34b40fb820329ee018c0e28c51016e09a4a5240ff81fe3c32862ca87005e0d946968dbd03f20d9c58a806d1da243146289361016e3f1a862d0c527ba015c006800f247a058a757d61f1d5d404e456945a9faf0cfc7eb4eaf9d5e404c1198ffaa6c3015403c800d017d4b7e02a932c95832b046418359028641ba436c86d168b4b7c68e486d90da2ba460d806d06b204f482c8ed516874d9c9f8486da6c20ecc852835916862b044368b44a897501c91280dea74b0ef483f81bf067a1eac45895b4a6c307e496f532f877a516c0a59360a5bf37b46208def24db0ee44365269a4d2089c10d9090a4d33b44767c20f1d9d496e92d821d04363b7a92dd0ad04663b42880d0ff22021a9487e4bef8732512c0d44a87950e2fba92ac7d90f2d48f62c9885ca18b0714861c05527493e662ad81d09d0745c47868227224939fe11490909b8f017c0318fbc97df00bc7064bed80ae058a4d4c39913512f8601982749787529c9d1875a974f003c0b14b3d80b20822553c20329ee018c0e24a8787420f8a50fcf991e2e032c7f949a7802a02a24d1c035065d21b633f9625247a53d2017c3cd10da0ec41c6888d069a0f4c3f99245005e57e24bfc4d70e8d253e26991c690db21b41a6808705ee5a5c1c6802f059e02041eb87f3248a57f40368ee490db021c167886d114e1fec41d83d690db021c41d8087005e0bdcb4b8081071a3a0cafe486380da214e0fc8f1b2c2e458a407c3c524b5183e33595ce805f0b3c999802e8c17029413a45dd8a6249a2176c13d0691093e436886482b7161cb00402f859e0e34351802f0742021cb1a883b079e1fc43f987f70fea48ec3e587d9248a1e143db880f0f22056c599806d0c16020417689a3134e347469d945b1ab617740fe824f030a060c07e8343265e1d446a283fb09421d243a384590bca18fc37588530c1d093e295853d049e3552176c06d05da37722eec86304710bb6351945b03f208e411a85dd039e178c7378863143e0bb2431cf0d253e081410181d11e8616f4005854d086a104c79b460b80da353c3058ddc8ecf12443a4460b885e1a8c0fc8239046a073c2f185dd14aa0bb63b3875129161a0c176860a8ecf1c1c385860b8eca49b22eec2430d020a4214ec00b0405093e26195aa83a34e8c94f820300c614920add635059e0e34043883b079e1fd43c887f1247e00bc17b9697010251a4599806d02b64b7c0e8824f1a3a355460d853d027a060a127cddd2bd631d20e8cdc71a7657ac62f415b9ac637bc7228e631cfe07e41fd8ed11dae08142de840c81ff3be41098f5a805f0b3c017404787560d5c1e9402f810e093c0ad860b218e20ec86c83b12d061fdc3db87f3248a1e643f8923f071a599c8888b3300da3b9401790c3008e593c5d340478ca2431c0368ee5010210bc86c82470742501c0d480ff012a00a404b827d03be079c1348235047601e414e81d10c5a011c88796770bba2a1c431402f810210bc12982f7078a496c1348315214240c42f4802d03ca1ec4402802f21ce00e49ee883f0389182eaf7815ba666056a2efc0fd17c1056e446824f069a1a8c1d88087071a0f3c86387f10fe648fc91d92452cce44440ad806d1dca0204217863b2212177cb0b90b303a2084c30590a10c620c7c0f3826d10be40c441f93dd00f23e247ec9065008e016c014808521e203a41f6876682b72ba4584962528b607e45608b3d2166164c10194f702b6071a147c28f06e60d12446c08721b220ee1b083551611093e73b90c712fe0f1cb548087111a0d341eb87f30f32093c3fb824707420bdc41d9697218619444a78aa717862fb4256806f0c5e58524a7c3c7048e0e84a03809504d209f241dc3c70b2a20ec0e481cb02c60a7c9bd424fa4aa2fbc1c6824e911b39dc4bf83c72d525a1c04382f7111a5934b4187f10fe648fcb4b894f154e2f0cb3e806f01023b524a7d2450f32253a741c06d1da9253e1c5964d129e3a0a446c3c70b2a20ec0e481cb02c64dec38c888d053e431485190b5067a5a6ab43c97f05b25a5473b497f92fe57bab41c3d707aa0e2cb3ecaa706ae2e9ab39c2f1065525fe73b92df12fd493e2ca80af2b2e07240e586790e0604e4058924eacd30e343a356658f8e1ea2b31c55b0e81598638195b496e70e2c1c48b72acb31a74887565381963fe2b1cc55b02aa0672b15c6ff02460cbaaffc61f0e4157561d095d5065157b631d8480ab1b02bc344958cabbb) (q (ReplayFast.packedGroup 6 0x21e234cc5bd0d315cfe2a6936eae7b0e741f254f387560ec46f747cfa9e61f3ab9dc10b1edd1efe0628f6285f70c1417d87bf04b90dce1c7837285ff0bfc12e5739a482578ab9bc6e91ac15cae1cc972a9d1f0a7c17142a185423a3a1b9c7970f3a1f8c3e3837305f20972457c3b70e1a22bca2d55f98fda57e2b9ac24724f209dc01e97338be607cab98c03703e50a5e12388a9115a1e9411b4293852e0dc4149572fa47e5a82b96c6e90e755cae3cc924503520c249de57298df61bdcafd57278c3a5912b92c30b27795c8e37d8740ae430e4408581a8ae3f042ca6c571d87560f4a454c3990f3249144544237877a08dab8dc03502595c66b2692852bc1578e1da95e29153501c4548748ae2f1864390571581ea0bd29f4c04527d15c4e3cd87d7061952ae0a58349295606fab88c2db26315c3e0178d9cae1b01540614d71ae1a35c41ad8dbcae1b0d441aa8d7ca51f4a3c188570b801e005c03c57098df61762b64c3992d92501ab83c27b04ee00f49ff5705803e00440545689ad124342b81c3f907e613ba28bc51721755c060698ed2abf71a4cafd4ba7ab5a2e9c05556ff8712098ab7ec00b025d5bde98096e8ada70cb4020832aab130aacac482a6ab5b005400580aa962b0ef40df4855877a56b2043c3bd038100be58a96d3005e021cb7b8854962b3834043c365010d0a3e1e296fc810f021c1478b14810f0a3c04356fda94a02f402b81c4ab5f046ca1394ee8fdf49bcad7449b89361fbc97b4b15a1b220ee41d8dbd06b22c52147c28f07360efc1f156fb91364ef2a42c6e92909550e3c29542adf317cc2f7832eadef0b3cb7ac2c7199d5bce33c80b1055150d632e9434ade35b9c44d41eb824a07ac19756ef9d121d52b76c1db03b20a9ab75d4ab06895ba6194888d03e157b62b795ecadcf48ecb73867929e95b9e1da923f24760704b7180b10fc608f415556e5adbe018c15256e3876e56d41a081beadc300ec01e832eadbf0aac15296ab8c460822a0ac3c92ce93e5e00580c29d1f023ca0a428f851e00bcb5582df218d0a3e1b2828e950f2a1c74780cb01a63e5ab6ec4c90b015b461c483d48e8b1bfc3a246b98dfe161c35c5427911a509c194488d865217f4196428f851e22341478e0cac97542cb12563fac9658fc69656bb86560e0c0ef823d04bd4b9629892e48d7304a46b0428f8d720e8ca78828eaa171eac1ba4fd784ae1ef2560c32b0bf22602147c6b91582542c599828f0d720e8cb3b802f07c6306c1be8981188216f40fc8359040a4292147c6b907460f8cb5d80b70d720e8cb3b8fd72da62b04a85802f2d562ccc1be832b2c4a077c3d287a90f4e1f0c3e687db04c20a3ab5dc6b91582542c59986b9074601b4b5d83e284c3027c3328260ad770df41968d1d01fa04f497d83592c3f1e9c3c8817eaa1752441be94f8a86b0e5c131874b8f8e228c3a54ac195825b4c04f8e4c851f374c09e81f906b20a3a560c083056200bc35c950b1a9e0e8cb3b96bb01060ac401786b92a16353c1d1967707860ab4b0f8b33286a2f0c0b08c4103f22b02a1ad4352d415aee7eb8b3318ea02dca1a9624ad5b01b406f543580da50d2b4cc2b72cc708fcb6a550b8746046ca7794f906fa542aa1ad43501bd593e01a812eac7f0afc15b8cce9bdb5a7c13146b997b21ae46a7922d2da52dce1d883d48d731ae47064ae980ba057248bc23f04b91ae65b98ae9122e0e6c35c96d3047e026c1ca802f2da254d43cb879d0f8e097442581df1bda0cac1d996ac9ac31534923491787362ba448b83c107c20ac435c83992da6026c11f95350f2e1e743e3825d03be0cac17487e30766377248bc39b0d7200bc1f1837d07865a64195832d130207e40ef80410b7a18dc6b08205122e20fc7e34ae98736593c01796bb0f361e44574839b0d720cb407e83e30782347460d813d06b201b40bf4b739c1a54445b94b858ade18ec3a04b7387361ae401783e306fa0cac4c085c10b7a17ccb1f96630e411ae6b6e86b9005e2ed4b258b73170a0eb45da83d50fe64914b3356dd805e1ba435c8649199e326c1c5964b075a0f54b6dd25927795b66246937cadaf0f040e556d5872e536c99f95d2ada700bc67656d185860adc67f46498c9254d2b67d69f04b94ebe3d287a90f7a1f349d756cd8ab61cfa6b0c0b71ac20adc60256cb8452457ab64c7a12bf11ae61cd96770d71496e04d944a9faf0ee41dd8c8a8d730e6ca7886b89b8f3bf477382291e0d1ae6062802f2c3e496cb4c86b904064e8c7e58fd71b8d496e68e8d63076e306cb5d93790381245e92d90d1122e087c76a5699ad3237bc62096bd8f2e0eec91f96249ac3358405b96bd180a0e643ce809b047e1f1c12e56c7a4b63b54852821f21a15abe0d181990ab6059ab55c2bd058e326ab4dc82109bd5a5e93783d290f3129c16183bb10f1528691280e68f1f1e3c0c25129871606aa4d3c8410066269a774cee92252528478c51158162038a774cee9043e08ac88a4087810e3832b4ac38b2d1704140d4568984264292b43c05500b20a92b41c2cf057a34b2b3ecf1b22c608448954ee99dd2084c77d460b8742079c3054be18742079c5f0567787820f8ab27c37d07c521b600a8202834f02740d342698afa028c049402f805e09a443683bf1c1959361cc9590a74b08b4118821722d53abe10a8efe90db) (ReplayFast.packedGroup 6 0x553465a5835ad2e06aa178c11105e13abe7579165042e3c72757c22d1d5d60ce10a8ed0afb702dcbed5285a50a4bdac18c3af2b4560be3cc9407012a0e8413d838128ad48e6a2b9407070248e2c16d64d16e960ae54380d1019a035474b5829908a167ac13c0dd01b63a2ac12c0150016029a3d1c7a30b3d5c063cb8799247e21140e080d50b3d594eb2997011d36035c7b157fb877a4b7250fca1f1d53609475480d71ed9447e9dd851e9fa3447cbfd8e9b01ba3f428add15b23663c5c1199192b02b47e479898151e9d609606680d11d315faebf588b0b047566c2cf5821857e0b2464f581f86fa0ddc195581d8b424bbc1eb581b803a003c0555631874209dcb18827ab033505c23e581787624b72b70d6e1263d4c661cd9318b02712942558bba82b70e8c0ad57979da65e5c85e4efda7a606d277dcefd1df547e6c0991f9086e4822c0ac4351e75604e221844f23d55f7616797dcb0230e345b951d9adc24caa178c4c905e12dee5bd8b67057e2d825bdc2c9056e2dea8add15b045a08bc7a7515b9e4608c48ec4f159e2a086c8ad45ef8bde17cc195580fa74a103ac06c5f10825602e5dc809d1c0d60261d889a4b00f20ac3a34e919d223c3c06d8f20ab770e54add53a58746049401f81b09e33457c78c4efda74a601c10c822f1df9601e9d28f07042a3c92196c3a30bce0cb419581d727a56016c028f05041a3bc2c02c223042e4472c01c38d2aa1600604e8b46afff104400885d8affb0b2415f895ca7ef300c3328c6885e30bc49fb55598b7a5562bf6c31f2fd95fee88f80d101aa3b6ab44d689212902fe006800b017d5fe62528df09a470b3c15e8d22afef58141e4851d0391588e1d09622afeb1e64aa657f3a3fe48442218f44afe317dc20657ef869a0f4ab80c0d1019a3a32898cfcb219a033c7bd40d3a262034c7c080cb1db5034e06780d31d19581e02d917f806e01f23d1c7a3037d44c67e88f6301b23a6a88fcfc92e0242e2133c267037d445e04f809b16a53bae01b96b086330c64b034dc7a23e445c77582130456371a88bd11f046608746e34eeb9dd6087c88b511fa23e44c410782271b8d44c68b582111e49447e898911f04363bca8a3d14722fe084c1158f04a2ff3bc410f911ca28f451c7a7821122fd5f8ebeb97e2ac5b04fc82f515fa2be3e0406b8edaa2bf036c06e8e8c9e3342e4b168ed29df73c648ac915f04663bea78cd7ef1e32087478757ef843e086c8ca4c91859e3242bf6d2cb064213d2b2fd27b2cbe0e0abf5c81b0b3d5fa692c83d699230af41638c90afcf07e48b349a5871a2692bf2c2cf057a303abf1cc0f05662fe2bf0c3af2fbf167c3d181c0afbb0b1c5fc57db877254da493c93f25ee249abecc4ab094a34caa45c3b329155f5e15d82c517e55f561d795368edb1db41eb561d802a5872be9cacd25ee2c3abe8d72126f2578abe7c017001604d2b84c14b03851bde37b9708af9b0ddc3ae429185660a42bdfd7bf03990a4611f8290aecb0e643cc9245280e1d2404a976484d709acbbc57cba97a4a04af057c9a5021d22be3c1e11af95f169a7943f03610bb61da82ecaf870e4ca3d57c18b0e06dabb5c39f29e14c5ebb593170bb15efe07a838295d35ebc574532985424ca2bdec01d259d5eee052811903614b3e1e482ad02c509aeacb839f2cee0f242ca81c92bd6371405780f507060a8413581b1055a4b3ab29cf792ca63b4a7cbc00d1f2d5ee60c581c8ae7b0f0cb9e57b7801a002c06057b583e6005c2e082f4af675c2c5f657b1806e01e2bd7c01d002e02fabd6c20f21314c5e98b8021017d5eae4f382e4af534c4417a57a7841e42a2bd2c2f510ed03d607a97a38dc60bd2bd0c9e7290152ae17583b52955550eaa1879c90a32144a2d579f871a0d3ca64979da4b22272a41c6ff29055e6e0a588ae86e7055c02a81a085f70dcc17d81acae6b1944b9a4297873a0efc16b8296af3353247345797843e458aadbc587074a0294adb5795a63a5b7abc9c1f92c2e42cabc8c0b72b4958961dd96248e2f0d4438b4cff83c233faafcc1e121415416a8283e284ab0e3c12a830705f257e2b0fc3b7027a587c0df528f85d64a3abc7c28d22c55e3628281beaf170e1c1c48caeaf130e343a45787891a38b2bc2c7030e6d5e0e78b8f19087e3c4abc0c6e90e6d5dfe38a871b29a15df625080e6aa63041ca9842ed8f4e1f6c176577b847e0e3c3de5779873e4f32176c2eb06a60bb2bbbc6f318f95dd61a98310aee7003400e8132acf708fc1cb87c30f7a0be4b3d563d86ba58f4a375771869e0c4abb7c2d5218d5c96b9281a8a51f0e449479720aedb4de4b50576b803e006405f5769803a005c061573f8e325cfabb3c35306915d963288278a8b30ecca2c57638722040cb89946eae330e64b8c5761807604b2bafc6e509920bd2baec34f1bb95d6e0668086aeb30ef4af3430f85d60c3ab77c3b12ddd5d5e7bd90cd2eab036c85a427f8e7e09fc3a0575391661d52ba8c4b921f55d3e2e685d30d2d5d3600e800f01515d2e00e80a8846f48fc91d8236a5171bcc083928a861b0d4c1864a3b871628eab9bc1a9277a03f4b9b572da77a1c0cb96574987265782ba3d721250a5322459c39911655d161ae969728dd22ce45688b32be75cacaf9529b87824a6aa4fc3c1293d4a3e085928eae87030c0e657418cb6))) (q (ReplayFast.packedGroup 6 0xb441ad9197238e479c8f1913707d61bb432d8653039e4df43ff88070eca01348b881fd1b921852026d64525324e8c7fd91cf053601348f24615842218547958469239d20ce6f982f70bb620cc200835506c22bfa200d1c723c644dc32d865d00621002419c2d1065e03f4a96962b1b860eac4198dcb871a5a12419cbbf06aa20cc8ee4dc98e32372a6dfc52d0b3915061d895133021149e25d86370c7215042938df906aa37224a7c7992b61149e2f890e70a821cac2f987230a4e0cbc31c894f1b7e10cc22684d31c763cfc77b820f25323c2a71dd50300b2016c8bb820f228136fe39585f30e5218642a0914b30da36be1078b3d2301253e2f986370976149c2a0894f1b5e58ac1aa8de49b5f17cc31b84bb0a4e15044a7835506c22c2a4a7ce172c562c5c1ac8dbe8a83200c391872b0be21ca431c8637097647746fc85411c7620ce4a791e690071cac31c85f10e523e822a0c7290be2149c9f787230e5617cc19781292c5618e431b91dd238e0e3419780fd0a822f146e4971d24de56c22a0c433089a473c795807f80b601fa293c6370976149c6bf85410e5217c431b86390a4e362439585ed23ba471c2228433089a478c7cf8d948a830d546b945278e521c8c39586390be618dc2f685f1097636bc6fc835b0a4e38ec37991e68a4f0d6c8f384cd06b647748bc8f291cfa44dc0f18527100620cc72187031c821504898d7eb2999390e27a80fd1c8614d4590811d178a54e49114f2986b6478a721d8611c8536be39487230e5618dc2f685f1097644e4794872b0be617c4394863922f218648988637097636ba8bcd1c7060e44ea794cdaf1e52381289cc7290e5618e42f8835b1f43477430c8fa1238d44c68ee8fa1886611347958429239d3e7e2498f2b23ae473c7f28fa09e5347848ed91c5088a10cc226849323aa47347948fe51f3d36be1a88dbe99ff33fc6d74f5d9e3a134c7944f138b0613ba788d179086645ca784cf1108663c4a765c0fd09e936962cf92d92b6912ee391872b0be61ca431c86370be23d7425d8da501023b2c78491dd2296083cc3591809e1314e47844ecb8e521c8c39586390be618dc2f88f5d097636940408ecb30c61bcc6c44ecb8e521c8c39586390be618dc2f88f5d0976369404098631b12479c1a88dc89b4b61b472384d31b4a3b2c8ab822723cd3b2e77c8f29041e3c2c9dd8ecb02ea06845904da589a610cc2268f3f1df23ca410792af1e1512ee7ae85f10c6e17cc31c872b0e461ca46d284ba9cfb1114bc34e47a4363cda25dd86d1cfa13d407e91312c56570cc30960b097636245e2839303521e644228e2d0b3d390672387191c8112ee89898612c16068428e93bb22723be425d8e2d1e06083c7905139889a11048df8227227144c6898946d30d22cfc2999252a8db2c84720853524a76184b055131898613bc2c1960b097638b47938b2124a63722793c0711e9939f671d80711eaa38ec381947d2c1614cc73e87191e4d369631b86391b4a3c26784960aa24f0e7cbe04ef599ea199472b4da59eba17b431b85f30c721cac391808130c65e441df94ff224e369477a82d728d93bd65f18cf51dea078404d8f8ca24f18e404083bf29fe165c7ae85f10c6e17cc39587230e5213d4090986f2d6201f4893839d304a12e471690992f4e44c2bc8c63900d618dc39598732f2261c4c3757919aae0af4bc85873acee61c6041839d05c161be31c80810be2170439587230c321ca427a8121030e4f5cc37948f098615d427757919c76355c63f84ab07725e42c37c3e307861c82a3fc58b291d4a4e2c193f309dd38b625584a51c593c9e71d84ab1d024a4c6f24f09a8fe020277ad8252aed20164028ef51e4e083c7844805900a089c10d9120900b44cc108916c8f6300c4107986f23161ec42698805080961be0f2820f060e462aab0d14522f2083c8e75293876e608a90dd13b044e471a7aed86f0be218dc2f986390bb61cac39187291eba197432d947d0976582c2579189a13247dc90d91890062134c9498404a313426490d830723ad3d7639585f30c7217b4c3991530e5617cc2f6863930e255847ae5153a3c6454c1079188b0e761c40408f5cb0e3454c11391e2b0df17cc31c872b0e5261bc040986da3ba61b48a5586f8be61cac39491dd2296083c8c0986b30db089c7aa586b8c721cacab0c7292776558489356fd802e5bf2a36c39d28d961a6c34817d089a471ac34cf371e5610cc0ba8f430a3a3b32c33c0811ea961961cd981f07c5618ec0f94f8b0c3160c277857b0b5545168a284332275617e09e83b504cd61762c281b8a48f160c2a49246b0b70da45c25379ab624de40df585985965b42c2bc38d0762167c4218845109e48ec92287fb299a1d1c1e987030dd20d3439e5855878a16546e281c9029e59bac29c38d05961974a5a96d0b0a34bbc2d0584f878e1d6ac26c61b0849534ea6486f329a5612e1c881a8b0930eecace541f840a080c2de941eb08f1fec1eb45658b0e1592b84c3b52e1113161cf96768227044c26255bd8b0656f2acfc3bd2b3d54861c69520b08b0e8c9e985e7066134461db8d10b06b0e2cc1a52dba5b61672c21c3b1075a0eac69058419e62111c7a7583f872e1d1ac1ec395035560ee61a945b18a960e6c1c8a1d0a5a2862b08c38d2c2158ae1b3962ab07314cc29c8a68b06f) (q (ReplayFast.packedGroup 6 0x47bc225920e8ea31d4487852e18b1e4a162c285aaa4e70f14a9f525d8aea06d2929c215219d45ee10a917aa3ab004c00d842f00fa475290dc39d2985484e8ce84372349478e012801307e60fe48f18132a3f304f40a1894ca3db47e42208457089a47b28f3c433087e3cca8f1c4ef0b0e04b28edc5c30c793df62c88f7ca3ab47548ed844108660fcc76b51e188963cf28edd1d523b60fd41f9844d21b5476e1fa8ed8a3ab0fd41f991cfa1be43ac21b8edca39b156c9ae47a3876a1e8a8bcc63b08f1451609f9016921b12344864f13a28a3c4c2d78569142545168a28f131425451651585d10b8612c4336910d0cb6297a789d14507ea43c48bc84331e26441a246c48d238f0fd48789145085e006c009843700fa3b928e2c3f507e6471486d843b21c14716218844721d945e61fa83f321ce10c48784f0d889e3c328bbd2852a994576471964ca2ab074c0ea87bc900f0ee44034e4185b24fe253bc39b1c8121ee16092d0891b21ec52b848d14ee3c4e8ae90fa94ef284c53b9145091a069400980210152441c8aa8a331e2602742588f809e275c645374a7790f629dc7898a569efb0fd41fc956894ef21ec509855d14ad21ee43d914514ee21143cc9245280e124cab84a77891a167a43dc48d0b3e451450983f3108a45dc43d8a3291c70274a24487b8ac621ea469c0fd2b61123650983991efa1234469852b0aae15a42b7856314ee238c53584bf2d1604143cd882309b9234e7be852b11a645e498548d39efa14ac98587991efa234c8e251b587360f92469d5b30ade234a246ca131efa12348da91c58ac628ca8daca131efa14acba39177108a46d42ce90e2a36b15a47bec49d07ea0fcc23c863b1ef946261d883d2a2ff0d841e94f7d834a17442e18013004219b40548a2b091a3df2871c02f13893df61f98f7d0922438a7bec3f31ef929fe8bf84af14fd45fe29684af14dd45e61cc8799248a1d9ca03493f9456128c52f487b8f324914af895b0891f129449f448d891e123443d51778f324914ad884d927793c4e1f983f90b063c4c27891738dd203f4b534f1387e60fe4789515d8b4616949355157812a21ee43d9570a2ab134c26a96a6a28b0fcc8735073a36a14248394bed83162fb28a0cf4f1de2089478b513b873e537a89cc58f0b5544b685d8edd01a23f4a877c39724b9439616b87b4a0c744b487e90f3087643aa82dd06320b6141487750638a0614048315023a1ca408c269902ea1cb135c26a90e4a24b089489251358ace13d2896d12d21ea10fc874512d88a210e487645a98b0616a2892d0a504524642852d1d3044246ba836c43125c25b6234cc6470d3219b27fdc6ff0e813ece1cc92732ae13e8622f925e9f3f1a9c9c14f3f80ae4fb2794c63b2c4d3c46b8581329df338e433f8e369117185ca1448758e2218fc43a888a9d9f21a436995828a37146ca1b4e838e36147a723c6bb015a3e1472380ad1d1a3b3c0568e83015a08647bb4ecf896202b47418eaf044a3dd2757c05922fd3a0e35e8f789cfb17ec9234e478d7a1aec0568fb304623de2721c12f29f204d2720c3652e2138ee251865b2b0d37e61cf81b09b9303fc115821f212136be2ce92ef2e3935a61ce82dd07c920ce33f92dc900f12bc05b97de90070ebc97947ff872e1974ac347b5873a22a2026c04d0c3218f23d8c7f30ff218463cc924510364b8c9de45e9879253e22edc3c30eb9149e2c783c1039100b601685e903c912ee02b80352719013e30c84bb0016082410084bb009e00e439580451d06086c767404f8976002c30c842f0e52149c960804f240e47bc222920a8a4f12ec0158619085e18f410087290d8a149c01b85db2532184411087b48bb712ec293802b0c3210bc31e86c5006e1ca400582010f62176c30847b5a36e46ac21991a08f63186496045278c3210bc25d800b0e521ec440192c1100d12ee0158619085e18f4394852709761ffc36287b50e56200c403929910663abc8d04833889a460410b91b6900f47bc226920a900700ac30c863d0d8a08047a18f1b255e60ca3ffc7ff1e6e3d542228f4c8fff1ffc229844d23ed1ffe8fd844924251ed621784110f631ec47aa843723f51ec621984411e6d149e39484bb0a4e441c3a8c43321cd013e02791fb0862484a027c4170872013a308d1452295176e10782211e224572293c619085e10a487844bb885e00ac208440584da5922100c72b21b1013e8fb8433240d00ae02685f10be61cac30c87290ea200ac723986d089a10cc77c820f1d063d0c033820880571ca401587510be618646d7914a80571d442f885f30c3200ac89d820f167a45ca015c5270ffe197432d8751009a17c42f986390bb61cac39186190e5211142199189167a55843d891250a3a016c7f29403275a12ec7c68fdd20da013c8aa802b06760a3430884050f6a08023ffc5ed0be61cac30c8b3d22a51d46401804c8cfb49a430ad095214a084476a40318062079225dd13b22ae134c8a54401879207220fed135225a134c897404d8a4e12ec2f885ed0be618e42ed872b0e461ca44198df3009a10041aa8d68809b1c8c39586390be617b42f884bb0a4e37cc1c685db0e060d6c02691c723ce478c89b83b107d61bb432d8653039e53049be87f10ffe48ec3b2867d0ea1013629386190e461cac31c85f30bda17c425d8df30bb6) (ReplayFast.packedGroup 6 0x49143a787470e061ba439b8563096523fe34b8529298113de1db92dc87f312741fc88ff123d0fe624e83f307f2161c27b86e9072651e43a349118d2e1af424e85290cf2170c01280130baa1c040998a6912222804bbc894894d3041c534447d8c763ca49e7847ca98317442e5913b0d4123fe96e83b711fd471679b91c51e8552debe494f4a4cb04147b751f9875e61628e2c4351eb525be4b790f69efb0eb41ea4259872a09640d5494994ea5fec4a44a1da4e2070234bc5d10b96287434b4e2d86fa5b7a529c5872e052876789848f14ad27761d7838b24c9209603c847a891f20941e482ad104a0f242ca848f004a006cb474957871a4bc24a6d83124825542499c933119d24ee8e283f507e64374874843521e924ce29a8a1c904b24ec4998825091e27ec46d83c3055a294c29a89dc927714a449f4933926638b249bc38b100524ce41282d511730e3440148258a52255c2578825126e0b5424788b9004a006c87d91c7127624cc295855708ea16840af8ee5109e41940b898469267123c7be894c904b123c012801b07860ab40af88b9002624cc8fc80792c51123e412848ea2f30f0ca7f4e2d8a52297a4bac4af1c5920964128729079216542b785290b2e12e41fa83f30392063452f8a13095e25d4a99843508863cba786c3ab25e91ca63949596904b530452985290a56251452f84af13b914a629494c1104a294c29489451e1a14cc25589dd8b36210c91f95e313b93c36247856f142525d61fa83f323d23c34900452992ea45e4a72894522f2008400d80c10a5200940af88db296e3ef405b899d2b1e1cb44ee835720b15396294917929c9253645c894d0a6a441aa72c0250036057c4a288db14a614d4b1654c3ad1604143c754c18ab63df2200d2cf080152de529813f11b5277e1e389dea8db4bbc1e95429afea21129c6c57509ed44961e482aca14b44948524975904a27ec4a2938d05b60b744ce897525fa28aa9c6c021003603049c6899d018f0af4063538d8d22563c95c82a8a2f3009400d80210b2a56a41e492cf2e8520960108824a1c71cac36850d5894a28aa817c35903c20bacbb14a7f838229be05b899c938b1bfc2b395de904b16544e244dfae42209426f4a6b8c765572294c2ad07920fd4012801b07f2164438c815d0a5129a6379902e946712dc87b4a218ade123a4f8c4b721f12796811902893bf1a4415549cd879254fa4e4d0cb1daa110c86849c5ab520f2442e49b9871a52da3c3c3930f0e53224dbd26f035126b61c68046931f0f04a72492b86ca53a248cc3bb25b523de772821121651596257859e891f123c4fd856511eb3c4c52b456591ea15941e194ff06d20f8c1ce88f6920b1af405748f78b86004c17b81f3091a42840f088f68acb4e3447a83930aca123448c859f108a49143a386e930b62414af0891c92330fd41f9849d08f218ec257891c8acb170c47a82f7271a0da42ea83f307f21594380891914ea1bcc86a835113e1246647a83690b86004c17b938d03e617541fc83f30aca1c044c7985b072624ac48c86f314de38ec5194919a71a23d41fc83f30aca0e4c3a388a510362464ae08944931f440c8678307213524ae1de892b1232210c422923f247649140df95b529921414534492b877a0fd4495923f247606fcada895b82721c0c292492b9136532452748f5a3aa23d450948f9a20e439c26a903091eb279447a893f21f623d478984b691eb12342478f1307ea0fcc31d847f08f2438c035849d13f60da4c2d892b0dd21cfcb3b87030b3e210c422923b248a1d1c1b6875311f223d2495c39f073623ea47cc3692e2224ac47c48f591ea5dac4ad492b816e24aa47cc8f92ed626b2495c3b929fa569248ac39b06ca53c2247c915071a3c4c4ef89c5091e272471d89b8891f277c8ea89b71e262714247838d07ea0fcc31d8479093a0b3cafb98571006263c4e695a9125527ae42289e9a48a53224efc48f13af0d6c4c9c2cf07ad123e48a8f1323aa0fcc1fc87f3248a24342478a21138a1594a648a6a891f24343fc881b0fe6491424783f92cd21ba49ad89198b3a277c2cf4915891e123478983f313ae246448a89930fe61fe4922881b2cd21674374852d2bbe24424c9c38d1325277ec1c83f507e612748bc8a7e93af0fe4ad589e913be1ba408d89eb071a275c42749eb87e616742cf9023094a28ca4f4c2f713cb3c4c87149df871a59a445389d78ff6264e4c989d386aa5c724d7c2cf3021264e247838d091a3c4c8ea83f307f2274c4f488ff13ca15944ef852d13ae38ec16795f713d660449a6899313e256a4499448f871a12347be848f13e20ec443591d513a60fe41f988ff0aca277c3f887f328524914a6489ae891f3df41c6946d091e0d54b8e87f910365124524546d871a123478991d507e60fe451089190aca5974535971d0fe64914a6490e2891f0d541c683f507f25c743f887f9247e48ec40d94cd0b3e1c0c9ae8525027248842475449894a167aa14d23b247e0fd47be836711fe27c408d94cd2c721c0c499852502724882a10c70329994fe6a4089faa5230b5c948498d94924bdc4c64a418b16147a4c3c7010e8125be4b78a410cca261a4b7c65b0cba25ba839d07323494fb62c58520a71b4754509537d87825082985c3632631476e2e591daa5c70fcc9718433087e47f2971c3f507e6))))) (q (q (q (ReplayFast.packedGroup 6 0x476e1cf85852872476c0da5225839657ac5115203894a16828fac4c902b2148a8f1c5350b39476e2938e3d2b8947561c694b507a92a261c5809b151260f28e3c775299146ee1b3819ca31316342ed49b7871626dc1fc517f8f324914b9b494f81fa253a279c4f32abe13ba8bec1852cd60f4a8b5c2c93021435691f9220a12b16443ac509187623eb61c397448027163c99b801303913d962c294609e931e6492295b124c61d1a794c3b12b393c4e2c294ae89bf042c26f4f07827e4b9277ec58d0d393be603b8075004d3b4630485e1086a18c271ec08b0076004a3c5c1cb06ee06da36ec0612585139636e84e50e010cde06f9225035503b6076833705de1e2c0a6487fab6221fca034d8b8b164eda44ad4550abe2252311c62305360812009c01324912a3e009985494ff004cbff4a7580263bf2196c013065929be009984494d7004cb1145e78026179a532c0132cbd297e00993d28def004c37b4a5780264ed2529c0132efd293e00995fa9493004cb944a2b802659ba513c0132b19288e00995b89443004c9c04a19802652b2509c01329a1283600995ca9417004caa249fb80264aaa4f8c013255926f6009931a8bb3004c2ec40278026009a4d8c5910e321d624ccc9991db210cc76b4999889a110486d498d8072103a4a9c7fb127f0d3cb8e49339266554c65349338cca19746ca491f86ae5d6248ecbc71b165d1c71e49038c3a2cf2309c65d1885012602484410c2523ee7398d4d0cfe39c247acef91a6923c61d7838b03561e64b80895291d70d744a648cf8986152427748c7abee4904b12474f85aa12bc979448fa0b23b54246c16b204111f6007936487eb5e5c1f98edf042e42b21f9c23104323b42012c35b058a0f5a010c57524ad004e0098a21238e284a00dc2c92da1004e47a848d11f614ac8ea80210026240c247891f071a1d3c31d891d095e006a009c8fb0a5611f45298012803700841d888248027008447d848f118e0ec4012852b07ea006c00983f3071a01e423d849d104b0b3c979474f87ea0fcc23c849d30ad11f63a788fb0dfe11f23a7c6e9004223ec29591d5091e1d3c47888cf2cd2602445282d5103623ac2cf849d1e511d3e010838d2cd22294453881b0ff6008447d852b23aa0fd400d801307e6167c24e874f104a24ca3a7c49d091e47544c68a270e9e24fa4c6c3b107a60d744de496f895e0b54c0e48fb804223ec24788f112d30b3c2ce884f0ff657624adc9ad094a61424a4c38d124f1674486c84f0ff645fa47dc2cf11ef0ec44ab48db8b3a4bbc1fc48c791e214ec53a488fa78e21122e8c3870ba119d691f923b2442256ca6645d186ba0f4a2e1c38d269914a62c6875888fb293c29d88da87f30e2c8c4402193f63c4c52b848f004214a4789893f14ad008601085290ba2170c336867522190086010852914bd008601089490a523c4c1fc89f08043008416b847c8ceb2a3c32d8a488c2b0eec41945d59ff25e3c8dd45cb878235a2294c52929120082294c02105ba020c00d801300f2172c01082dd08fa4adc2e1836503e659f4294873501fe23fc11891508a53475453582bd133111f601083f90b960efcb49402180422432112c09b2a85009629591d5118d00867898a5708fa127495185d10b8619d42ea8f1314ae14a4112861508fa12741fc8013004202ac01289270b3e210c91f898d077a12cc31d813714fd00961cf80250026263c0998df88bab3c4c25b847c88e70ef4ad1422580361854009807908fa161c1cf8f1307ea0fcc112893b097211cc2b1847e88e71cc4239970284a323dc8504225873e161c94a926b0c2a174400d802129be09442ea839f0782164c7b295c70705088644788fb04420894106916a91f723ec10796ca928b18ec39f46158026170c0f8847d0b96006c10483690036004c30a90952122087493489692139185600d8013128a5a2430a896988ee01f24a2c20f0b96170c114822124d242b49f290a29277541404145d58b9617442ea85c3262e25147ec48c1877a592a3adc3c30eb519c6a3c90ee88fb3c4c52b847d118211f41fa801b00260fcc3388969240647d403e893b086e3d224b4c5d10b8619d249dca0d12d2004c01080ab1f5919c64b7847d07f21944363893b0ce125be32883f912de1b3423e91da92df11f42e585c30c7a004c2e181f12132006c23e807d141519c64b48a0d0cbe288a23ec5d10b8611f433889b112dd282e16d820714033d34108917c93633c4c86a8a56933b1dd43a449498cfe26724a2ca6f1289244625f810729a523fe111820d044a3c1a47dd159042646521fcc3f911e9237e16e9466918f286429d88ce87f343541fc48c19456127c509447d87ea006c00983f308f91d3e2ab8f288d2f0c4cc1843f9a1f61a5c2948a6507f2127433c981713f50fe61fc839b0d2e14a42e885cb29be1a821fcc6970d7a0fe43a793f887f30fe43a7c697093a14a433c981714c90fe634b849d0a5219e41fc88f10e9e1d541db88c68e9f23041c983f3115a22c4922881b29921d1c2cc88df0dd214ac8f184f487f31a5c35d83f90a564b8c34b86bb093a14a433c801b00261d3cb468a268e9f4b742cf836d1086211491d92450e9e1d1c381978087f312341fc88fb11fe26c21fcc6970d76127429485970cf20094009891107f204b447f8a0b0726166442188452476) (ReplayFast.packedGroup 6 0xab418e898906c225ea18ec9090676076c19588bf295a0ddc1d088bf03ae0ab41fc82c5129d077619588d683b71004195833b121222fc1a6838b0022008c2eb812f03b61ba418e8a4b075249ea0edc8bf03ba075c1988377055a076c45f45d7917e162c1c580190b06130c37f8d6122fe148c07e92b50fe626dc892971d13d91006195833b121222fc38c872703b70d341c585c50022008c0ed85d7082a04bc20083f9076226dc52585df09b2135c8fd45df945e45dc4bc43f9948a45dc4c441db869a076c0eb885707f22a2c4f6872505a20eac4c491d5306a0e84328952a87f30d341d885df07f228541d0831b0fe6491c9228a6d250625e242bc8c311da0eac2ef83a111751c9694182cb2fd1175e2e985cd0b8a175c2c188cf135612c453f432b86760cac0aa953886570cec45f836703ae155448481db065616bcb828725074209f613e86c304e91c96b8293f9013602744b6432b917e162c392892f079a0cac1bb83a112ba075c4a789e08e4b1c6489e45b1875e614a200c1dd03ae4e5219dc88b0b1a2424008802303ba075c45f840110ae1c943ae8703067616c41a6872728aa04bc19883a1125e0e2c45d88e730a6265449145b180460064445858d0802059c19d88bf0b6223f2473c95514f63c1c53648bb9176614c47348fd8022008ca2a812f2692235a19dc88b1212100442b8725079a22fc2d880230032059c93d83a112c622fc1d083670b9a17140ec85af03420674192874127ca42d482b90a3067623f2392c8bf06ee1c941b3832a8e4b0ddc45f858d0022008c0ee81d7295a1c94393833128aa04ba392c58d227916c62c6856d0b625f343924857917e215c1bb89610ada1c924b0c401268a2664011801902ce22fc008836712c1215e4458023003216342008167117e1d742d8885706ce004400c934512c301f40d04857911622fc2c6875d133216c6008802303ae15b42af812f0b611c96a568011004607740eb855f0e6655fa2d8c72d0e4a0cba200c88b080242741e4858d003e2172200c88b0792175c1e688bf0b8a17340ee8a6b1212174c008801f0cde029c4b180af0b8a004400c801f080237142b680b1295e16bc2d8849d20d2215c85b90bf1ef2124c4b6488b94e222fc4b0834d111652b41d0890903ae253c1b082c5117525760ec81db05622574ba782a6929f6024c0886e90fe6253c1974a7192c2222c1b088ec9117222c53049e19516614c538832a911724244b0834d079a22fc0eb832b07422784374832f01fa56c43cc87f330222a0c4458962950717342eb872093c30f3445f832b074217342eb980912c61c84445c2b1117e0e841bb856d0b8a07640ed97fd0e7e16bc9a2888b054d0cae0ee81d7065645cc1944961921227844b04a71874226224f0c8bf06ce15b42e685d70e42435c86788bf0032075c4bd8a830a024a94865497b87620e2c8e74961917e24244b083a1117e177c476897b1505177e1d885de92f727b40a1897b00da2fba4bdc1dd03ae03f408283310dfe29c24b0c90912f627841d8838b07a61fc491d945b151225824f0c9ed13121fbe1d587ef2a69177e1c581dd03ae292c2ef89b692f724244f0897b25170eac54451cf949652144db509d8b1a548a771c86f0d0d0cf619e91128aa315442d748fd8022007c05388fd2a5e2582534c2eb2515292eb6d83d2942b0e2cb4b9694940b021cb7994f4925f0ebc1d5892e9357162c2a485a6932b55443f987992d2a292a4c1c53b0b39258ea818a05059a258a4aec98312ba265416589aa930728544b182c11305285615a82b91409175609e9064850f19e42ea8287050a3fa2507c7550d4e167a4dfc2191de526ce1ce83829197104427843d19146229c3e387fb2dfe0dc41e848bfa13a4d142e280112a6626642af8413004604cc2eb8701003201ec0eb88cb136601bc9a988be9367075c76b8eb126a23b8c26c89be9197004401181330b8a175c38088cb136629a450a4999802200649a2807b0ba617342e285d70b5e534453f8a0f1332473aa9cc58f0032007c95e951383920f14061513d8ba6173489e509d8b9a171484e863d0ad2544a200c0190046163c200509daa66004400c8079213944f63ae913d0eb142760ec81d701fd37261b4839f127503fe6e480ff215a084484e55338ada544e2d795058b9a17140ec81d7214242cc109820d0422442486393e51dc9540e16482d5130553c6af28b14a9d3190c12254e58b06130cac08d60a9a749143cc83932e565c9489b54d18b9a006425892c0a4b31c347b551058762441289ec3c70d354416a6492590ba1419e2c1855f0b4d416e82d90eb220a142482f44e789ce419c89e54c18f7a55b2a5ac5912e7d52b6008802303ba075c19583290dfe04baa55d2c10a494fe60ec81d71eea3ddc1078f7a8197032c77253d382ea3b727b5c2eb2ecd3a9e1a794aa8ec31a443b04a87950e60acc138ea701ae3daa9e3c4af19dd41ee59a84a31645410e8218ec520f605dc80c5043a78e3adc0b89042a78f05b40b58f20a76f12bc63b53b5a3ce3cb29c0c2ab2dda28aa9b2c015001602a298dd56f037d4c5e4e292cb2c554bbe04e9834a5cb515438052e3875e0afc51c96a0a55b0f1499b52ab8a6612ac2d052a3894a200a935c13f0a6a099a934c66523a9004e1e28012965302dc5945263856a2272924c56d1e25)) (q (ReplayFast.packedGroup 6 0x4d74290871b2629238ea58849525c216bc480849d11c553064488495142e52c41fb92e1121d224653194c1149a52eca6c85850b2e5184528852f0a622242a6cc585092a24e42979461129553461fb8938a9770fc41f787eb0f2e52eaa60d4b1220d52eea46890a8a17473c28543f78942238a07bc3c904e203dcb0e83f6a963157c2a9849507d60fb48788a7121cd52b61f883ef2a36600a03fc03900fd205e1f583ef102d29c6538840ea88b0b5451d4817871a196ca224495902e19dc24e84951452238c485856925c152162c283a5256600440da54838ad252baa36c6510d8d5116a5895e0902f205c4a1489d857e22729fcd1cf105214329f2d2f70cca4f46451881909314ece3cc964c892b125433b4a078b1e16142d6481d8aba16aa24ac4b1093a205c1f583ef13f228a452e89430cb63a7424a890b103a02743d0940691c70fac1f788e32919205e1f583f107de19dc24e84b12766298c1de8a29140e1fac2b9838d0fe2205c3d683d52eb6125a9d9ca290cee12c424e856907d60fbc52e865b092a20743d0964d275f3c4c485451387e20fb43868512a4f30fc41f785730f5a06fa3bbc7a70eee49e29cac129248d4e1658a81bf075e28229a8c2d52507196c8ea4891875e0fc41f787e7112222b43d2978d299922461c683f107de1f9c448927ca4f70afc51d4a0787d60fc41f787eb102e125424b865b012a281ca1e927aa4fb0ebc2dc85b5115a1e943f995b5037e4e14aa8527b87e20fbc2b987a114525934485527987e20fb409f850ca4e312742d7525d8b26523a927cd51016e31da921c6e9307d48961d8823f0712530290fd21f23fa10dc907521f889e110c8f74a6194c22d2a8fad44923cf4a5c44551dba8de49547b551cf87de0fc43f351878732561a8bfd4c9114a206c4c15173a192434421a90caa2a70e34afa9668a27b0afc9795139813e08fc15b96c312b944be1c488baa23f3c6c10d91629b0f00bc6c34ef19de23c8c108912e9de3083c10d8ef0825b009c096813301465f0286bc0412e6542fe17594d8a14b0df493e4a0f8ff2206c3f8923b0762283c8ea50a391ea443a836c70d1e5141ae2b691389123151441a8890a0d312bca9d4d859b0a41a454e810b163d41a60818107177d36165c78af3020a36127edc0552f61186630c802b27c938f636993d08023004471e4ef980223be2009c01100253cfe00892249d3b00448ed4a8f80222a3a4b0c01112c129be0088a6e94bf004452f46f780221bda52bc01114ad294e0088a52949f00445274a4980222922515c0111455289e0088a26944700445114a2180222882509c011142528360088a0c9417004450549fb802227ea4f8c01113e128660088a188bb300442ec40278022009a106ce9d042e088c7ed401180220832783c4b10b5d3c061c388ba94b71c64b024a018d7e09da4b8ca012131235e97d9241243d1c961c388d68d830d6cadd466fa76606c22e9d109042642ca2e2c20f230d0f761dd872483b304f41ab96b283af129445d401f895e1ffa00cd4792991004600f81d721420764859801100320944a82821321f6442436093d720d64434878906d21cd0f6e29692f08677163c84e885c803f007c52d41db81363e22011c65b0762475200fc33b003e076cb0584af2a0a43ea00fc3db074a007c011927a87b70b9c19dc33b073a0f742e985c50cde07640eb91530cba25c219dd27b07b60cec0eb820121b1032e7ec80cb1f11362e9f0804109e92e9e94c911e968b529c9d1875895171b3c32386d09507079c2f34a7fa4ba07222ffc5ff28ed220e433888294f700e402d845f00f929d6015972294e3002c961449b8cca126a536c08d07ed013e39d804f0e8129ae16c927882c7003c005816285970e5c165961294c353245ab431d863a51ba522c3b12ea528be1d785d093ef429484c49ed87164bc24f0d52d282e27924ecc0d5302126ae1c687a5247e49143f888432f120f54357859e93370e2c3f887f3247e1e64910816f035123ae1c388ea931f0e6c4c749998882479a4cac0591081262601a8f3e8a9315246c548cf8b2647d23b0c3c70ec117ae2c188ce806317ac018402d861600b22f9c5f32e61096e1d9924e84ab096c12a42fb872a0bea4bdc3b3275d03deaf580f692f30ae4b3d434b87660d2a4b6c3912e49258eb0e8ba692c30e8c53a495d872e574a4aac5952fed253ea34980e92830d9ca414937875e006a497c7f10ba1248e1e182ac921359d4a9348fdac564f844e248eda8da16722e6d6110fe503261e38382803f1a8c47681bb03b242cc14085d30b9a006400f869b0192443c1468fd891db1a8c14085d30b9a1a6c887867f128202bc53040238046266a100c20f2141008e0ec90b303ae428401191130426083c100910880470f140eb90a103b242cc00c80230e06276419e834320ca05740c582111dc908360eb90a103b242cc10690c691cf0bacbcd48d7875e5dc4af148c387160ebc49b83d5019e490a45fc0b71fb122ee1d892f291170e44ac844cb8996511242bd4bb291920ce35b86c305511c9625788328bbf5a8405b92708baf0d0c7e341db83b627da200cf0104263cf21fcc52d04cd0cee0ec90b286571bc437685ba863b1e6442291e283f71fec15883d683bb07e40fd8b4483b70cec2a9890903ba22fc0ed832b295a0e841bb833b03ae) (q (ReplayFast.packedGroup 6 0x3f427087eb103d0006416852d0a72126c003852b07d6205c0a6800101fa046c2d989c3136a271c38c863b21ce13b439b45b387d60fc437994c9261a1382000c82d0936001c40b838d0a7200043f0889a83cb16cc2fd81e5082a1b6c01f81b103660ddc2ba875c8b670fac87341e58bf610549d287008003133400085b50b660fb497b874729921ba426b9023204a505c80e81e508c2217c318902b08ba4b520a6c38d099a14ac0a6874729921ba426b89cb02360d9c4f0414d800e0fac1f888a11146208c40c814d13160e9444994ef036224944e5489387d60fbc04a8497894a125a0a6d63b000f291c4798a310a5a28dc47989290a5a16e42da89cd0e32444c387889327260e340b4893d0007001c00183f107de0ebc3f592790fe2053419f83d292531394523892313e913962729179150a14b453948f3ab8627d41ec8385023a14ac1f883ef11e60ebc93c87eb02721fc4bf7819c91e7549c95883eb148e24f46e2932b007e439a24dc82d0936294429a852d11e64c3c12789f491e7294449485330a5624e495895c307b2549c1c280951c7623cc4b2898512ce129431d9856927329442968a4c925314d446c492581fa1bcc27045b7894a615a272ca030a5a27fa127c38d07621d3c1f885b50b6616dc1f787eb0fce1fc4421889b115a6044afb94490e921d541648687049e4e0a24dc4e507e20fbc24d83d90a9e0e1437494b90e8d126e272882d0a56293424d81552a7e55041bb83a9078a28a449280610186022c0db857726ba1c0c3a988ad248a24a2498c34f22a524961f883ef0a4a1c0ca3187529123022c0cd92670066009a24dc53902d214ac498811b05e253bc04a889106c606740d1813902ae00cc01380a309360ef493c449b87d649f449284a50935224692b85750aee0bc44dd8891127126ee3a683f107de0ef43f388ad0f4a1d4c381852302724e12448d4ef012a046c448836701463be40d149318fc2226c494d4c913751396416852b11b214fc29d8a4d09ca0ef493c813d13b5139627283b7126202444e844e589ca28444a144e587e20fbca8d9469125202444da85d113e502462c994690986161c0488d61036a13c40d986fb06ee102427281c9011a282a048c5930986045c09389350122282c013842124b924d62c984c30b0e071c3c593a1141524a649485d11269205e2518816a2bb0b74bbc4a2982aa156c08d91ba942f4bdc15a979c9423164c285468d8d1a26c24f8c3eb07de4f44bc4497386d2243e2b7894491e70fac1f793e491230fac1f7892527ca24f224cc3eb07de259424c89f4905f0f1451581c4905b1164406c3f107de4f5224cc6650931144e523945b13a914462ca850a8a1b27c49c4450b873e0f0479f44dd931e09aa24ad59707da09c421690f088b3295403fc45914c601fc8c483c309ba125439694e0892b125448544dda75e1256448845909ba1254285920b029627ba285c07f105e462224ac07f0a1a12542978531144a2334a8889b52fa2274226ec45900fe143424a850b144a24e497684dd0a5614c42d788cd29021af425a450b8a1a14bc4a184dd88b2298c03f850d07da149c09c83eb07e2462438185111052208426e810502162364a8889ba88b301fc286889108b2144c297920b0a1604e438685271261144e8e7882900fe125449c85270272144c4e844599122473c3d2849508b2578c4e84459877a224428691cf0f4a568c3f0881f101a20b403f83eb07e20fb42978459241613740358139029603f44628369033120b624a882d142120be381850a905b128451447e187e20fbc3f5450d8a1a2934a358a628a170fc41f6850a8eef168c2c29341287a4bb453684e28a1b01fc3bb850d0b1e3a74a2a890e8a1b22443bb849507e20fb43f08939128e23cca3495c3125222dc498853702860edc92c882d0a191f863f0882f2b862932417c77712151f861de88910eee12541f883ed11b229344858a11027e14dc2869469105e26ec4ed87e124b122469fc8a508eef1ddc03f83690ada224424a8973077a0fc41f787e70fd222b4452972d0ea525ce1f883ef1272013c37489729123163c3bb94d728aa12748ae8a308eef01fc9fc849527f6299c50b88dd11221ddc4a385270272482a3bbc3bd0eee568a9fdd4550b1e250c9fc83f107de1f9c3d283bd11b2568c52853f98aa64fe203fc07f13f14fe62c5928524e228a4485915d87d60fbc8ae53c5a78a56c2987ca312b86234293ec93d2b822342905c3f107da4fe28bec06f22f925566e2942d12a925ce3f596fa80ff01fc51449138a0a56d2471c425258616f4005841087ef10442f5407f892a0fdc03f94b11e252246448853d0a6e299a448c8dd0a5e2382440c769283261721fbca1107ee242a03fc891099a52c424a88e312e6298c4408939116e5344479891300fd220646c838d07de0fc43f488a50e8e0ec43f387a50ff216e42d995a30ba249f444086f492e72244a5d92b107e20fbc3f488a525ee25ca489c8e31122298c46c8537071a244c35c894b123e278a489c94313760d74a5648e38b1e22442c194b10b55004e1d292b3014606d4052801291232244a58849507d60fb48fd920b081e103400593fa916b1bcc987407f87d60fb40378edd21be01fc875489191225304471852f0a7a163ca58849525c216ac2bb83f7116a244caa081551203) (ReplayFast.packedGroup 6 0x214c643429596620d0490d87ad18e633ac6a6839f272e0ac4b5080b7077208fc3d487850f9a0a5433c92e70aea4a5404a96ac8f5b486c6398ceb1a9a5a843d287992a6a2f5a1a0cb3111a20d0416e87ad1abe33f497e8e5e8f5b234416e8161103e41943d2813d248a32fc97b8dd08683234442f88d1118220b43d6834091a32afc60c806d1dca5e4c61f48c191820b7446488d1154a2b9c5a08ad52d7a54d2468c8c105ba232415888d11abe2fac67e80b700da496a468c161103e41943d2813d0f322e94a9a8cbe919b2e0ca378d0c91932d6460193f70d09230659888c1118a357c5f596a10f4a1e64a3794671b5923161de9467218e5c040b09065027a2e94a378d6e9183306415e90c6917b007c67548b7a47e4bec6f548a395ce201c59f48a19abe201c743485f91422b9c5a080b7078603145838bc310bd22866a68161016e03146ed813d057a3efa42fc2bd2a910fb616b8c8510be211492288a107260fb461648a1abc231a2449cae724da2cfa42fd1430b3d214e60c83dd190920b616e881f247e1eac42188b12892167ca7a849d095619e4367863b1c51207eb128819a5f6346a40bc06d057a214a408cc03003e32123d6c39f069a0f840b083a90f5a2afc56a8ae7160e08fc1cb82b72c4a02dc4bd47ad8f5a203483b8175027a5594a9b47ad98321eb461f907702ea0cfcc24434182c2204455f8ad515ce2c1c05b8397047e0adca3988c1068241da408c161101a465c83b83652ace218c61f8cbf1ade02dc03681e11ff23c6c7ed912a901b0af41638c988f5b300c15b8c188f1b45c4a0f91368eef53dc1018063229103cea2e943d0b0a1634976918927323c4c536877701e616023b3d23b2cc11d361e292ad0392053c515470f8dd259a2371d5cf29de022c52b46db83f20d5415d915885db0bb497d46a786ce5b12313c3b1058248cca5e45cd8b0a41aa2dcc2c1075a4bca2dac399230e22ec2d9c6a9302d144e12383c70d220b64ac792892b121b8c3138a1314d514460628fd889cb0ef491f923b2dc61f8a266c9450c761b4444f86cf0c3e284a0f6c1ed284a362a12cc79711360964ab8449b80020ef41c383d50fe248ec3aa87530c1a26948ea8a0f0dda1bc49ce4495af8a424a248ca0f30211166a1495be87e30b5c1f6c3652631093e31283ec83eb131c2ec4001849e298c24a894308b220340fa800087df04e4a5a400180020e6400083ef07e21fa44529571000211641f783f10ae61e840d591cf108a167c248849b13ea13341da89d4899b00041f783f10ae61e840d4852b24f204e40b788d106d2067224dc3ef07e211648e788450ae61fec3d68006893317ec20641f581fa07d222fd6b70ea5093e127849902d2116400083f107de1f9c422859f0fd2229422f87a1115a1d3424d81ab0ece133493e8513146d133600083ef07e2116424d824f09320da422f87a1035203f43f393d50a561e94a78449b8732000224cc8d90932000422c845f0f420db40d583b707e20fbc3f388450b3e1fa4452876713a9126624c849b07e20fbc22c80010fce22b43aa88450b3e1fa44528a3f0d4e55c224cc3f107de00043f388ad0ea61c0c3f488a50931126e1f883ef00021f9c45687530e061fa4452849b0933533c24c449b88b20fc41f787e7108a56fc52e449988b200041f883ef27aa14fc22f87a128de093c295873b0e6e0d9431d89b4849f27e41278458892f1ba44a8445f87e20fbc2b943eda54a10b4030922887d70d9c37f8b85262d0b2e38d87150bb107d600083f107de4f120f2c3ad24f506be0d78127126a0044511806124b907362c98a0b039901fe2e685d0800301fc0008a5481231c0c2ed40018002242a001c3d906ee54fa000c82d09360004048800303ca14ec29a8a731246299a0f2c8ef11ba248c29688e0800702442dc85b503ca23bc46488dd071a14b44708719224a22dc889870f0f1a000a0f2c53b0a6a29cc4ff8a670e320794acb894683cb0fc41f783af0fd649e43f8814d82ea600a048d4690a5602440f2853f0a6a053453189231296473c4f187a525f50796477892311c209ac8e788b7118a1e94af1414d8a220792048c52b07d60fc41f7814d03ea23bc46485950792024479f88e1074a14cc45e88cd059623a432e952083eb51a429583eb0a7e14d40f2859507923cfc1d280911406286c4e1897d06ba07d453e82cb944e101c87341f58cba0b2a048c59501221c6426189550a3d0796512809115090536a3483f107de05344ac88ef1412272c1d787eb125d0536a34814d07e20fbc0fa87eb239e1fc43d281e511c2578c46241f5916e14d44a541e58a6a280c51789c2829b52d409c89f912860ebc93c4007871a0ebc2cf83d501aa0702000c001105a126c00394691499001e00383eb029a1ba40fa8a7321ce13b40f241f587d60fbc95895c32a4e02540fa88a31032125a0fad66929b625920a6c0070a560fc41f7814d2562570c08e952709ea02540fa83ed102212621f6c9f10cca4d4c4af414d87d60fb44e090e721e2505c9a9876908be4a641284001905a126c00385390002053426685b3141228944e5985b072638ec54644cd899a046c811941706ce0cba0a6c82d0936133400084e50a56053436d47e1807e4c9236dc5b3141257041b48959033a04e44f783b524f116ce8bc89f8829b1ba41f583f107de)))) (q (q (ReplayFast.packedGroup 6 0x1ace379930486df196c25382c325d21acc1b7836d249523be15b823f12b923a6037977c91c315a4a51480ba44e501a14ac29518e60584405906491bb49b46a648d982e64192449c0b71a9920367438e5f094e3a1c6af82c30bbd18966438c8518d25d0460c440788f218949d8432ba8321da444b429582763a74705413b9cde2cc4195813b052a20344498225080d2346afb98111abd233600084a51a86397c51a83ad2bee60248ea87f10bca48ec3aa87530d061a047cf86d32469101e20382cf071a22ecad48e72880f0e3420382cf118b22ec7394407859e35341d695f7134a1fe4374881b0b42289c295853b0a7e399cacb8e3314ea101caa784f491830eac68d4893901a21ce73882d51c96196c8ea83ab1bb5205e16a849090230eb46af480d8276382a305c2d9048e0e941e2860f2c5e182c50696a927011ed6164912e86570cac5984771908a213cb959846865704ec19591431c16167c42787fb118916d625785b48c9b387c69583dd1c390cae598813b052a0cac32686d787921654af582712a465ef442e464d97ae382c7398253059e181eb1e83990762602447b88bb30225a148ea8a3b0a761fc40bd85e524765bbc7cf8ecf29990cae1958bd72b5233ac705922d1a990cae1958ceb1c1639cc1a3c3b115110cae5d98b712c762f3209dc13b1cdd078e03682d31e3505060f18bd682772cc414a813b02820cac1cf828f228612dc0368eda8657450c19582d7073a2f5c45498288657204467d8b712e32338a0a0c13b052a0504188c2db2ef10906a9a964d19c505061128a7705b6167c422879917ae54eca3787b5195904ee14a81410275078e73895db19d5050626e8b31015e16542ed92f903c605044c78bd72bb60f04abe864d19d60e7411dc8772f7e5da417a41418b2a176c3818d5d1bd2263c0a08dab0f2e0bac1a987d92915078e0f18225894a392a0f1cd4d0782213405781e30b2a176c5eb823b073a089211dc703044a0b74a83834d1b3621cc6ed42259b36376c8178cea83c70d9442991b50d7a08ec0f182251931078e0f18dda84772e0c5d281e386b25f9a09dc295166208ec09d914303c6357c7438dad1cbe0b0c1c988fb28f5078e0f18d5d1a1a350c11cc3931c75078e30a8e70828336aca378be882771b5c1ce823b07820b748ae83e1069a04ec0a0849d094a2f346a183bb03c618ec36886cf0ca219e49f5957083c7020403682bd1e3505062cf88450f3223342cf88450f320504b268817174905063cc8bd728de364209dc0011502357c5f58dad1bd60e64a37810300da0af41d981f905d61e5c3ce879b17de5d8c3f187d90f6e1f5c0a0813b03c60904121834704720c443b8860706551b5e11d86d7073e5f148508ceb03c2366a36bc23b1ce620342528bd70732338ca9a86490d0a026ca9e87970f3a179432b853b0f8e350c180c00124760adc1dd823f0fc61d543a9825d03aa1b5c34183012c0520362cf88450f322f5ca9a946f195908ee1e0823b095e20344298e70901b08ec2578e71047612ac252849d06ca13144068b83193234e4324863b2a7a1ba42958740901b203473983bb19c654d4324953d0f2e1ba4295923b08bd20365f58bc116e20eec31d8397101a260c2ce8bdf0a563fea406c843108a48ec92287550e9219e4a36423b86ca131411d428b8a76168211dc36507360f045eb828b10a6167c4218845109248ec3cc924528ae1edca0395b12ae20e0404a80fd0ca2575413d81df0562224c4068d5f1a3601b427b83590d4a08ea406d4bd101a37aa449cd5d1bd220361ac81f900da08d2145c36507360e6440688932a76167c64c88451092206c1dd806d28ae1e1496e80e505d20a2c1ba489399fa0896112953490e70baca3792552915214e16e91b4852b39bc14a885310e631cc44983af071a1d3c4608e7091930d5caf348c196621a441d788c105b258cc05881c1247e1fc4462c9ad1bb5230667582c911ae376a45ec3ab187d21ce6398893075e0e343a788731d0e2cfc48f8de890e72cc414a885318e6224c43982d91ce6094c1d7838d0e9e228c24e84a5116e260c45e80b101aa3f44b1b98110fe248fc91d8995140922f61d7808728e61e9491f87ab248a1fc445896692f121744a7a86d30bca220e9c188830de921ce73983af071a1d3c140891f114622dc2ce8ceb059245ac8ea89a50fe2195c91f923b162a5334a7a860d0d0e21cc71e48b79086213c91f87fb13b2021a451c2cf1171224e14a8e0a90bf00041cb83bd0b3e4b74421884524764914ada983f0e921b4c30685e50cae4e6a429cc731c160e349718d4c905b34ac4038e1c8f5b0e3497143ed91e2230c06680db2fc10a56737829507da0a9ca2f88bd1ce10fb61f682950f5a20b459f8b41095e007cacf8ad4905b0a54a2f829507da1eb473884af003e167c421923f25f632fa40fc4af2b3d204600f8be922ee39723d6c7ad1682204489d8aa490230ef416d829715aa54d4b8090c68f5b44eca2f87ad19fa2faca9a88b70f2d1eb616d88c487db0fb414a42a7877e1a4416d984f272e0dec4ef9647054d0fb63d683ed1021206645488448f5b517c89d88c8852b0a543d6881f114620644038e7090333574257859f108648fc40c481f98320f0c61f81f9178642ca3d6c3411142224c3d68d5d095e167c421923f103d1eb69368e708683) (q (ReplayFast.packedGroup 6 0x1e64250806b247e1fcc6398e33079e06f431d834d0272120c5c284ed033d1586449849d10160274725433b87920cec0068dc5016202bcade856d268a289c2d7840f0c6e127435e90b7101642ec85e809d089638a212dc0f503b2096c5eb43e98ac216a212dc5cd018a224c7ec41dd84b61a7447d81dc84b7096c07a81d90bbe39c4460856d0b1a51541c683d50ebe441c4d289430fe6394c3cc83e88bbf387412d8bb32e32380212dc25b01ea07642ef82e311d1177e2b695150bbe1614917809511a21fdc3c288730c4a203446389a1052a350a439c585245e025450c932102a6127488a92bc8bbf34ac70e8d7b1c3e380433f97c284b703d492481d8844b129c2ef40f5844a0f3407a42259cde08944428e0a844b382c12d8947071a0f543fc881b044a167a12dc25b2b5221cc7054885871a272a371ca132b1229aa12dce6f1c1607644e8838d04b60894462425b8dc60e341e488c107aa22143f887cb0fb24afc6a68d9b1bb60d3c12d46e38dc62332408c3b11021233646887f91036094c466859e8dc70e341388dc511820f543f987990dc62f5ca468e4a8dc74ac43718d4d1b36399cbcf8dda93ab0e94bdd49d1871a242c1ea87f1247e31ccb508d4c939731cc9518e4a910b22145eb46838d061a044e3c8672705212e99f884a8c9b193417a49c386d2131241bd281299103d60ec80f51c1620dc4e0c2db290126ee1ce89b586d25c424cac2d7261520de0ec89852a0205023e8c7d1106d262e3b78836930b0da493f497d8b3e20ac97b497b8f3248e24b3c6e930b52596c2d89258dd2192246ec20f21651ee627287b910251d6e0fc8293069619e4381875a9127224c63948a1ac425a82120c1d906d261ca07ac1d901ea382c1b488a111ba24944b28d5b1cb62f9c67c82412d3e23ba4b2c34118e6224c11285df10162e0a492c39d05ba0f94a83837d124a356c72d8be719063a144aed6bd2c9924964928d43179a31a4b5087a5232e515cb958d90924b51244218845247e1e64b268b832d422d6246ec3692b860e7ca7f948106fa0b74ad797c511ba356c72d8da919f239ec379966291bb436485088dd094a338c0f08d9091bb43ec3628229221122861b485cb098a1a6e0568f8906830d0404f809d16e10d06671809b179903d673881d9068203d2326c5c90b9e1a6cb02434183b2193449288a111ba0d0249ac11b03390d061a08c8291433a144508c86924b45e4b0589351252201c49249359706201c5ac464d926a1934339882d146524d625795dc905b196c32e8ce28c9b07641b4929a81eb386c6958e01105a5424b8c864d189e33345d983c90b2a0e9495881cb0392384c6dd80b10dc60ecc1b78d7b0cf20e4ca6482eb2c0a229c07a967f0fd907660ec8b30852b0ebc9a8838d23aa26941ea86610caa1fc491d94cd29ea1834369887083b30764497829490e31a1c4388812910b2a2467546f58bca0f7e37a88851029076614a83df0276076449a895d12bf0b64b2d495d92b20b3c4aa495987620ebc64348398e2220e440a4935a13a24d24aac38d07aa1fcc9228e712bc2392a49ac58d126922f61d788bc926b39c43af8e4a87bf076414a813b126a004c16782d9213a2f5cb1e83df128f0ec41d58dea87bf0e3451d83d51b220f7c3f94935827607640098295128e0b3c011c023126a0ec44a5ca3b1c95004e2c28012928f24f416a8e5d1bd20d5c1d592ef17d2161450394830969250e5e6875f17d124f64f390c680472f345f4802317d523a634e88fb2181219e433881283bb0b9486041d982760a5447481d8800300040ee487f800221fa3b5c0010ed5002600080088ec700043b1400580020012409c001102520de0008836910f000444345bb800216ea40ac00110291d9600087648edf00043b748e991d224be725963b19d523a64748e4b291a1e643f98d4d071a0eb415f83cf06ae376a470c4b111c123a647480c5125e30644498fd8925f57dc3f8923f125d23a672588c1071a23a45c18585074a4b849a281b50a56346c69c80fd06ae45f2474c2bf2bee1fdc3c28bd725664d1404a88e91c65076614a83cd02760764171976f1ce1242e1d783ad183123061d688c083b3076448597191c95242e72e81e51ab907661c6890b03b20b5449e858d11f651ec4a141d9871a32146ae83b9016e0afc0ec8dde927b0e3416a893d11a21fcc92295e11287350c72f88c718d124f63af8d431ba231a41d6887b027a2ca23afc2d5071a196ca3d91d50cf20ea43af490b97ae163c2c283a5036e59d41e488fb1ce20e3416a947b1c950a5614a8b3091e702742ef4295852a382c725890b02762f5cb26809d0f2e23cc91f8c7325f6376a497cc73112635346ed83b92bd123ce2c783c1131e35a4a2a80ad026223cc7b7490b97ae04ec497890b124a24f449a91890e06250c72e8dd12bb60ed409e91db19c60fc46c84943ae3239c249ec00107320a5c1de82410f2e1e84915923f2476229c97d95b529ea4ef4ab8860d0c7e179436987111112221c0e981d506e924be5eb813b125224bc49c890b124924e6b12926d0f4a4ecc72e492f97ae24bc09d49359d0e5c6472f492f9252242c49280b7125e462419980c51f8604f46f497191ba124be406809d1cbd242e2c7890a92533574b8c8d42924b3214b8c8c689217263ca2a8131206223ce08181051b45) (ReplayFast.packedGroup 6 0x2c8a415c37300fe242c4158b14921748fc4218885a89237f2415cb11027a36da1b9c373110a20ac444c4a51ca120ae1d283d90b3e21149228da109375324736437380fe0dcc1d2888504a620ac1ec88c702d213ec3dc8d8d077a222406a89a509361bcc5164889810e51cc3d287ab248a22c4b349789299253d436986f10c7e3e7c516860d10cd1ee6c0b87b90b3d20ae0b484fb101b1294a2498170f735f84388c843108a213c05a92450ff648ecada923f244259a4bc498030da6179442a800486e701fc44283a507b2094c1b9808701665a846fe83bd094a512496e8843108a48ec92295b50c1a35e41c994c90e8e1d244fe8db90de21bb432a87b886e71e9491f92451086512419ecdff299235da0d7c4a5164501fe1b9807f18f206bc40b81af06e601fc63c83a50e2251a42a6833d18ca0ec42529449108a213c92287fb0ba230c438f98572f120b64b9a471189f60cf41d8871118ce0e3429d88ed06ae30e2388c33d2892213c3fd8711135a30f2388c4a5302e5124421923b299a183442787fb108a49144d697892cd2198432a86eb0e22222449688868e3f213c3fd97e530210cf61d88ab9094a0e3441241af86e6312c03fc59700fe1a8c257961a80ff242c03f81af067a1c7cae78da71b2e2bec6ba853b12b51c7e0ac8b370e3e14ec736471f9aa657dc3fc881b2406394219ec1af0b260e9417b871f078a091c0ac81cb014a06c4020827512520e0c14c8ddf29d60dac19e471f8e3e37844068e6c8e3f2bb459d8b0d057e5e7a03fc90b035e0e9427d882b014a573c0d8804100fe1c7c4948d9e80ff0e94129807f1252377c1a7894b86d64362415c82b12151c7e4a5871f1a16075c6c7471f876214ec4c18f2925b62114427860d248a1fecafb871f1a0d252e57a81d715b5250e1c688ba905706bc0ac882b12861fe440d8947a89239224a1c9432bee26b468c4943abee2b92415c15910562c8c4c1884f0ff657dc41cc9ad1a291c7e1c687470e9226b437786eb0caa264441c4683909e1fec4d7407f870e0ec438f8947145a373c6a08b25069e24c403f96ef0de21bb4341471f870e0ec438f89430e3a2c024a3c38707621294a2488bb109e0afc3fd85d115c9250e1ae853b11d924a612382d904e9242e4858928927301ec9838055038d24a60d78d79162238246fe853b1252155c883492f86fe57ac4de492991f6165c4a784b321ba0fec6f941598b260f140e581c902b228aa485c1af11e323c447dc4a51bf923c62cf8845248a53247044761875631122acc5591c7d0dce1d283d9110a0dcc3b08c55190230cc379893118891d8644287611846309c415c38d076212944124761874a0f643b082cf105523a62528c6483af0e3415f81d690570ec41c992f3301212943798c668ec33134624871fa99220aca244373910a0e941ec953f04d220441d483730e060e3438f82cf07aa1fc491d94cd1b411c7e1c6835b059e0f4c3c387f124765334736471d869e1bcc8a946e385b2091c2c883c70d221d8438e871f0dc52346348937a919f054401348cd88da13ba462c5570c7607448db921d04324602461c151021e0672442d5cf110922f62ac88bc918326f41c148bd804e3be4a8e488582360bc4a7780a3004e055c439c55b237506be1d285870a9a48bc0d781b4905b028c0498579245d20361a98a688e2b028c4b0437390221c544ea8a290ab655040aa8003074a164c406963903420dcc0878027011648bc2bb852127ae1d049ff87010bea4c9a408c55b13aa55040aa90c5119e4d740308577004e022c917480d945235e4001954129ee156c0aa880d0e4e43149ae80610aee4cb4917480d9b6e349c70481f90de6462a3bec77d2d410cfe19f87a28ebf005c00581328e2700d4788465fa6ea0aa217fc7c3070e0eb411f82ff2ef5189605280268bbf1c4c5274263813e197c131456180da0d7c0c141d9870e254a011c56103b253f40114513848e0f1c28983828ac3158401145a98bca271a2b0c2cf1c15106eb26840ba52e5122134c3c5048e0e944ea8341105e28ac52b826903950d060a7810f14fd06ae2b6928482830e440d540f5918623c2011c1d9004603d44e081408677170420d425b8072068a120c73b009e01343a041a5a6ca4c720a0c02301ea096c0d281d906d249fc0a040f584b6069407a81d9004615b4a6b83692902090416e86bd0d8a02b41a092ed0e821cfc44f833b018a224c7b1433b8b1e263c39085bd25c9090601180f503b2535c24e825b04820cec2058d5d190a24e4743440b8732102c2b0926d1251158660c94c518d1102e6af8e5f11e6321a19dc24103b252040d283c30b1a4bb4a88949928aa55d41ce80ad068219cc19d8f631f0e02dc4168d5c867731a463d8c2d2856300a12dc1d90046096c1df94ff17ad0776ad695772a19008e0ec80f503ba0cec705840b034a251c0118a3b15124ccc671440b8502102c2d48561266624ba2d4c5cd17ad15867438a791cba0a54642440b8d462f5c205895912a9102e2c783c5039602ec0e48a57071a54540098119105a225c04a8e4b1b36376c67595e1069e0f4219dd09d0676382c45e895486770f1ca1795190d262884015856d213a2a3c127947d081601dc23f41dd81ea07640ee8e0b04b60cec408894a86770cec449856d12161584725838d013a5234405944b0f2e))) (q (ReplayFast.packedGroup 6 0x203207aca31006204bc50883ed0716117c07a952910d61d861d8876081eb0fb43f987f90f32491440d9223145603d49db88ce81eb31fc16a8c7f092203d2515c7f30f32488c07e87f91036491437383ed26f64edc6388a4f0b425a543538a2a946304bc50883ed071628c443a8c149463284409783ed07161ec463848bb89ae26920f3c3ab15b904be508845f006204bc45d83c5048e0e84b17860f141a0b6415596310ca205640f39157125122ee5089125308622ea467c8cf0b4122ee1c588bb07aa0afc510c41b1a7d22ee1c587f30f3252343d88e48825f04bc508838b08be44945188a330b3a2114424884f0f321e143fd9695146e12bc16a8a2111762cda519ca31071628cc51b84af05aa0f5445d83ab1bc128de4158dde94671fcc3cc9245119e488a518ce6d102e39aa517c3ab075a345a516c2bf1aa128ae4678b2e825f28441c5812f30862554422884f0f321feca4683d505aa0afc6a3412f9422165c0188dc513b612dc7cb9769263e27347c0812f013a409c7248105164528861e2824705e20d9c2ad815525fe28ac058811f033e01ac5f082b101c928465108a10944b213c3fd95f69443213c3fd80311441288e42787fb144320ac5d04a1b895e12945e84a19894a2f22508c031116751245e4445f9166117c01889fd975e47d46fe48b388be35e243ac2bf1ef9117e4fe803108be129443a8bc907da319243ac4a517922094252855710ea130c892888907623eb459188b328424d7243ad7471c9120962528d8c8ed30b3cc04445f93fa00c422f8769104a0fb443a8799291a319243ac7f30c4a30ea412cb55070e4b8c5bf8247075e155c45c97e10e9e0ac40588bdb13be18ecc2b88248ed3117c3b484fb14220ec496e8f010b3e0afc4218845109e48ec92287fb299a189443a4a11a24a37841d5834f25de39423b4c45f13fa00c41c38557224a2f741d898570e9e18ec5ed445f93fa00c45c998292b2a0fb461492450b3e210c91d85572cd21ba48928da107621da422f4a0b859e3c02504c54d0986164438c94b5212a498428f40f597ca3a0464082d501e9280e05b8d2693ff148c28f8157275927e631986bb2ca127bea078278920305542c98900939325d42cb975092e317242de871b12171c0439b48cf89ae59a2404c4a50ef91f863f083ed18de079460f47e197121eb45af47b38d06167a3b4c34d119d1c566408c3322fe2b12371cde70f46320223dc9c9007245ca064c247019104b61d2814d137a04640dc407f9e42459c10b9190806301fc1d280310b0e56dca5a812d023a0dcc05181b8825b52d42a687190b22130c28f80650b0e1ae4adb83a50686045c0964343874a06d203dc4b713b643ea018c07f0e320e942cb803100f6055c1a14461816e352a03dc07f0e3200c4862807b00c2016c2ad8461255e279c2cb84b3245e3f444ac826d12e111862ad807f0e320e942cb8e3f00f60d0e0a8814d036205440a689cd0b220e9408c818706e626f441680c50dc64b5c25b829f1e3101ee2ad87190b22279c29184c913dd00c603f87190b220e942cb89ff140611ec4ac84b321e60d0c01881b1036a409c05294190aee437428f87b300ca01ec76d40318b2212ec3b490dd28ea3b6c879911304a6147c874857712164d8c91782f7101200442308fd1006227e21a1d0f30e32444c2c889e70a46149482e922f09924abca0c814d2152437402d83431db605cc2268afe88f701fc38c8591074a1c54504847b036206d405180a50aee147c0328a0b282e1f84a008a6f141f0dac39e4a0ba1f6129447c8e4888f7164438c871508f6010c20a92b50c72108402b848088f7164438c871501de11ec032815c88f7262423d4a098b221c6438a83a50b2e12dc31d90950eba1cdc39f93670d7a1adc1bf941104ed1c5629187151215173e2e797a526d1280e892807e8b9f17242e7936893ff155c4fec59712b212cc87d49f984da42624fac2bf05aa2baa4f9c2d5057e30724f8c4af094a381238ac52513ce108438a922e93df053491749e78aee4ff20f4c1e92ce259b24f1d73327d211fa4f0c2cf057a34c24edc4af094a393a47ac69d11ea48624ecc73706461cfa4e8d59b1259272e1d883bb1a21254e0518952938f477483f81731e5526862578e789323487c8e249618b7a1c024adc67f1c9d256625584a51c492556a24859f095e393a4a9c0a5141524fe25597f8925b51244968b22919f0ec41c683d2916f028c1b9482b859e569a412c3af1ca2368425283871049001e44d88a5114e48fc40d87fb000d2036a248c648ceb0e1c89e4625870e24fa1b9c157119d0536051862480ff01fc1b9814d1c2219d4a348b37075e39446d084a52b2a174233ac07f06e6053459b8675108648fc97d8de08ceb260c2cf84a51cb105361b9807f074a20ac45b858728d24c8cadb854d036a04b41de859709f6231c40689530cea10840a684b312ea43ea4a9c7f110861744a248d8c829b165c030842100b612cc7e882d92fb20532496d4491306392245bc82b00fe0ef41b984fb116e14acbea859d2b3a4b6c05b8845248a24b4c2f88758c1a0e34b3497890e9e1b4c43a48b780fe0dcc415892d12a60e3448f814d116e260c6e7414d829a167a4a9d449029b210c427923f0ff648840a69106925b13ec406490b874a15dc264922f036a0294099480d901a) (q (ReplayFast.packedGroup 6 0x21149228ae1071a1d1cc0195e10dd20d345758719296a1a3484a87390e3a1a2431b86e70bb103b6500828b0b3e213c3fd897109f602e61d7859f108648fc0df884f0ff6211492297e1017222e41c6874730060a0c3f686d505fa03b2145c03118ca00c460a8a010062285c55d89b10d1a1a24508828b144b213c3fd897092f70eb44bd4a17942e31dc1d69282942f0b0463b428b851631c2500c0311622167c421923f1b6e4bec62549e59a9258ec64f4987961e25f456648ff8cca443241cd837173500c647f8031224a261c570859f109e1fec41c49879ca20aec4a1403191fe00c44c389d192fa32524c3ca250b3d25ee15a92688e3b2b9456d871d15b918ae158862a92e30aecaec4945875a0ad4b68491996f218945bb48ff9bfa25f40188cc891eb2c0c1a78af6919b0e2493148cb871a285a460ccc9056e0b34697486d9bfa542466447158dce1bf42ec46df99e258ec72846d185aa0afc1648c9c8d9f0e34476466baf6a5b7a2a5c54b26dd18ae922862a839b53dc0e642178cd6465c8b882171e5519ae88f822d3065192e115912a8c5752544bd41cd90da07322e7c67f123116febd188c084634b2c9d48276844708c41119150891b123483f45899f2e4c7a2c0cee5043e42ca263c0b501661dba244d0ab24a642ea20fd1ad22f64742165c5770aea148214ed0a92f5a4332143cb2d18de617c6eb41cd853a0732049c249012509ee01c803509e1085602b805b291d082e105852080d31084034412fa6ce4d94466401d8062517c00e85570ab600c44918597025e1cd404182dd010212e44ba8f2711e904be00e85570ab6153429580310b2e1b4416e808306ca04bca5384b30d9d04be0408a6714a9007601888cb003a020a08bcc79016e354a00ec6d100620e74465892306ca0da40e888ff0c76045c00e83e506fe04bc38d841f0e6e1494315970716861adc38a412f842a1b2413d82770d4200f42df81f2803b130c31d839d1246164c1e0801d025e0854165401d803a003cbb481cc822f1b4446588ff006218ec1b48365073a045c491859712e20a1c2c485930782122436482cb0d42192cb6e44898cd219ac5298a13098e1cdc36f85810706092424442cb8d921a842e785bf059523fe018836906ca1b441ce88cb0b2e020447f86370c661cac4a283e5145603141bf973314023f424a2c39d0b260f0426388c5918a148a47fc36901020d9449188ff12e2130c259871b0d9e188474185250b262ba47e848ff896629a210ac66914a61bdc39b407f80fe3c5411682148da3165c25b86d0919b5d2c0ae46d18da200c41ce88cb27991b460628fd90da243ea465c03105ba01ea0fec1fd11962944466820f1dfe134c78548cd9dee134c77648cb844e086c891911d09a644620fec1fd11963bc41088f5c919745bc8b484d322c91716b4485c5043a39fa2e2c5c522a12316a04851e90a755c43a48393172d1b8e16b8247073a5274948416582ca3ac476a817b1db91b46257924e89b3279488184d921bd133637d88ca822f00c4a2f803100f628dc31d855705ba52048ae8923022e1ae41b28853099a25141d4849d0e06294c36486790da223144e8853b0dc6320409e8de6822f00c403d82dd022e020a368d2dd158a1df45764117806201ec8ae80c5146e18ec2ab82dd2902248c0e882870b0e56dc3688715022e278c531848780da23fa08bd5b70b0e130c2ab8421083e116c27784f10dee045c24347158c7655cc20f8a688da3130c31d855727ba01e402d852514a61c9c46686d0850f155c0e880c50c7625c4534849d14e60a1c5198986850f1df4143871494e72cdc4968845248a0a1c57294c915b50a1e1dd828694d31b3c54586a094cf01b45534a639d56297657180b7157528de018807b05ba52048ae945f018a020401882dd0b2e26fe2598fd0930f28dc60b4287850e4b7244fc89f130d23fe77488ff137e3b9a52aca5500e22974afe8aef238e2c1252ecae5238e2b6a52acaf3238e2c7a10ac2151e0529467788f04890f092c0138487147d29368288f4502d64222099c57713ce51d428f40bfaf5e02fc09945f984f617e413a4a47aebe0e0a51fc027029a024a519c59f108648fc519482d849220b251bcc0b22fe2aba519d2fb1a2d131e263975f10ee1762518c4af094a351a165c2cb2f4621da515c00b26ce52aa511c2eb02065dd2510c45708963cba508c6f70c0d2826261854d2795280e5dc980b280d260e50685b68e3f165cb0d461193e2167a07ac3990c2100c607a80310e3d21ae062865f1fb11f862bb85750e363a0c39b841f08464b1a308c8ad0c2222c238fc8fb1bfa167c42287992c9a2eba341c983252e56ca32fca03189516de16c82471c8258c436493650cbd117e37e86370e8110269b3930081eb03d422f8031081201ec34182d90dfe181c2a683a110d62f7438f863b0b6e2f2238fca233026167a341c0f508be1bfc03d8607006210243f0868307da1c7c40646838dfe181c3f086831165181e2a687190e6e18ec504440981ea153422f83a10062164c03d8607048e0f1416c8159039658c49f784092751181e892854d0986094c467838b0c0e21d451046078fe21fcc91d8799291a394469f94cd057e1c0c303935d1645233e51188b280f7165c03d412f883e3a0a07aca31025e284422f83a101ea0b64435c81907da) (ReplayFast.packedGroup 6 0x1d5e29a859d2766211229dc4a50d3614d42cc88432476516c29d88530b32210c91d945b108a106c6ef865b07e21d5a429c41b1bbe18545bc4757a48a1d5c429453b85ba0e749e6853a8d3700c434d453b80621a6c29a859d108648ec20d853a8d37285c34d48c98e1a5672447d23b0e391d5e11c8b928e3b516c5d0454da8b636da29dc3d328b62d321e9c3bd24d509661dc926a824f1fc412c96d0806304dc59180312a5204dc38e838d024e05d449641278a7604dc38e812702eb0ec41d58dd6824f04dc728871d026e05d435c86cd071a0f4c3f992450fe248ec14694cd0e061c3c093453b826e007438e838d111e23244a587570a7623dc47683570a99252e14681370e3a05d435c86cd129524b61b083d30ff2206c49648c9911e31bc4648dd68d9b0d74366488f87620ebc63747579b9e247c633454d859232e2093c5930986161c35c854d1ac2147c27781272802283a0bac137179204dc38e817518ca1d5c8928e508eaf04dc38e83b1151229f20bac38b075e05d42ce88ed111e099a38ec28d026e37f2366c3571ad513de036835903050a3609b828d1c9e276c3ff8a7c851b0a3489d8030851b00c414682db003a02b47c480db218d0a3601883bf05b64a740188a7711a204dc1468b2d153e2bd41c8859f108a1e64922814130960254ab893bd0ca20c0c5809291076e3f5c567428d91a2394416d8a77003a167c4228799248a0a34a9d8b9f09ee19e42cb83970e921944366471196a651bc613428d851a2daa36fcacf2a762a7a345c6790d161b7a366c6c914061b3236fc7570dee5e1219cc3390f791b561d59350826f04dc89286d4826f129409b44bd897a1faa09bc711003a1b7c09b47118f6604de09b89db12fa04dc00e86730b2e12dc38e4137894a1b54018813712fa00741888cc8826f00744cd897d006200743888a7705b600742cb859f108a1e64922964d16ca2d8c27b83930cf21d2432886cd026e280e31d84b28e2333c48bb8bdc8dab1c4436a8aba8e23280c388471f872a2c0c57b8b2f05d6042ca7d4711894a1c4438f498785920e2495147118daa29cc00e8711163258ec56c4711803a13ec25283bd0b3e4b74bef8711130d29ce36a8031077e0b6c53b801d14e600740188a5115922b2ca2483932dce210a539cad914a312944be471d8e3a43da36ac6d5140754a401846d58daa276c36a871e8e3b196c67746d5a8921c7436a801d0062211442492450f0a280c97b8845248a298c25287b317f1280e53b84a514c629fcae683b717ea608c8bf83930e0630043a384c30b0e153437487371ac213bc31d8637024e104238ed449003a00c4422884f248a1fec501871d25ee3322501c843247e4bec4229245003a0b6c5014a05a47648fc58a8a0502723982501c4a5247648fc5018b152b6a281409c8703253214942958a3e940725f466246d5803a02b452886d5289120e604f8b648dab00c400e8a731086213c3fd88450f321b54501963b30591b5691f92fb003a0ef458a8839071a1b541ea82c916c920e697d801d107129ce16d8a7714e629e253fc97d17ed266e6649177175d05d61c58a7f133655443cb817521a929fe911838b133605ecaa84a73908a5fd45394a7992462f741df8b6d17424bdc1cb96f094e7210c422923f0f324beca378ca094d3128ca924291876607e4148479faa9a02846f64265872e1994aa680a10f2e1e74b6487e30f8e09920e6c79f2a6900c60e680311a7d0c062578670851b51bc6534031839a2c8c0e6803114d2073453e8a7318ca0074018828d14f214ec1cb8bc92a6a1924342809b0f2e1e742f286570f8e0c0253ec01d19bd29e666f953d179129ce0dd88bf818a22fa534c9231ca10736252801d039a5124422924525ee3252146c39f0782164c14641cd839a00c4491801d2a1233c2528ca671f1107361dd92dd0062512400e8a550782164c0e6839f051b142cb6b8f972656263c0e49331036107361e080ad14a226f414681cd1f25299e04f980094c74bdc6044a558efa54245ff4a5190921e144228799137a038c15b964d16d9292e97b8c06947f4bdc65d985f15a128de97b8cee94674bdc56b420b8416147a515c9bd1f11280604e809f16c126f604e809f16d9223e0b6888e859b26f451f4263859a098a460c58b14011b4636888c094470e44511493586c624d2488c531122122561db88948ec30ebc3b04a17803a008a508c055108100060e9800087a30e241e84a018abe53924c5c38b149525c61d7931a8f630e643d848958286496229fc58311290ffe1d683ab1a290a2e1d683b1075e307a018c3ff00623894591853f05163194c2f8dcc85170ffc59180311c4a14fc1458d3f224a394415d88f680630ffc018828b1a7e155e3d68c6480630ffc2ab828b006234fc1d682bf2bee276c4d287f10c764494374923b1ca25e14a6647b9871623b21ffc4a5006102e605c89b0851723ec01840edaa9a332205cc68d0d122842018c03109f603b405c8a0107fe0a2c3dc490d8cb65e223dccc1f07620e34486859e87ff2bb43dc8aae8517167c42787fb0e3902e614583ff01711b561c5922302da55421ffca250b3d0a2e3be828a87fb0ffc1fe898a851700c462540b980622c4427d80b9157503b6500828b01da167c42787fb0daa1c761b098028dab0ebc2cf8843247e06fc09c884f0ff6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cda2dbc5151542501c3ce87c715c623bc5684295856e1e7a0f2cb3304de21240f28b1116460b64123887907620a5455d8013078a23fc30783a12c5e28342db8651059e475247fc8f506d623861679196852b21e414088d50529079659181e51621137e37984de90ff0e647a441e5966609bc43f83b103ca0e341678a3b07aa2a543f88585247651844708adc83cb21fc15f98110fe248ec0f2858516065184470d45b004521fe43f8abb0dae2cda43fcae3037602dc43f84b1018a020458e8b3700e216345a28b0303f23a7a43fc87f15425db4a46487f816e06ec2c280c510fe2cdc2c68b45160607e47f1487f89422cdc4708b1c852b0b3c14a4849966609bc43f884891930dec126964290ff2c8c43f8b108c431884212487f95a2199443c83b1058a475243cd09d166d21265918ae3162225ec56847ed8e1a3a9a371d2eb2b125edc3714711ac4a1c1eb3288ee81430284b67954c8d9b3a24a66466d95925cec56946478a2a3e220f2c1e51541188e8f99211089a3d1a310c6dd06dd17b6c0a91ed2769174e297960086df188495782a885a30b0c4fa8ade84df2ccc168826f0ce60dbc59595d7159d0dbe168826f0ce60dba28ac09f013a2a4a1b7d61911fe2b5a137cb23166a196ca2f836f04de3a740798aaf10f22b12137d45f0cb609bc28a85d30cfe443434c910e8ba75c6454a426fa21a4bb4b9e864704de19b431190a10bda174a1b7c65b28be0dbc079943d012a1b348868699221e19fc57146cd95da0b0c112436f86de5c649368a9486df5c645558a9525da02dc33c836e8a2b5c6455540f3a31216349768585287a03cc9428a6d0a290b461688b3281d303a443f42d196220b4459140f7815e44942c280f681930e9406442d1966a1b341c695e1114e1fec43d87072c761c4416886d515b91c4636a8aca85a30e34af088a52456196c00982d123aa0eaca468a988e0f1b5455946cd875e4d42294c7190a5103de2ca80f68d53351c8778c928bab165c018813b005a0ffc2ea91e3109e1fec4d68dfc8bab14d44b48db487ff0ffc48a804687ff00c40118535008e00b438385d507fe35ac6bb838d0d510ffe011853507fe050c011853523c6211c3c8856087ff36d41c986cd12de23b46ea95a907fd1c1e383804709ba1752383c02d0062165c09d91e3108e1e4429a8707039e35aa383d1e3108e1e4429a831d039e2e7a354c6cd1b5d17560188161005a17548328683828604fc61c45d59ba21754634453bb03656b40af44f789ee2e440838bca89ef040c0828d8e808f00b40238e50898b14d41db88c888e700b46fe43dfa48a490a023c02d008e00c4725853523c6210c422923b248a516c1ef8031005a011c72591e3108648eca2d8845248a377ca5e90ef1a2a517c65c43df9b6a37541d884912f121aa496d42878f2213da023c02d00620a1c1ef8e5f23c60e3442787fb008e375a1efc53b050f00b42398e0707be365c4c7828687bf00c40168e5f122239641ef8031050e45744244287806200b472f8535050d11ce1ef8473005a00c401191e307a6210c91d945b0fda30e2239c02d0062008c8f188432476516c6b591e3108648eca2d83d31b6a30e41cf915d2f8a57e465c43df88e600b4018838d07be2f342628bd287bf0e341ef91e3109e1fec0238dd70a6a0d8446d43df946a397c1d890910d0637441ab89ad22a65bbc7d987f10bca18fc91d94cd0e0e1c2c1ef447388e600b438887ed931e37f22f1c3bb30921fb438287090bc5249e04d8cb88e231a6c8f188450f32210c91d802d0e222f4ca2d8b9e8e2351bc6cb945b1ad511ce34d802d23c6249c4218845247e48ec3cc946f0e2211cc637945b187111ce8f18843247e11cc12c8e0714ee3522388c71108e6365a493cbd307a62d4a414c35d070e0f3a287c8290a1d03b60768bae90a7050c09f8c3485670acc48b4849873e0f042c391272c82258c0e248158de654c2016c02d0062008c29a896886db16541e495171b8900b6016836d094a165c36b961a86db0db434d8c4b0a6a12942cd8773908648fcaf18db68d3700c4011436d902a1a6c3398031004614d4252859b108a49142cb84b706da292c32d90f686db14d4252859b108a4914935836d1c7628da34dc031004614d42528815005a21241cf869b2b1e5c44199872d124e1dcc53f469b894a214c52a869a924f14d4252859b108a491451f48538a6a12942cd8843247e5a844e84849815a28aa40ac02d094a165c90d961a8ee7050c84645bbabc632d2016c02d0062008c25285bb2b411d5e29a88ec8e670e241c38cb28c2b14d4512859c8c0b158c03584808bc71eec40a45bb909e1fec1b089928a7700c4011853507622522262c5350762249a016c02d1c2200b401880232892210c91d854c805b00b401880230a6a167442387911bc2073e0a184f6830b21143cc9406805b14ec01880230b2e129430a87572c36129429a859d108e1e444248785073e263cbbc84c521f6441cbe28735069a1ccc35e86c30e5a42848849111221e443488981cf0bc6181431f87050b761dccae6806d005a06123abc615094a00c401185350b3a210c91d945b07a629fa34dc97d17e51856a2f869b094a00c401185350b3a210c91d945b22ba377c30a8d168d3700c401185350b3a210c91d945b07a630ea29dc4a50d3614ec3ab897d16d9) (ReplayFast.packedGroup 6 0x567496d87050e121a042d449f5883637f2436c01d10d927464c789d093cb0f04a7c49d1975e046cae8857507460d9c0cc969d06fa56ba4cdcb2325ee2b424cbc73927ea607a4b7d4bd17b5101e203873692d343bc5854957821a011c4ab495da8b62bf24abc98f162116a62ce88450f3254f4b26859d108a491496d8399133a1d1c8aa85a88bc714d42968b3a81d70eec11f83950b3a4b6cc24899d1086211442786810e1a198c3f1879922aa178c07581a8929712aca9d49418742130248bd54d15a922ee735985319d1220e5eb852d17a91d2e1c482b5122d16e60188b3085231424878413b8e1a608a086c13b021a16e425782d505224bd41d58d048b730d9c3a58199071a1a8c1e684af0e9e561c2cf85b9075619444228b7905ca60ba434c3ab0f130e2c3a7474b8d460f34368960e81b7516c38688ad22621e6406d912883cf0ec447b89430a5a12940f3410d821a04ec684874b06ce066400e8a170f1207a45c38d1f07560b3c51d8d468f130e843c48b871aca347c260945b01ea355a3c4d8430f122e241678a3b1a911e261b382cf0c551d2e3a58c9d2c76351a3a5c3670e96289c22f852b059e28bc4ab474b8e96008c4f28367076218ac1648c8f0e1a44c42528c928e970d9c51498430d96327c5448b888d9718ac1648c948c5726948ea981112861ba42f287f1095648ec3aa94cd0c7e1c0c30686d30d0e25444378997110d043608682bf075a209497a44c186ce159c37f89410e821cec179971685a3211431592f083cf0e341ea89a523aa0b443f8410d857e04ec0f3836703320e8450b8253075a05a426081e925ea043450d41e98b2a0d9c51386fd282a07a2168d23b05a1066608d94ef2ba20294051857514ae071cb86819889830afc1d0836704a60eb40b4838d2bee4bd44d291d525e21fc4252852d24760b445e9810dabee1fcc3cc83ad057e0e34978852d134a47542f292f5094a1fe43f88dcb28ae44a41748099012e1f8c121866710ca21a43f287890fd2130408642d18bca15043aa87051105079e0f38d9f079a4d6415f83ad027621d43f887f90f96206c36582d10792165405791251b8a59d433c80230162549c6df933b19550b461e6935910ea1fc491d82bf075a475432883cd1b421d544a18679093a12ac1688d828d970f349ac88750fe61e645c9953519510b4631d86ca83cf04ec1e681e705a20b8c15f90c685a30d9c15f83ad144e117c295895683cf04ec15f83cd2c1e079c1c682bf075a0b4451483a300460f6497992f1094a125e2968e5885a30afc1d6838d10ea1fcc3cc87c305a22dd451d8ce685a354d44778bd283cf0afc0f3802305a20e8c1ec84970e96218e38685408e9732f429688f6892f0afc1d68389128a1ed497887f1094a14b491d945b1b9d0b4615f83ad071a21d497987f10fe6129491d879928b62e7ca9a8cb883cf0d9c2c9815514520e3443a87f1247653343819371057e0e341d692f309564bc443a87f12476533438187f30f32079c9169223117633a20f3cbbd092e269209dc13b0d460f342ea82d1095e1d2c0f392f48e970eb425792f485230e3425785b882771d2c59a874b1bbe1d2c2cb87570276218c52d86791aa226b43f887cb0eae285c1488cee90c726b43f9835707560e348aa88630f823592431c3cd0eae285c36882e310c51d2e3a585d516051d2e36b874a8eaf0eac1c683570ead1f061d5838d2b925c748a996ef0bca1fc431f923b299a1b4c38588708e9717541aa83ab071a0f34ae4971d0ca21fc43fc923b10362cdc3aa945b0b3e19e450b849d2d811b2e16f86ca8dc341f4a53906e8d2f0ebc34b42f982965bacb84425f85d607e4af1814b2dd5095611f865d04be0be412a86e084bf1f0417e874b04bd24b64968ef7229e087c89148798f8e38aa311c62310f12526007800b02cd24b6496821304563c2a496d18504223d5a488c911125a08a41079182925b453410e91209223477c899821322d9188e4888a210c452446222845108a63cca480d0ff1dc205e481648ffa052405c0b98eb0919b3d1cbf9843f1e7121e6c208f4490a3010c208484980ca057a380d391270e1c0241ecc0503c230ba3eec163268d1e7e3ee883c8ecf0dbc96046e185721b8238fc1f91a9d1c466b181f91bdd1c1e26184f284df0e24137468b92025502336c3b110a116de3b38a0483ab044408f802683a7074c0ea87e2852b0e4c1cc8a9684df5374ab588cc847b5944aac86330d9107961378b3303ca08f4a2f8b230b960a542db8abb15c6257455045b7852a172c16e85850106519ca30834d00462aec58188e715ed0a562e58abb0f3e2a84b268797247e5a84571426596061c34598423d83ca2ccc137829505b644ec056823d159e2a7c04d82c71ef108f65688295227616dc53b82db077e2a8411e8265157614562c7945484cb55343cd87d714ee0b6c041834d0e3d08f6aa687a1114e1e5c91d923f0a2a02b41de808701622bdc332942b260a099459786e9047a157c155868f1c8e1a2c543937f252516de43c829596461c4405685150b6e1c1c3368295152a2abc332858f131e5b24a2a8adb0de62b92336ca93155a163c4c79455026219b214ad34501023a34332829500e22a72383cae30e0e257454947119d3a16dc5688abb0e222b8a14ac395047e0a52383c7072d4116de2db879f81e6)) (q (ReplayFast.packedGroup 6 0x25d67a691b1045a475a3bac43d24111d0e3ba8742846708cc884495d9ea63b1c2848f3a91bf165c2b8915b0a6a178a100c2012165192e397832e8bcf0f14b7281c48447179c11196148bcf46e43258f1a883f0e8c05d80bd14be179a0ccc41f033117be1c0837b0bde2602425c0792f62268a323cacb28b62b6230ac95d1631178e2968533163d17760d780ad0c8e1b7a2e7c5d520f6167c1f0c845248a266a1edc97521e50bce2558cd72a7a2ef2094c12907b604dc0a7807f122a0bcc1b2839b09f6020c1f182dd07c20df437f96d31302265c262c5c10b7a1c821f0c2591b7e210c91f923b2d422acca2d8ac485e701fc0a783db02520bca1bacb2d0bc629a456c42f3922a0bcc19cd6a1247e210c83d859e85e72b0c1ee8ac484b3212c55e4129826e053c12c83db00fe053c09b83650a6a0e6c27d89150b9e237c19c812905e62d345fb80eb18890bce8f1881b108a0ecc2628c0916be08fc1cb945705d20dd2094c6ff06ca0e6c0ad81290e8a0cbc1be82f307c24f7cb2485bd0e421ce219cd1e3108a491427d81610a6a165c19c8bf7188a60fcc2486e90e06281219cd1e31086209c42283b3098a050c6408c090bba41fc11f83970671173e30a853523c6173c4238c450f22073a367cc4321de2fda30acc43098a32321edc14f14561eb430a807f14560f6c09b814f156628bc55e86ff0d9e14ac2998ab70c761cdc9d196348d9f0eb43674a2f875a14b4367c3550d9d28ae30a8b1094532bf49978b188c2b04dc0a7807f0c29281639c873b0c7615c230ac61504b2312a1edc137029e01fc2ea8b1107b6281451483ed155128a61d682c10b8614b41c6887b13564a0c3f981c1037e1e648aa804b153d28165488ac3071638ec55c43db962251a41ed8a05167214b415d85c2940b2814512c52d165d281616085c287b70eb45618abd05820e341ed49c5956a578c57e49a9962e007c566495796024cbc596484b960a4cbc59d4137826e008a2abcbc322c504de2ab884b00fe053c404801d026e106c4ab4137803a1abc09b4957aa122d1a425c84b00fe23de45f814e90db0adc99d484b80fe3192387c70f18f11ee663b830117fd0ae611f82b9109643ba387c67f18ed155e2ab80228dcb17545934557829e01fc436855710120074bf192d10ff2206ca2445578aae37f2105d29f04150b463dc834d05a11b2e3d6814e8d57300429c8bfa8bb31b9c38c868d13621a2438a85d90c6e1cda354c5d5167d18aeaf2922089cb2f8c29c8bc48953298c637436d894625f212bc4af18fd053e0748d0881eb14e425440e986da01fc31586ab01d2522460a80f501d2285c9978d1681eb03a460f8d65142e12bc2cf8843247e578c69040e981d21a8c60a814f01ea23f464b8d59133e217c32484ab0dd2616c69b40f5992a30540a783671aa60ef4a9e80f50ea614ac38189250e75053e3578b7e81d31b2c074814f04ae106c649425794620e642cf87ff108621143cc92451a3e501cab8825709c903a6074814f023628c42cf8843108a48fc9228b150d5204e44be88730dc91b2e5f9801f18391abe1cd8367023653fc6fc837d284d1aae48a862a8d4f12bc12540e981d22d8226dc6ab0d5e52da1fec3fd09b518ae03f836d0c56305469386a707d6352c50b838d0a5a0b3c9a646a7942e0ebc1c686a70e9e347a353c38d02960d544b842d1871a0e84168859c8c570db447e862a8c7b0e34296863c8c570db403f86a70c561c3c3518d27075e0d9c3658d528e1f349c1d7870f075e053c36882e3092223dc4d2895709ae046c81e462b80fe0db43538367181e307c1458c0f17e6614c60e97e30c551a9e47e86a68e1f325cc298d568d4f30546938367138a26a401186a70a5a14cc69b80070e1e2e12353c3af04ce052c35349c5982a349c3688a31117126a61b3868d135226c434487149353156cac944a9a1de12a4a3c40e9803e2e1a025c04b01d206a24abcd2f07da2e1a3d1c1d503451b9664c95e3191d1a9e647864d871218f6164934c86db1754571424b82961e8a0a7cc9f003e359203fc63d131e01fc684402d95f200b46ca410d99624bdc6ca407f8d4e092c03f810d12ae1b946bc839d04e2053c1e485952bd637141b68f97070616fc32640f193aa0e941a095eb282a24bc2df81b10706581407885c1144e4e424abc07f1b4201fc37283dd1b3d1b96353824b00fe0434a448d7885eb1b9417a46a7849618f41e0807f29fe02b43538b632a122e42353cf890bb7027404d8ca6849701fc2ea8af684774be42ed859507925834125823a8c7b01fc0868d788c3f2d8c00f8b968bd354f4654448d895e367a20fc48d02ee05c480d41e9a5be45220cccecd1e5605b475d41238cfa07bcb63407f940a255c2f48a25021a255c50281e9109a27c40cc8123083e14ac1b386ff138a1a9c17280af2b2e1d0430f863d08e211ac03f441f909a27c40cc812306ce159c37f89c50d4e0b9405795970e82107c30f940483332734011836703322ebc70489a9108a36fa0f4c957140a07a4512c957140a17a451246718ce22db2512c10d13ca255c5028367144e213431b845f04e2063416f8efa8bcf179cb744a219c762b3a507d3c72a7a286a502d3a712ad2796707801f199127462968e0892af255c4f289d0940733bc73589f58a5a54f24e8c957021a27d44e845a98776) (q (ReplayFast.packedGroup 6 0x2fc448d83751bbd0c5e14086a3175e2e84483837517b90bce116953b095e0bcc53b83171246280c0114317845a0bcc53b953b2a6a1e5c34286490bca195c91d923f094a12bc4d08a591cd656d404394f50dd6133c30680b30fa21faa179d5350f42229c3cb923f2a760fb417989f111a236dcaf18e0a85e748ec25583ed01b60d9c4f894cf1c2256d438189511be508b601e8bff007a08b453b82f3003e2d72179c22d14ee00f4aed8c76845b00f41168b552a6a1e643f98c4b05470b243b096d0849b1d841ea422d849a08b406d8367007a0a8c34295db0542314c9458612854714ac5ab852d0a72008c1198b5085432344011852d18e1093601e822d0a56036c1b38c01168e1aac5fc852d0732008c1198c0907621ec4bee83d484671b9c38c823326f508b601e8b55007a08b453b87b8845b54f41164233ad4a293a116c03d17f2036c1b3965717ed089eb9c89368447299c88b8bfc8413052c4b841d5a532082430e8480823f1ba4c03411184120aa201ec0db007a0d9c0a98dc5017602f40ea832f022250cc08f8740822300f40888dc482a71be41114111807a036c1b381110e5202bc14f82a31df5047e0c68270822302ec05e87a2807b0f1406d811129de046c92b857503964cac9b5803d06ce47640d1872f26a9044606d81530222089c1e2953f06ce0fc437e924d21b24284114820f2212240c85941118222047c0c3882e844f054c06d83c52a7e08b4011852b0ade063492f81c50b3a02f442787fb108a1e64421923b01b6064c2b7852b06ce4f3c775832f04661cbcb2a847a82a7036c1e2953f045a008c1b38153049a068c08f83e121b23b9411390a0849b14ac2b7859d10862114427923b0f321fec119824d21b23b944e4821b044e18cc31b90b321425074104424da6aa5b1c9f09299132108ce17982a1280e2eac3d98bc682a7036c1e283670466068c0d08111023e0c9418b8153004e09341c142338e5e43641198ee487e30cbc01b83e183e24fd4262873c85430a84a2d882b1bf50a8665b809b17390966703945b1b6908b606d83c529f104ae04e892681b704ac17b8129045a0fc450b85d50b720cd406d946904b214b46df8843247e271425182cf0b85036e11685b905ee04a419a82d90d460fc400e8a170baa0e84129812b07c2036c2e782a11531173e2ea822d0b720bdc0948335003a04ac1298a170d460e841f882d907c2036c99782a11555036e5628ab31522036c0f345b985ee04a411683f1142e1754095907b0b3e210c422923f248a271425c95e31602243458544b99572243456144a3958a41b455944599356578a1f0c9c5153622a43d242a187da12e2116c22d05ee04a422c83e1054214aca91857b2b561772150c5d505410f8611682f707c204a222cc5d5054228942dc4375a2d61f0442a87f081131674421923f108a0ef496d959d010e2c548aa863f0c1a1c14283881327aa0224242431996be54d4604422d8256175418c822d16562b0c519889b247e0db6af18dde845b04ac11685d508b226a41d7838d30a62882116c5d5045a2cac56b907b12f908b648a822d28d204ac18c84590baa0dd4997895706da2b2a22cc5d515720db4556422d8baa08b45958aa922ee2b5a116c12b0baa245401884590b9e08b42518b2c88b32ae45488ac308b22ab22f7c38d0e9d17b62cf8845248a43bc56845e3839e1b3a2e7c01f15aa4cbc5654571803e2b4225cca2916250f6e8fc8cba865b2f949978ba2863317540188b270d520db456a423d80621b9448b8aa483d7165c25c83da8257165c17b812903d615c42ea812b05b2265a095c0310742091c37f83c5047a02ec05e832d063209d409595b714dd04ae98f812b02c600fc0e4857b27190cb605e80bb0b9e56dc19645cf8742091cb70955b0742091c1e2823d017602f4532457185ee04a42e795a907c329dc01880230baa06bc1f0441fb02a17b48f6899923c10f862cf8843247628fc32341eb8baa00c40f582b105ee04a40d7899b0d4656a453b82d9045a008c51a912f1621088e37e8222845b17541168ad885430f842ce422d8baa25f45964223949e02ba0f5c1eb2e160bdc094899b2b52175401881af04462fb4116824717c220ba111c99b140a07ac17b8129078a212c517968683d70bdc094899b2b5217541e281eb035e08b412383a12c120c64b178a130c66088a11ec2470bcd08b601882f7025229dc01186a30baa28fc51a41eb80620bdc094899b004617541e2859712ea06bc502823d03d60a844d1841f0c7615c42f191d1235a08b47a2441f806227dcc0c88de854317bc15041eb85ee04a411e8597096607ac31d82a0847b02f405d83a10c165b844948a83101d07ae17b8129078a17741d1841f2c5e07ac506823c8bbb17542ee4a3f8b3e213c3fd88432476185416295a7225e2c32150c38106f6091c1508ac10d91281601882f7025229dc5028022946f167c4229245307d28d65668ad914570b3c0f349758baa06bc4ba803105ee04a44cd8023078a12745158a2f054a0bdc09483c50b2e12cc31d873927760712517c03105ee04a453b80232b5217541e2838106f6091c2cf8843108a213c91d87c30ff6191c30a8389058a0f54b5d866502e928ae17b812914ee2816ad485d50dd2167c421884524764914b34861493474aec9cf499b8baa165c4cbd07b2c35) (ReplayFast.packedGroup 6 0x99e0108b9324e605160a291c684af2ee4a2d8b9a845b2e64a2d8b8a844f516c918862483f727ac6df41b9869e19b20adc1e10565051629680228237210c413809181225662075c2b52f3d02664b78b7e80970d545d4403d9086211491d92450c8e516c4b4402181d6012c01e82f701b60d9c010813700fe03a4bf181450a6614b408d81b92c56056c1f581df012a026415c8c528373313462d83ad134a007c3748b8518fd046e17b8021026e03a403f80db007a012c075811b028b1674422884f248a1fec4a292f71891046e29688fd189a48b45ab40eb922a036c47e82f7004204dc075852d0a66012c01e807f01d2036c6408c5b07ba31fc357985b124a2d5a075c0db0d5e0bdc01081370b3a21143cc88432476012c01e807f01d20c64a2d80eb1699012e01e82f7004204dc03f80e901b6012c5fc97e3075a0e34978874f0a5a301c1f58c00809700f417b802100fe012c48a8c08809700f417b80db004204dc03f80e907ba23f43578c01168e14b42d4403d828a046c02582f701b6008409b84fb007a0bdc09b80e901b60d9c0dc838925c506e629685332d42201c3d283df044d00f61f5803c8097036c35782f7004203a41dc80db06ce04dc08d81b903f614cc296804b11fa2ec45df82b530a626945f186e91709089e6fa8b851c2d07ee0dc811b05ee008407483b9026e099c2ce814b109e1fec4a28db68373036ca8881b880970bdc01081370a5a03a406d81690732012c06d88fd1c1107c64ce86630111012e4a2926f009506e608d82f7004204dc07480db028a14b447e88a10659051617b80212fb603a208dc2f7004203a406d813702360fac1f097da8237046c17b802101d20ee409b80db028a06e447e852d09f60bcc65e845919e906e61dc82670b3a052c4278cc3196a1fec43d4145aa22036a08dc2f7004203a409b80db11fa046cbed412787e236e208dc4fb067e0c5a04cc9452ad61d2a025c3af024e435491f81c103a6012a01ec9db0b3e008c421884f247e1fecaf18ddf07b6008caf18ddf003e08b2010c0db11fa00f401080db013207c40fd8257028a008c08d8dbf0b3a30f416482a110c6320208dc389079a0d9c08d83a3108a213c3e192450ff60a74a91857503720254bee96d106e209740ef8226853b213c3fd82a2828b07c412b803d0042036c04c811b028a0a8c3f9924511d21ed4254425783f607c41e6803d004202646008bf7071a0eac12b80230a5a5f74978425781b62fdc49086a302360a040a2829d181107ee0f8803d004207ec178802307f236fc12b859e87f3211442792450ff6006c1d586ce85e300f406d8099023600840f881fb028a276caca82a283f72fdc60384af07560b5497a41f1807a008406d80990d5e2fe45288c488043036c04c81f1004207ea113cb5b307d07ee11382f1004607ec01e83f908f50086010952288f719342968a511b9d0fe6af1923f0fe20a8a1f8c3b5265e052c1fc8e1885e302640fd822701b6046c49b87f1247e488409c8872844f07ec06d80990d5e29446fe41fb83f6008c11383af07c2099c0a58cba844f026406d86af199107ee65d80db0132046c0f886af028a33242ad86a30502089c0fd944912d60a761aa87c083f7210c427835503f616da113c38d19ce0b3c95141f1853a07c401182f1075e614c1138dde85e307c414e8023075e0bc429685ef19e90bc61d782670296377c16a85c2853b07c414e82af8712276c1648802853b07c41e680db0132046c0a2855b075e0b9c14e85b71086255214ec38d0e9e340a0f8c0db0132046c0f89179028a008c1788cd10d4e32d20f8c0db013200f40f88023055e0a74178c3f1108648fcaf182f087e336fc2cf84af1c2d0bc600f8dde855f0264011803d01b60a74669932f19690a761b3811b1bf256b4c0d81672d5e24d4019856f00f907c64f280db0ab60264178836702360e8c01e859724ae37e41df89350aee15d4a1395ad2d5e2e9c1c0936b00660abc94389db096e07c414e433f8a5a4cbc65e431799ee14b467e42f3999614b466642e998fe14b4642423389b61242116c5bb199906161cc8799248a25fc0d4414586ce1b9c2ad871926f61a543498a4f0e2a5be439e4099845a08cc17980990d4629dc5b6859d108a49143cc884307da0e64a038ccb2b2206a43a38749012e1bbc26887eb0c82199c3f2886481330bcc5b682f3045a08cc19f809900461674421923f2bc621149228185198a330c04e84af230e4ef41cc85e50111026619f822d07da0bcc11980db06ce0a0427d83170736167442292450f32210c91f80db02d24ef4ab88399280e515c2f28099012e0ba40a28cc5197a0ef4ace92db010e2c5437580b5000905162ce884510860ed4133953722aa1f8c0a284c729d10cfe11682f304661674421923f07da0cfc01195e319750bce11682330b3a213c3fd953d126e0bcc53b8bae85e708cca9e8a0f0ce22f6a119c22d04662db41f682f3067e008c1f0c52d19d10cfe4918cc885e70bcc17b80db02d20e6467784af0b3e210c422923f0f324914ad893bd09ae25dc67b8b150096021a18bccd319a232d486c84af067e3692179c3ed14ee3322119c2f3062e0fc41f083f101b60d9c295823314361ffc27243f191a2220a1f0c0230a5a0cbe00f8be2862f08b4179831714ee0c9600f8bda862f0a0418b801f176e)))) (q (q (ReplayFast.packedGroup 6 0xcb401083471ca6364437989311ba10d1e31e8e48865b00646398019004230a40fd8c7080370064011801b126e1fc43fc881b065a076c2ce432d80420064011801b07120b24951832c80370d1c1d8801b0fe21fe491d881b28b6512461c4347ac7631ba19fcdbf1c910cbe97b86651136572491f834d0c550cb66eb811f1b2d0c663a386f31c2d0c5e011830fabc6370a002c2c9075e47543318389126e1fc40e989a5003e48fc0e080b5244248ec97194cd0eaa0dd4369800485f71bccc0442f3876223b2178c351061d0ae660b94c9029d0ace1de83b91a610a8e6188c33297a053a0dcd4c9174503b645687a5108a06e42ce408b81da006404583ed015a088c7c4408b8042022c5e48b9316da0e1c16492a281db23ec2cf88450f3203b2150c8d100450a7625e887e84cf0baca8595e283e314cc0f8425d80323192104c01917fd076e91f923b0373244c58a4145804232a208fc34f0411044e44d94c881172d5400cc08b0032044c03d95970ace0da408f411381160f242ca8019022624240458021074e044c0ed9769028a565a089c1130116006412e811d151e549c01f81b909e9097604595a90b2e12dc0ed80bd003202ec4fd808b04ba2a3c01c81b92269097604580af1d1e02b478c40ed81da37f20edcdc5011506e652480ae828b0f2499480ae823f29d451341138ace0062045c08b0226570401141138032022c011859302aa4dc40018113023e129447d8a19068e337a08fc7032262608c1db8db68227022c01180191112000c089811f16e9044e444897d1ca1022e0dc81450116097400c83d906f2044c1bb811d2a4e570c2b381db0272099c3d98227094a32e2133ccb505d60d44457425d8032570c0108825194644c43868ca08373022c0a2801907b20e14ae1802104ba099c25288fb059e06e46e6426780420064ae1825d0f6a36dca93811d07b20ddc1bc81130ace076c09c945b05d622b44579245069a068c9b581cb0af6490c9ad425d904a1ed46bc41db912207120ecc567023a161c9ad84f10df620c20a2c0190116570c01081451966076c669859f109e0764662414581160064a9383d9012a0e14ae180211112368470882c90b3e4bcc422884f06e21f0c92287fb04ba0f5c183983e8117022c0a284a519bd076e2528ce6828b02b40ed8a19011502462528bd281170084048808b023e05148fa859f108648eca2d8cb8828b106c653411f8042339c65991e70b3d022e048807b16ea047c0108b630032159c1b483930116051208fc02116c6282c5b34091aa7600642b3807b0042099c1b480912cee0e1408f808b14a22eea045c3692cee0e14c2d86e901161d1a133ca5117a61ed45d6414596d2047e299804f023e1662048cb9906d2520416d8b8903c22ea41a881f90f19022e447889a804b0e1c0dc4019828a00940488019053a13741338dd901d638241a7808a84cf046c133429d828a0094048801909ba56a44ed82671bb238241c983ab12fa1d3c67a426799c2373c6ff82c91e19051600c80211b31022e70488cb19d10066048802509ba006403f89cd028a3534705808b19d505160488271003201fc09c94c91136209cb5c9598803302444e680230a5a56a44ed8599108a491400c80912b52009426e80211af24d6408690ef054103ae64b8a511a810246075807f0122051413380232b8237646748e091a960bac1a782b72449099e0a2802501d601fc04889c319d238246a5838f056e06e46ec4145812239b2075c09101d6046e2528e4881d702449398023004239b46cc83930b3e210c422923b248a516c3a48dcf0cca32f2048c09101d6029c01180252a8254fc1bb96410aee57044e5807f239a1c0c41b8752814f14b405340eb812249cc011852d03f600941e28021104a1664422924529fe00849ac80eb067a4bdc65140eb87620b3c97840a7a38e01fa048c0a7012257049398e0719a6542469840918122008a053c0210e660244011953f24e60ea403f982107aa27a43f940918a5a222400c829c811703ac6ed4025804a024408d808b192e2134b1a8cbc81170094048814507921654133809b2a7a14ac70483690392072c7c4808b014e004401981a284cf0094048811b17022134b1a8ba2828b046c0488ce917aa48b46a5411b8236024401297a1199644940118025012256a419790691405046e04880252b52046c0a28cbd10d233d20a2ca8920d20eac6f2411bab520cbc5b74091812244940124091804a0f242ca81450236008c6df8843108a209c3cc97210122099a08dc0250792165415181c9004604e408d8dbe85472ebc0a2c025004614b46df88450f320514b90838b2a7a0a8603f80212b52328465881cd87561d3a0a2c0231b7e213c3fd81450c4a2e820a2c0231b7e213c3fd802116c6006c1d58b8a8123072409c8090804b051401282a1054601fc0e68e6d19d2026c6a583bb047e0adc1b482fb21b1073603f83911c3234a466583bb047e07341758db885470a840a280251c1233a483489c11cd50a860a280251cda0d1c674414597aa00960a280252e8e0a8401095c11af10a860108d9b004214b42f442678042008c4fa8ca2804b0514012974700420d1c65440258042099c14e87990fe60094678429d80423682133d7212a6a32ca0a2c29d04ce01fc5d795c102890a76133807f079a2dec5bf979f1741) (q (ReplayFast.packedGroup 6 0x73c1ce82d707c9073e197825f1246008c29a81cf095e16844228847248a1e4419685e2839f0cbc49180230a6a097c8f188470f22073c6ef432f8476517c12f800520f617b4002832e852b097c99e82f70dbe0cbc14a8e3a865f097c59a4267848e0b5c371423b83a2099c197807f05ee16541ce825f04750cbe12f839706720cbc0a74339872e04a412f8339100e2ac411c8ab886730ce45614397a936099e13384dd095212f4133807f072e0014aed8aa0872f0014010829504be2b5c554823f04be54d43cb94591615099e491800500420a9c25484bd047e0e5c598826715ed12f60028ad08953001457142678772099c58142a7800a2aea135ca5d0a21097e90d82a703a212a425e8af7098e12f413584a91246097a263c4c709521b5a263c4a9124612f401182a7018a05847ec906514ba04fc0a18c21063a2d3225ed21b004112a690d800489475a8c547449f85c2520223dc14b0eb511cead4807e88b3227c262873e870323ec1c043ff83f20d447c74341874a57ac4ea83410b7d0fe602b815e849309dc13c8601049200fc05443db87220bdc0ef93e91d960f6a1bcc4a51b990cb609f856084bf008c0a281af14ba097c5638ae1155e2b7404f82c7076a287212fc32d04be2c0a196cab922722ab2095c12b0659060e31b8023162236dc0c183b31a4d060e0a1835305d614d47b583790fbe206c3ca859b0306382424e8605127d0bb6ac78703162236dc1768c4a87e30b6494443eb870e0d6c16783ce80370fec00d43e18e325b320fac9b10d121a342c8863b0c6e07d415943dfa69e50fc0d940fb86e603ec01342c5858a1b040f0837101410f6eb89984a874f0d4c947438585d608fc0f083510f9d0e0617c859a86f352ccacc425f86a20ee412f4375a58650dc03081c486ab12fc26f424f849e565a1a3c473162107660ec9526865f2b8411c8aea864b036c57b4307828a2b7c3128adc860b309cadf8c308603307471d8c1285ff03f4374913485fb211415a879907565c8468c42f993a2382a17ac84f0ff6189460683ad05690bc69f4951e856b0e4442295f3109d0ace38c855b13fe26c2157c3870576532a0f8c2eb06a207c2141c2391bf908ce1d783872fc2200c2cf8283108a213c3de92450ff659a417e9550841349144864201871a124411985b32b0d07c61da82f881ef492407b40a1872a02820d7c1af03c907b61d782b283a305a41ff4185829e343a027c253009d04a617b8128826f0bdc09b40f981f20bd2074c2f701d1011e0b48046828b05a42ea4133870219aa089c2b505fd00662ba8132800b006420d800481eb259c9de4019809e337a002c04f000a0064ae18b6c81172f4c4048b88809f013c002808b12ca022c4ed953a8117001400c804f2b86022cc2d86e9143228da045c0050032570c192404f8116013c8bb8e248117252c027c04f000a006401085672b862e3c0f695f8809f001400c856706d2013c374808b114a60fa045c81b0956167a00cc08b003233a2045c019011603d40028113073e00841b49179136a5f1486c90a1028a14b40118f9911b905162ce97db1086327c42a8c8e8227044c0a240f5868e006407a8113ae8e2db207ac02116c632c4257859f108a0614883856f1391022e104801980320014010808b073e5f1485081e11b31022e00c800501162f54a9d84ab0c921ba4c2d8e3081172f548348e6a803303d4045800500420da4487985b0ade18ec44f85fd003245e489d84c51f32171200cc08b01ea0014c2d856f00420da431d889f0bfa17d4374890f0e0600641cb87471136229491d922b0226008c49180ad2a6a0744ada8bdc83a3445c7da8b52822714b48ee921d0452452a07ac01f14a2393a045c00500420da4045852b0a5a03d41cf8023022644ec86c97c503a20802089c08b0a72007c71b40f58032022c29c852d0a5600141b4802103e2008c491891d01ea0abc089923f24762c54b5095b529ea04e438186790a4a4abc93b8d34855f00846c140f581ea30920f8c5391c6e41a45de408b800a0064010832f073e022c4da97c505e20da425f81f11b7e43648508845060e0c14b4d41f1a2f2053c6df97db108630cc91e8c2083d7156c011408b8116156c0f5408b865e00148bc80190042008c0fd8023011607c41808d8883e30e5c00f82af03e236ca1a3cdc900090cbe19782f185e2008a197d53d1b7e21149228019004229840fd8dbf108648fcaf18b8a865b20e45cf41d580be0752178c55b220d03d65a8974718b5022e6158c3101ea3092002c08b000a3322045c005011623ec4be42af893e14cca92425d871e0784178408b9bfa00160028cdf28920e340458005028a213c3fd80eb86b65542045c209000b09744c38004803722d497b40058116006c002854f0dd2006463283af068d001600c801b18ca0ebc27d838902d20abcc2992e3000a395c07588d11cb10abe01081690036006463282af003231941d786f3068d0abe1d784fb0712614c97180051b2a053c4688d968037006c12e83af01160cb42b3811d065d006e011825d075e0e2400d82c907aa1fc491f95e325c6345200dc25d075e022c00d832d0ace0abca91857b26b61ba41a3c2c913490976b1d825c865b0cb400d834700460d5431e897b1a950d5601083550c7a0dd4ac787031d4e37621bac3af11750d5631e8d98868f) (ReplayFast.packedGroup 6 0x1450b80b728e61c2438287ab11621d5434097db09fa1f9c07487ad0e0648fc42192ab01e903a692287990732501c9de957122aa03a207acbbb12e62eb2045d6a1247e210c95596a10f4a4914404801f0116073407a8e2e800f001c06486a3117e07440f682838062008a0f6c6a303060ef40a7814515c2093ca2441d1829e007c00295c3142e07b40e8825fa65e093ca248d14849f0e4c42188452476076c0e992450eaa1d4c4ce87470e121c1431f86f110e1074600f95c3029e34c46a4839313c24a8a0e6c809003e1eb470340e9812e17943e8400781920514018802301d207440a781cd0d460014a44814f01d20ef41278d41133e34a425280072f1259a496e98230cc21954376860d10e1093e0fd814e83a300c4011932f10125f6c2968dce81d3007c074814f03f63562074c01f1012125cbed40c9819203a463b4137803e31e2074c0e9003e0514064813718de307c56295bf109e1fecb8c887b16be570c62a413787ba05140a78aaf182647d409b8b492b86303a074c01f019215944218845247649140e880e907ba31e20e8c01f05460744a5e82b883a3007c11c8c6e826f007c145811a81930324074813703a22024127932f1ba9093e00f8e6483a3032440380e8839b07ec5724183803e354a0a9c01f17b9032601880c9029e28c41c980230b3e210c42292450e8e1d2437886ed02a60ef4c1192dd03b64554306863f0112221c11c8ee282a7053c00f8d490472359208dc3870e9d03260188145003e5a8440480b70f4a1eac92288b1100e008c3be8e651b2a2cac51e947329ea0e4c02787050e121a043a387490de2219c7cf401f803e0324239811b00420e8400f85130236036c00f80c9029e0a541d682bf02a64bd44d284ab0dd20d9c5c28c5882a7032447b411b8192046c239801e8237007c08d82a10192060c0a98ab1039a1d5c6104183839a046c0a9801f05420ebc064926b15ed054e00f8005066a046e0648182803f046c0e8802101b6054c12781d10042007c50b8ddf12aa213c3fd8843247e578c4158c52849f046c0e8802101b6054c12789db0b3e211492282d51e1a22e44868c38849f046c0e8802101b6093c0a9c36702a6128a127c1d10042007c3088c4b0ee6285a0e8c0c91b3e0734064848d05aa4bd41d58d6c839b032400f8d788307060c614411b8192053c08d83ad00fe060c4f993b725e9060e08d80c90d95046e064807f052903c65a78809175903260a280f101921b5c0648b35039a046c0c141cd819207420c1c0c9003e2c42064c0f1079216540648005003a285c0c18a272b52565c1278393039a0a0c12f856714ea5ee4153859f093a57b44ac42a7859e1dc212fc1fb04be251a141c005142e07ec17b8bd50ace29d41a682830ff2206c4594283913a246212fc84f05fa1fec43a41cd944e0014ad4884d2b2e032400f83930c6e285c1e48595175e07ec704856714ea1bec1a697b9039a211444241cd8f324914c25874706060f6c07f41838306073412f841b13b6167c15a83ab1ba909ae1d582b484bf046c0e6c0c917b60e1c06482390e9e0eac5cf4183803e0a0c70740f1839a03c4064825f04d6234419a802303060a9a12fc0c9000a0cd412f8b5505ea203212fc0c9000a0cd40628fd9142e0e1c08f83ed016e2de20e8c0c91541073607881cd276e167c42787fb0c4a074420d811b18d907460648b4c839b0e1c06483af07da1d3c5ed4183870e047c1f68a98823712bc16a87710b3d03e65ae81cd169903c600f80f110d60cd40028b1081e3007c0788a17000a26a2078c01f019203e411c80f1189103e65db841b1c0903c611c84af049636d2064c0c901e2060c07c81452b520e1c00f81af0b3e213c3fd8875060d03e606480f10306051499e859f109e1fec4eb40eba5620012064c18301f20324002814501d5032607c80050192046c0c1838703a2001c3a386e90c0e008c08f8b0281f303240c18387066a03e4474859f109e1fec3128875181903e650b80c903060e1c08f87ad066a345a064c183019203e2119c2c905aa301a0e8c38706ba23ac4b883ef004503e60028145267a08ec45c80eb83a258ec55c40c98236060c1c382f7028a276c2cf8845109e49143fd87470dd203ac25c88750ace0c049ad80f9019103ae4ed859f109e1fec1c380ea823700c40118183023600140fd8c7111d62cba08dc18300f6008c19a838703f6046c2cf884f0ff608cc43a8c16846708cc6a541838062097c2ca801f05da060ca918e0e8307097c078801f0632289cacb824f0e06060a18cc01f1c1e0bb600f825f065a03c61e4859505ee001413480f084bf00c400f831904be0a541768e0e84bf0c6400f802304be001408e88fb0b3e210c91f832f066a0db4629432f803e23ec2cf8845248a0bdc062865f1f760e4c3a386e9061644d49f48fdc8633007c196801f04be0bdc002856711f60c642cf80c9108a491407c935b0726599a196c14504722c3a18cc2391892201c6924295803e21aa12fc01f028a097c4229245052a0014be94295803e0bdc018825f108a491419e802311f60e4c0fd82390632313419a877d1a51097e018838084770b541648ad683a3001455640318062007400241cf800a2b34a9e8a9a803f08eca2f81cf04be0084654801f1b3d073e0e8823b28be08ec0e797a109ba0a520e7c23b0786))) (q (ReplayFast.packedGroup 6 0xf45aa408b814e02d406781370b3a210c422923b0f3251bc09d80eb0116007ca9a864682771674422879928de210c91d803d003e5cac46d81cf0c2a285a09bc59d108a1e6404580cf0b3a210c91d803d0e39033e05380b5019e04ec07581370d3504ee05a803d003e051455540cf814e02d4067869b003e0c742ce8b0d04d62c62067c03d0726007c5558bb906ba033a05ac0b50b3a21143cc984b248a5cac4b693bd0dd20c0c2b383db213502d603f8007000a091c01e813b016a0efc16b839d0b3a210c91d823728b6527c5a640b5827601fc01e801f0b3a210c427923b0ff602d412b413b80fe001401e8007003e2ea42ce8843109e48ec3fd8625130a095a075c0eb000d012e01e801f0096264a09bc01f063a54f456c411b807a054a075c2d7073a20642ce40cf807a007c6d78ba8814f00c401180a7019e0e1c1ad82f2819f001c01e80310046167442280a7019e0014421923b28b64914478839d05ae22a40dc40cf8062008c0a2803d03f62a8c8fa8b24814f00f40fd81368117051401e807f142e08f201ec01f008e00f2029c2c91a0500f6053803d0d46022c02980cf000e0a0458188d5069e1f02067c0cf00a606ba067c0530b3e1a6c421923b007a1a8c0458053000e0a0400f945b0c2a0c4455983bd049d00f60458053000e0a0401e80eb019e089c1a78a170476046c47287c0819f205c585403d80a6053c83d805302762b5c472808b1352001c140801f10be167c561803d019e008a0a7c13b00a615c209dc08b00a6036c50b8183095e053c57783b70275060e50b808b00a62c2c1db870d267a608a0a7ca170116014c257859f108648eca2d82391601046e248808a81d7036c40b8af8816b0ec41f540a780a60c92045c08b00a7014c05380b5000e0014134807f009e03ac08d86a31455046e1d893b73046167c3868845187208246ef40eb816a01fc003800504d2089c61c84a5141502d6003800504d201fc4c2801f189260ec96c9448816720ac62240a7803e014c003800504d231e2029c07f000e013c1408053077a4cbc05386a3016a046cc0b91312fc2167c075860d0e0a02cc421923f162a051c28387eb0c8a1a1c43782ef0efe0e343f1411b80fe014c997837881d701fc1de80070502093c2cf40b5800a001c05382d90d4601fc02980ed10420ef499782470502007c4c289cf1b6a1294a2497df30464b74421824f016a02cc3848705247e076c11b8d67162a0df41b381470a0e1d14a4887eb024e1ba432283fc814f01fc029932f014e08046ef40a780fe014c99783bd000a001c6ef84af1b4a567c2cf97df25ba1c0c6da8843016219e40ed82390cb6359c3a183670dd2524439d87392a5a42942b793be80a7014c00f8889114502666d993511b2d014e03f8005000e261400f8e071b8212941254007803e011c029800715c601fe50b8004800f014c075800703a22b8a003c05315c6029c075811b06d2014c518800700fe165c25b8955219a210c422923b2e56026208dc053000e01fc00f8d65171212bc2cf88450f32222c6a440eb8236029c075800700fe014c0a791f51a7d053e003807f1432282a075c0531a4d029e02980a701d62b8a053c053014e352a08dc0530305029e053800681930ec408d4053803e011c003807f01920734029814f0192001c03f801f000a522434e859713b612dc87c867f12b647d45ed41d1a91200120a7c0c9000e01fc0a781cd954247d4591414f80a6001c03f804f000a285c4fe83870c4e0abc3fc881b2892053c5e440f19bfe47d45d840c9800e03240678053077603c40d78265304503c64e180068193001c03f80f1068e06bc06440f18062008c003807f01d603c442787fb055e0be48e38e0881e3512419f40cfab820a32029c01f008e001c03f839301e2007c01881290046013c0e680f5075a21d415f80c90e9e1fc43f987fb23aa269497884a501221e6437686f11486372ca03810902020c0c04b80d9019e1f8c121866710ca1d8c3b287e503fe10642b984ff00a50736003807f05ee007c018802303f604dc00283930ace0da4a44814108363994257859f108a1e6492294d32b620bc43a34141803e2f4c11c8bf0826f007c72c841b17c904a600f8aab23ea2cb207ac01f1772602c703840b028103c607880eb011503c6003807f003e00c401181fb1676396425280c913863862064c3ad0ce9022e00f8b36800f001c60a8007011603240948b55028a2ae48fa8ab08193022c00380c9026e03d41dd8005142e007402786a3003e03c416e83691282073420d8c39184e516c38688ad30461e64b959755280d07365a98b4d094a04ea078c0f10836053c62440f196a6075c07840f5800a03d450b414f87760afcafb854113da079c3f987050e1213f452287e70d0203a207ac0f5108648eca2d8c3908362d3209bc08b000e007c5af841b18dd03d6a248dbf18cd022e003808b028a2aea045c08b000e03240028a1701ea04dc15f88e9128504deae183bb18921294c11870d186903d60028a17000a03d46df884f0ff657dca448dbf108648ec00f983a81eb0eec63384a530461c3461e408b826e001e003808b117e0a0c07a83d315c503d60a7801f17120c74576408b800e03243518005142e022c0a780f5077a097a07ac01f1712106c6a4408b800a285c00380c901160ee440496a10f4a) (q (ReplayFast.packedGroup 6 0xcac00e8c171822174c609401d803a012c0599249009e4d140d5857b0ada076419582bf0516441c87389a509a631c2059c04b00ff001463a404f809600741e6804f00fe492495897d705c602cc60f8025181902ce08e8897012a492495895f7203e1fc43f9923b0226301ca5e8c0880ff00141c996911836322415f92b12a4e301404a865d04aa09ba027c04b182a0074025804f24920abc3f887f324764914a648c81297a31fa027c0052d2231f460d86f3057e0d6c4dc404b809602cc03f804e8167012c2b3801d079a0e4c027924925621b4417190bb075e0f543f8923f03b6045c0e0407fa68a06ac2bd81d880970e4c00e804f00960ebc16783d50fe64914a648d4a809715b41d783cd016e0afc025809525665afa027c0051a9e00741c9835b009d01ee3c38c80809702dc15f92711439007617b84fb00f6007402595c301e615b4a4094d706d21b1422c404b803a01ec2b69345035615ec0ec804b1c121bcc6938dfd2d323322025c32b009616141d281b501fa01fa025c0c5188e3124626865f009501fe6938e091bfa12fc044954a803b001403d8393000e570ca44948129fe45e415883a9003a01fc60d8c7d180a3104053c6f3070901fe00280a70de635546f180b700fd029e05380051a3a326c0a582eb0e1a0d4412e87d30691029e00280b700fe3772048c005016e353a044c6f3104249143f384e109161aca03fc3b90726052c175870d2e12539c3d287a90f4e1ef43e687db05120d2a03dc02100f6022424f407b9a4e008403d807f2b8602240488c0718fe0adc11f86f32daa31b2048c08901e60e7c0d5836929323bf41d4870f18f252f445691e512f22ffa044d43d01465174087856d29020da4a3e826d1df20684a71867c80ff01ec010839318a6492462a97cb189101ee01080b7077201ecae1943d01e602542b6948103560da41588efd018a022403f8ddf05d65c243d2977b19dd01fe0458e6d0de601fc678408b8cfe4052044d45d021e03f4a1e80f32b860ee405b80a328fa3be40d0813903861e943d59245116202246ef8e6b05d61f541c986f3298d0226a5e849a80ff08fca1a407b80424924707926d1c21013e15f83ad06265a82025c3fb0a5e4002023c0051a9d00f60028c9b1a3a0b1c3e24021800a582a00fc0051ced00760028c8b1ac61c446f780b703e1001e7068005800e00f400280210742091c00e83c52c5e01ec30782d9141a4a24155805f2c6202ec328801f22ae00c612383a1101e2a0c13a401f803e00f4467401f807a0014003802101b601fc4ca801f11f6167c421923b04b2106c12b402d856222a200ec00501b601fc0108007132a0e8400f802d003a0b640188047115222b43f989af3075011e0538031800a008406d8007132a00f400e82d90d4600b403f825307420bdc99780ed115228ac5cd401d805a001401080db003a0e8400f8031008e012c1d882d1098216d4174404b8062001401080db000e2654016807f186a02d462940478062001401080db000e265401e8b4f071a03e2018c01f000a008406d8007132a00f4016807f003a0e8499780ed1bbe49141008b9b08360e64ab884c10cb2049c2968088805b001406d8007004226541d0801f023600b416c88a90f4a1fcc01880b318a900c600280db00fe00840038995003e578c1f68dc0805b046c002802101b6001c4ca801f005a323462a87610f1100b608d83ed000a036c03f8021000e265400f8e230d4e3702002c01f008e02440168007000a26ec016807f009e1a8c018804b1456022a016c03101e200b406780c9083600c4aed8ca6819f032420d80f1019e00c457a8a170a6a03aa078c0cf0062001c002839d05ae03c4a4f80f511520a5c422830481eb00c40678005073a001c16b80f1293e00f45cb881f169503c60678007000a0b5c1ce8031007a007c5cc8db3115212bcc1440cf806204a407880cf01e904a6018804f00fe03c40948a2b1afd04a607880f5083600c42da8d7681eb00c401e8b97102e2e32078c031007a007c5cc8db31b021e241d58d74819f051401685b515e10326018803d003e2e5c30f84af142e167c421923b045902460188af6811700c46bc404b803e3684018c0910096022c295803d028a00c40118533019247d458d80cf0c7603c40d786de81e3051400382d901e22c3c1ce88a920262c02078c145035e615a067d1f5028a00f4003933d16561b7c2cf85b5108a439419640c98062008c0a2803d153e5124421923b28b62a62048c0cf009702440258005000e032416b839d052e22a44da949f108a4edc2cf40c9809602448fa807f0192089c6e640c9800a001c045804b012203d416c839100fe14b401e80f111f6167c4228799248a5d94c2580c90e8d03d607a83b1056a255207ad1f500fe007c4f8859f108648ec12c40c9a7d20bfa048c04b000a00f4003801f0836024407a82d7073a22a44da88450aca3992048c01f11120a9c2cf404b811601fc2998005007a001c025809105ae0e744da949f1436167c42181db16a608e45ae409180fe14cc025803d012203245d5981314150326295803d0c762864c2b8bae812301fc299804b007a286c2cf88432476516c00f82570192377a025c03d003e2f1c04883930282167c422884f248a1fec3a386e930b6012c5dc40cf807a051409440b5876e1c342579822814f) (ReplayFast.packedGroup 6 0x18e408c82c31b9a2e8461d84a711e5046616181130b1a565c1e480af0e564eacc3982e5173659d46da865b013a3e6a024c639022618ec0248a2d0c72044c31d83cd2bdd012631a86390226081431d83cd05ca0b542b491b70cee001423b84631e36085c0f191ab0e5601248de411382260f1ca1741138bbe5462086c37727cd03e602d842a81eb1614ae8407b800a39d2025c00517b1000e00d80230ab6043400280031c19009600d80232a82012ca9f40038036008c2ad810d000a006c0118003139a009c156960b2a5226c41bb83a903ea03d433c83e1069a0b7c03d80ed0929000e013801b004603e493980f50006009207cc0270036008c08980f90a9d044e0028113180a322c6178c7d05920bea07cc0051c1a0e34374811901f21d1a08cc005180a58ec635411381f20014bcc8d9c821f0014657878719e50366787919101b23e5207dc0052f8e333a07ac0052c7d03b6002883c81330014bc54069800a5bd2029c0051c69009e00d8023004e00be2c581aa804f001400e94892c15007600d80230ab60434002801b00460074134824713aa0e942ad80270e36582c52982d914d609dc051802f21c612cc02980fb018238b2029c42100ea278a017c0050036008c1b988c3117a068425984290be635c4470800520c637da013c0050036008c00e83a50ab6009c017810f031206444f3960b036e0b640a6855901ea26fa017c9d5074a06d40d888b713cd009e002801b004600744ea8247074a0f642ad88c3004e028c91781b113ce061cb0582d914d617e478c86bf113d009e2ad8373004e22f486281a1084610a200ec005074a0f6400e85cd2d06001c012c0051a9e3674734979f1bb9007600d80230ab6043400d8023004a1c641e5811314a61c6c4ea83a507b2156c062882d06e600741a6872b0e4e4e8c0348053005e06d40d8819b0aea14847f290e3056203b2034c3a50036008c00b97a310ee1a8436384b31df201a200ec0050036008c1b980c50342585c6b89683003a0262089c01b0046156c010810d8b0a543a012c01b00462044062801b004627542ad882d06e6279ca3080050036008c40889d5105a0dcc862855b13ce15fc1d281b5004a1564033805b03420d341ec840f0966044cb41810d0e6203b600e80ec821b022408641138036008c2ad89d5105a0dcc2bf83a513ce06d40128559218a019c02d8113034207d439b941101fd044e25a82e51fa104360028df71a7639144638c5e81eb055c03090c481db00146968d7d18a236f470a81f9016e1bcc7f34099800a34b46288dbd016e3f82044c0710c4501ee002838d079e1fc43e58d4f1bba1c7c05b829280a70e9408c810f0b7d00be1d28577099204b4523401d87ae01fc3f8923f0039009608c810f0599007600296a11a9d006e002801b2a2a00ba00dc01d2a0203b4924856d00361614012805300f641ac9a281ab0af607641958c291b42441c87381db0fe224dc6538cab07f6329203dc01b004a014c0768585249215b403d906b185101ee4998673075e026487f81db0fe2226cc0882d50219014e00e895f01da0074009801b185249241d78099265e35cc9a88d6a804b35e400dc01d2a0203b4924856d09f6009407881ab0af607641958053003601ec04480f52586497c36e95ad01950226297910680f70224379807a81eb02243a891068113389cb1d8cd880f701ec16498091c7101ee3b48cdc8037014c076802501e206ac2bd81d91c1212fc6648df30a5e006c6fe405381da009407881ab0af607642c2906b249200741d282d9036a03f4b2d8e111b6e1c34625814b1c1237f46f984bf011214bc287402581da1614835801d004a232409380ed004a03d42c2906b24920474029402581ea03b42c2906b24920e9495881b501fa01ec012834f022501ee3b08de1059e01ea07ac0ed0b0a41ac00e811f119203d4093c3d92a4e0ddcad682e72f2903d6076924901e9047e0769249256203d607a8e1080a738443b08de100f60b54029407b869e1c9403d402581ea044c3f68025217e0b5463f411d823a044e6ef82d5022504763f682330049046e2c7874c81eb153494080f482271d841c3824d26a21fcc4f48dce81eb0cf4a6497491c2d03c62b58f0681db00146ce80ed2a020072076c007003a008400280ed01e2044c07a8dd31cc63394164802481eb001407a8cc1044e3402089d5a900fd03c60028393023e374cb1d8cc081db00141c98269066a03b46458c4101e24ac4bbb40ed800a0e4c07640f5800a5d7407a40f9800a229c3fd893719d903d61648665013e0f4497b40ed823e377200ec01d01da5454684808b81da545400e84fb0ada492407c8e9d287a5174a6b948106d2043c27580c501ea022c9a2948903b9022e61480b70116367a07cc0ed0b0a41ac07a80ed2a2a007407c88c7185103e6a8a8d7881eb03b49249515003a3682078d3f10e8d03b6002801d2e1d03ae002802e81b700146ce40c99dea197432d8ce081674af40e4804b86ee590200ec01d0b9a00146a7800501660afc0258005019239da067c0051cd1032600280b3003a0bdc1388dc50b2a0f240578139016259d433c95972a4e1c0c1a08e69000a0afc1d686f3016a08fcb6a886d0f3e374a05ac00519d902ce002801d13863832027c0051bb9012e0128ddc803b012c02780b30ada4d140d5857b03b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4040805b08f10c1ea448020860b5274086428993162854b7782891f661b4c31f870b0de9060e17181831ec50c0606d81e101690bbe5e48baf17b61b545d042ed8aaa066a0c4c27100ba37120a9c18903a20e2c0a94189870e0e440c442e983ae02840ec42e3812201fa0fcc0ad03063dea0eec1dd03a20624be881f8858b04341524069859e01a20dbc0ad1ef2060e4de8183036d0aee14082bb040659e215ac06f03b107c676981f1203d098e075888b03a1098616c92a884773e5cb5841cf85c60bb417482ef1e7506b609f81431875061615a86831ba103ee09884e328a1028607d8253000606b40e881532a9a56ec16383890f3a0dc41d783b1075a1f1c05081e3039e061413195a9047506b60018007058a012a07dc09f04a603ac00182ff071e0c0407d806903120c140d6879d0f8e0982182c30910f20982180c35b05ff03ac06d4183813e026c0c142fd84a626f404d8bba85f30be41fb42fb8f5e1cda17cc5eb0086491a145cd9f02060a2a17ac585290a590a0a6c2d50ed904de09b814d0776050209bc3b1075a04da121c4d504850bce6ff809d17610bc61789175042244fa178c22b043e446a177c2ed08763d3a176c2e305d2114421c8f3c85d31154229877485c72334bf984570882480214ac2951c9d0b460249422859b119c92f42c98aee4fca161c8f526962bc215cd0fd05724834282908685731404281908e856f0ddca494257a82e0cc42fb8256856b1a0c09e8c6885570d841ac8db4854f05f482f42a391fe0a8c0b5817920bd0a8e76e816f1d790a862c5829d8a3e15dca304297a58e502400b800b0342066c1b38134852b394433f8d3e85271bfc29f428d8fe20a743f9428b9b3e041c5f1428987621b32141c6ff248d09d613a8f091e2d09d6909844d08824662137d78304de469422b91a684df110422191b284d75fc44f741c1875e28e40e042698ada1d02111d5470ded01be5b6810300de02d41118c0704d209ac2c194af1a060ef4a278cfb027e4de2135cb6d016a01bc111828884d314ac2a9855f04de33ea111cb6d04d2088c29585530abe300c1aa8c0084474d141348bfb16da040c17b8169015a088c7b78f83026214dca278c0284d34d1417b816904d2157c2c19455289e15ec011813f04d611f42799347099909ae0568b6d20be3dc429b955484d32db417b8169026233a40819345050605a465b853d2052154c0b09145197d01be05a858f28aa01bc1348b6d04ea008c892826b268a0a22135c2f702d204c45b68103015a0a2c29e826b199501be2c782690a562db408182f702d2149ca2a8139026202b41449345010205941a6828b00de2fba145ccd5013a3dba144ccf519860a0e37983a684eb14c429b8cf5268a3362137c35519e909ae8488cf684d32db4081835f00da1e3cad842658b06207212fc3ab06ae52fa091c12304bb4f6c2e241fd8cb6337a064c1fd0191086e02382db0041081e33e820726a907c6b85971a805f006c017802283d3280404d8b7c80bf16f4abd403d827e050c621400580be0014ae081e50b26142c74e839f04be0084a6f814f03e2086c04f8665007a263c0c2403d820e00f202fc281000a4df41e085930392142cae0839f1f2e2174b3a808f03624cc440083e2800b00141e0825d0046006cb0e885d0aea097c1cf9642800b008c00d8e9d00be00140a2405f9d3a013a002c023028645241e0825d039215d494a932d00be07a474e800500da3afa12fce9d22ba008212ed77905b63a74010425985d6040c18642578086105212ac4772af1093e2388039082509360bd82268497162ca2942438896150c3fe423fa1fa140c8764005800a1c7a0f2c00503c908f60028d868477001467f4239800a35c211bc00529e508ce002883a845b0014b414227800a151a10dc0051935085e0028e4c841300142a24205800a3472100c0051b7907fe0028e5483f7001463e41f9800a38520f8c0051aa907b60028c6a83cf001462041e3800a30ba0eec00518a1076e0028e0283b3001465741d7800a364a0e8c0051af9073e0028db0839b001458441c3800a33020dcc005180906de0028ce4835f00146674189800a2ed20c1c005179d054e0028b94829f00146a2414d800a34b20a2c005166505060028e20827700147314137800a358a096c00519b504a62ae84f4824f002c00b866f245d047e77288d9220d04761d898348233161492b80028093012431a86390226081431d8119023a565c1e480af0e564eacc3982e51a4e047c70282c303f2155a08fce0f0586196c0fc9160823b18e4089811d182a047408c80490c6a18e408982050b1a18ec3168569023e4bb494289230cf2008c69f8127249e196c5bf82d32c9a1e743bc84a70d61049eb8487a50f3259345bf411f818a18ec172865f1a4a34bc1698fdf094e196c7f88ff708ee1ad4750875904361cac7f5411d823218d431c8113040a18ec08e811303f203149278fe8823b046402486350c72044c102863b0586047408f92ed23124eac39580051246008c9768679078646240fc812705c20e74a4c81e50666050c1ac86e0824f07e416191610cb6319208fc0c505ca197caa4411d823218d431c8113040a18ec05b82c3018a047449180232e121ea43d387cd0fb611ea08ec0b705860b94aa441198ad23c4c31c863b1bbe044c68b80490c76) (q (ReplayFast.packedGroup 6 0x4d7c2358a0882b715a40ad836906ca1cc40cac17302ff00147b2816082e704c43ee85830e0d056e4c4863b0ad21ceca0d817324fe056cae28083282619f20adc173077e538493f80ad0ad21cec4c486350c7603bc0bf815b2f6e032a0bfc173077e53840b0840926be118c2a441738c6a5a042b4873b2836262433e415ba902506c1df927f29fe52643398e4306f6515437b857d0c9e0a6c33e40d983d226f464940678c52019c2c592a480e703640398e908297176c1814147859e051a0a4c2c7059e331a0a3c2d3057a34ba096d2c3286e0684b7e4113949a044c0b781791d89044e828901902e63ada044c0890906004a063d2a1273e0a92042c103020a32aa039c0dd01ae3e72037c0730025014e24081cf002501364c880128077107c009402987f6004e0098df3009a360c063803b005251bc5de404d809a00ec0148bbd018e56ccb268e26809b00a45de803b11a60a4c029403b818e01bc01d80851b8500ee029804d007600a461285150622044a042c98f010a1e5a037c797247e4bec6e1404d8f2e48fc02683170076079403780530a2a00a45de810305ee00ec089c131206101be02687970fb231740378e39112a370a037c0530f36208c0268c5d102a51ac62d404d9b86014c2c5806f00522ef41c887a1114e1e6c3eb87910076154c0f2810306a6096451181df0dd2044c09683c10a4e5714a3081390fc205fc98a806b27820a7402680fe825b3184af08c5682271e6c3eb8029177a0e4412c835302060bac3c887970fb204f41da8345042205fa042d23f010903de462873e818f00ec58e406f80522ef46e182eb007607941a9971f007607943518797247e00a45de80c725f6316c2e5902f00dd031e01d81e500a61e5c91f8515010b4bec62c405fae9a5d8201dc03b0ada535ca40836900be1cec3a086c50099017e01d856d28fa017c01d94d729020da401494890d8a509414380ad1eea3e141148f7a80bf520401d856d29ae0da41cd94f906fa0efc04294890d8a117c4c0873f2746017a042c03b0ada0da41208dc329f20efca8886f9010a38e4011870d222657fc8514085a9f20efc01d856d29ae0da42c594610aee082c042829d0a461cfc0ab92c8810b1c8c02fc5c52d8e0c9c01b88aa807700a45de803b2a6a1e743e3809b047a0e54a40815b043500ee183812c8057017c19d8720805300ac014808500a650f4a2e803b05ba56b403e800518b2606c2c294611b86008c0b3801b029658a40f24085800a3164042839f0052537c00280c5018d0216014839f29be34d2016cfc905ea415a014ce370052014a015c0131be500a60098df30b0a00b41bb81b528720dfc351802b000a0efc042808301ee443401482772816431c356910881ef1a8c34c90a2805b1a8c015858528fa00b41cf800528ba50f4a7083e5032a0214a2f9643119220042af9772810b0ac404a808501ee38bc1128c6281ef19fc3519658810b1a8c699865b05c209cc886402d80261a8c6f8865b221a19cc959827305a6431a015c5850b1a12d42d640298cb6197466a40138052004c3518084805300a469a40138026370c015802d01ee07941ab8bbd071600a468983cd1a460c641e740f780a61634014856d02920f2451393372bd621342d786371f2e241403e83f4805b00a40428d3c8057004c029924901ee0792014c0530026427401581bb005a094c014402b80563162016ccd70056014c1e68013213a00b45de81190226097c0a38b2084bf0ebc9a88e2482270f34029811918c22adc1c6825f0fe649144868c56805b00ac0098053005a4274630971918ad00b60298013213a54a4011802d02261fc491f830e822727740898d88805b0ebc1c583a1061e1e9491f87f1005a0f52089c6251b8500ae0098053078a163c05781130eba00ac956893d221250c410c90b28027004c71c432d8c1e1b9c4c1425f84be370a009c01319ae58ec712401380a60f341968bbd003a0794040801306c201b4197c36b1da9004e02983cd065a2ef400e81e5074a0e3419787f10fee48ec3c28dc3123e516c0118013059e602435c88810665004e02983cd003a079400992b31a4602544a992bd01625ab2199c6e900a6008c9ca808118b601b42a98f5509a63cda197c053079a0cb45de801d03ca26b46e1432d9b860e344e983198fe61e6418c432ba4822c52192c2e500260b9a144c35707620e347d68288863b154c4854319a91a3892189c35111cd0c4607e945d1b0903de2c280f7295d0c0e4de8b9085fb10942e485c70029005e4de8bcb0136338200ad2c3002a005c26542c186b2359a15fc57d0b5507461b0835f03a10a1e17e9556848b0bfc1d785d10fe248fc97d804e812303ac06d8091075e091441487f1247e06f409e804e848b0afc02341c181d6000a0a4cbbd18b23894b2687972e5e34d207bc1470b1a548c2a9802301ee30dc295838d1b860d5c1e681491a461a5a0a4c38d1b860d5c1d58c11057e0f3c14387f4828f3c4c2a980231b860d5c1d580f71c6e0e344a6935118ad02166e183b31c4a0b0471b402998b238dc2d88cd680130ebc1c681c125060f546e591d5134a1fc43f98653247e074c3cc81bf280e05240a38085005200243b7876b25c6091424287bd0fce1b6418187ba803b545400e42c185824a0a186c4111cfa103a031c0632d564eecc2794e28613) (ReplayFast.packedGroup 6 0x3ac011810b24e60f1412380c72b52520411c90cb219e140c280905922264eec1f8868f04fe18ec35d82412199042e93980eb078a0ac4011801b290215bc2b3837500e208e4085818f0e5a065c8898ebd0a123b62085ced50326408406780db0216012a0c1c2c71991057e1698e0e81c30b3c1b48e0881bf0b3c1698e1681b34dcc159405d818a030c02e8526817f09cc4ae40a786120222045c0d901d61a8c16d82dd011602b405389bd017e036410d80df05fe26f40f080e081bf0ad40ec81e506d21ddc1ff81c281b302fc16e80a7011602b406c80df02be4d1403794d703c9057e4de8e97268a0a6a06fc0bf0962029c16e808b015a26f419c81e52b8a0b6c7cb97692b7a0f04a7c8135096215b41b488aa81b3571416d80d9096208ea06cc5272b8a0b6c2d7818d218502fe06c82dd014e022c4de80ad01be3a3416e80bf01b250cc92685fd02be0644134415fa68a020205fc0bf05ba029c04589bd015a3e32070cf75287607bc9ed8f771f0a087c74640d985ba022c16d80c5015a060a05fc0bf0116036205fc0bf01be0b74053808b137a02b416d80e103ca0ce474684b12e164d842d78f630aba02dc638964f24ca2d52070c2dd015a0cea06fc06d00e203c40f240bf85ba03ac076808b043602dc05389bd015a0b6c3df408b814e057c10d80eb017e07940f4808b00460b7416d83691f32037c0ec87170385037e10d80b70562038205fc15f01d6086c05382db056205a40d680b7037a01b400280df01ca025424e8df9224e1c4c05f80d2837b086c05b83b905ba1e043c1923f0f8606f409e88ef038506b60f4815f800a0b74a1e802f303656b49ab81e500da3d94011815f035a3af2070c09f2cc623bc37487c930b61dec14d807101c1029e05381e506820b7416d82b1042e337c036833d015a2f241ca809b066e3194ae290c31d190cf6002943d018a319405b833c814f085c1a0833f05ba0d14ade83c129f22f2466f8dcd1c9236341ca83b3014d0d1616d80c518ca0b741a0833f015a02dc5e48cdf01363d8a19fc58501160cfa1a0c2db1a7d0cfea438022867b05a403693571d350cde05b833681b30cf40f282dd05b60364056821b067212c42a881e500da3a34861970b2b8a3d8c1fc88931ee204fc60a433d85ba0b6c06c80ad04360cee078836929ae15b43628f830e7e3e1412f81fb1efe511c746433982d202040378e8c866b057403794c286530e6c1b1893a864f087c75e43198cfa51349aa430fa91a393a132c5af04ca11b42bd93c283230ca418c8039081e00040c581970322230492f8023061e416a18cc19706520c9c18c433393ce521a198d02309b10ca60cb8001064e06440b485af2212441c818846d044e439a193c001032e0c9c23b85ae864f00040c581970e560ca42d589e708d20c9a194c58b309a0c9e82d80228643497c18bc31721da43f410890e08633441c873829d22110c3601c830c862f0c5c12f829d21b50c5e875822521bd0c46a43857713ce511c9f6430f8e4e14fa183cfd31f9e08447e64305a1fa1414830430397924d445ed42f78b1616bc9a1846526ed0bd62c585210aee16aa175c2a919210afe2bc82be85a3467c8d38211236508fe8ce825f2331042615e8d2882030dfc1bb8304812f08fc830400186d2001c04b8001009d025e07581ce80030f3407581530096036c1a6806b05d6264c3fb87b70fe649143cc87f107560b3c7d987ef2b62501c4b687e30c8604240808097000208d2164c42f0c6108262178208856710bc20e4013889a004a156c62f00250a962278012853b112c009407180e2004a14dc4a100250a4e2568012850f11240094281888e004a13ac453002509ce29b801284df14bc009426b8886004a131c4410025097e21f801284b310f4009424f8876004a120c439002508f621b8012844b10d400942118866004a105c431002507ee22b801283eb115400940c7a576031a0f4c00500fd078ea468262824f0e9409341dfa83209aa0e7c3cd0005022e140808a839b17c4127413386fa04ca0dac585112e00d49284195a4be613404441738be22142048c01304ea4b541374019812254a4294855300321c64a2794610b5e0a844f38065275a4b2439b93450e0102e622280128123024405c80208123449401081950e32444c0b980190b221a34a9180c505c606d4048875f256a4adc2eb8fbc81233edc0f2809103c6041c0fd41b583ce09140e641958b221c642ad80212a4607d406282e3168a0f8439b8fd51f8e087c7e283e71d35006607585910e32154c892819513b201240da85a705920acc00c41b58e32154c0ca89d90bb2012425a41959246154ca9485d905ca0ab41bb837d2a5216440ca833106521cc45a29308832b0ab41bb837d0aa617642948719032a2234168873e832b0c8439b80490c2e4b4a0b9c923000d057629e801280f718ec23b867700f5056e83985030a0241d2077d07120e614148d440c9848e0e741df8382805700ac4c48569019203bc276847e81df03bc21680650e7e0da41b2817f02ba145409840c98e820da41b28194805715a431d804902b605cca6b846b0e466184a40872b277626240da898f30e6570486b927f0056032440241b58e461cac4c481b529f261941df8405018a032a0dac72b2776262486b867c82e71c8c0bf856902e6263c0b084090b06))) (q (ReplayFast.packedGroup 6 0x35616c8247096203ac05889df009603540ed81d702760d6c08e40d5896201cc07581532b221e643f982d9048e02c44ef80073022007a066c4b101d601cc0f281d1019a07e485a82d90d86434c06a8f7b134e4d94136820681ab07940368ed508da43242498216819b12c4070407f800a0efc1334073896202fc03984b100fd0296948839f048e0294064827703e604cc2e097a880ff517c03f40bf857a011a03fc2c7016901ce258818c80d3091403f40618c1620bc0ac8962807f1cac82d4031806200fc030818c8063021c06f8233006203347e580d5219900c606f80cd010e00c450880df046602fa018c08701be08cc034822d056200c441f80cd00e500c6119800d00165edc018836b2ead037e33b803e817f02fc86640ddae9a059a066c19701c102fe066849d03b200fc0ea80dd306602fa066c0dd1daa00fc2b480cc817f037476a403f807e034407881e500de3b5405f829b01bd02fe084803f017e079407882cf1bfe2eb41cc833481bf00fc06880df03ca01bc76d4109807e0dac08480d101be07640f282b1140e16140378f191db603d4a6a829b0022061475e4109807e042205fc03f017e042608c80e181d60daa05fc0d1007e079403780f1065e157c06880df03b200fc0f2806f01e20ac437f80bf00e63c8cb7082730d72008a05fc55f0b06037cbf680bf29aa008a05fc03f03ca01bc06880be81bf034401f81e500de046425980df0abe0dacbf680e1004602fe13982b1300a450494c93b90e5602fa070c55f2fda1bfc2c182b10506130c35c8a0905f205cc18d94430492057c0a486c9137a391a06fc2cf096a064c259803f023204240f2806f01a20ac484e80df0046038496592d52fe2103c364800b2d56121a070cdb71bfa384401480e10e1a1cb479a40df896600fc06f81e500de03442a98f5482130b3c70440df859e12cc01f811903ca057406f827300460dac084806f01a20ac41638ccb03be080435f8f650659046601f81e500de03c40688ed4821b432c86682591da903c601f81e5059e0d646db40e182ba07ba06bc2c326960b02068c03f010103360cb8232810f065ca7e803f268a0502030c4b1028100fe0438061007e000493a9302810f00fc8af806181e2000407094fd007e021c03082b10306046435d86bf01a2035c066818f034a0314b9381c31e623d442498149021a0fc20c7c2b12532500c1548ead1d463a7c14281ac81af034415881e92532500c15481bd1d15034606b80d1031e004c0f594031ecd063e06b8ea91f4a500c0ee4119810e063c06b820d03520462106c01303f63e9a0c7c087031e08060858f5a83df00a479841eb81ae004c1318fa283bb08f47d441a981ae0a947d241199f5e035c7a7410b853a3b5a078d4fd028253f4085800124ea064407094fd007e021c15880f10d6e1afc0d481192c2e08820d4c6bf24ea581c7578833037a0772078c00124ea038415882792c0e3abc0f581bd060d021e043810b25960ac413c80f111310466494837704c1021e158956302164b2c13c406180c200fc0708087023206960d280d10351046608c808701c2240c18b41a98562287c0d2826301ae3da208cc08700c200fc0cb94fd0232000415884b5035203340de82a91c8e07ae4198247058906a60708306834b0ac450f81e9019a3a941088ea2810f01840cb94fd00020ac494c8087037a0694261925f309a3aaa0d2c19729fa03840308087000206f494c858309e213bca0d824b24be0832043d2990b060ac4310836f0552162c26182230bd501860cb85830002021c03092c3258a162c9664087816200fc0cb94fd023203840008183018a49d484e82cf00e206940f4809d301631246da8399010e1e943cc81a901fa4f0c98b84c31aee0c4c01141e99d263a541088e98834b04645d7403f832e53f408c8001034a065ca7e8119007e00cc9b2807c83bb07748009007044a403a0eec1dd1ffa0a7480441dd8422097c80141ad821200a41678d24807f00fc0cb94fd023203840009365037a03441588767035907661588fd0835b02b40d68edd03873b641088ed6837b0b3c32f403f832e53f408c80e11d36037401f9365037a070c009826303f63ff4963900283874004152823d201e4b1c80341bda81a20c42de92c1037a403c1359006837b098c0fd9008807f402c009826303f63ffc802900d007e50020d6c24704624d941bb96de832f53f40c6c2cf000d0386070836901c20ac4041401b8036008a0a3d0f5054a4372078d7b72ca503862b68567000203ac00181eb01d60b3c0ee8200800303840a3818d0002065cae280f10475065e167800103270af46934109859e0422070c193028e06342e68001056215b49a2906b2b7a15dc070868b004609bc0c785892259064e000818d028e15b4ade81a1268a064c15880830046538c16782b1021209bc24441938aaa4a320a3c00129fa051a0c7cedd01ae3e0a0c6c2b1290208b4000c00103070ac4a40814082bf0b3c16982c719a10506167815e818f0c5c021825a8003270400082b1018e042e1678182818f15b42d79345078a54fc12380c72b7a077c4fc831680030f14158927302165204ad4802300d2091c063818d0bce02f4000872b0281000600082b12902063c1fa93bb0283444c16781410e1a08020c7c00120b6025c95c83f2831b0ac4939948100d2) (q (ReplayFast.packedGroup 6 0x1209dd4af000904de95e80048267225c0024127a672001208bd3450009043e33b800481df162c00240eb8b460012072c5550009036e2a9800481af160c00240d58ad60012069c58d000903362c78004818716bc00240bf8b5a001205ec5ab000902ee2d280048173161400240b38ada0012055c0ab21d2084486e40ab848202e486d40a3833a06440cd407ba6be0012039c55f000901ae520800480d3093c1358f4a809f0204025c5690009011e02382c28077433c82c85032195008623f803a800f01ac05140058042001c045948101d600140a28021000e022c039804b0042001c027839d29be02fa027c00501d6051401086a3009e0b1c15a404f800a051403980eb0042001c045804b80da07c2002c007000a012c17180c50042022c351804f1f923f44068807b2c2e3f5410c8fc68097001c89d802080234a6407f4007800e00c4010838d015603ac11c83cf0166012c0e7801100d102ce3f98799016501a603481448167523410b40ab846e0ebc1d683ab040a56a40f340a39d7a4f4c4e3406b80d6271c0b882a6813f5f3c960401383f6004c8fe409b84ea090405c8f2c80b3035402c408d8aaa0c42038c9bd19be026c5e440618376045c05b961f1a2d01560669860804f5454013402d876248cca66402580de619a00fc08b010500760ad80ee802b01c47724011800a004400a801d0b0a009200ac011000a0702008c01f01d6007c07a83a328720794002805500c2005404680a300224af40588031216a3b4c0b8802c80230014008803100aa42d4769817d00de15a4896408d802a018402a801f01ea04941d194390b0a079400280bb016602ac4b190b51da602340be8516802b007c503806100aa0e8ca1c801501663d944b1401581ea0c7c18a8323024a0454a3483a30b0a163c497923704ae005409984b4802b16149a28f650d7e19a402680150b921092030c055003e030c9708061140e1cd49a28f65129e0134213809e80c3007c1d1943901ea045400281250186018416f826d00aa0c6200fc1e5000a00c400f80bd00de0dac9a280c3216a05f42b490ba8187001419240bd80aa00141b580471da9007e0028031003e07940e8836b216a01b476a808126ae00cc9ec83a504da1714147863b05c902ee648932b2559011e1b080d6803f007c44b92b30166163c2c2878b016204e407e805503ca0014018804701764b8429581810f261e14072849d140d02ee9a2806e808f0b9c43e401f8042007c1d281b1245e161cbb98127294a013c09b80d305b2030a00fc00503ca04dc16f83c5009e02ec00395a9000a00c40e880470fe6491400f40bb839607142ba81b31312034a00fc0bb017a143400f80db0762441408792f703fd04de00281e503a200c41b590b4826715a42d540b38b0a163c0594123a31e3c3c135919480ab015402b89891082225a02ac58f257a072402a8377294901ce039804a823b098c12f82111da642f49bf90b6823315a43a0410b85260a6c727405980b247da084d1a1235608448db410382063b74873823d21d5040e0e1801304c6436a080c10123e23cbc13191e882030404009823d23fd040679c82111e8903de627813d1b7503c676b82811dbd03b675c824f1d69039e07680e7050e0a0479240eda3823c8415291d281cf3c740fa91c281c70a1c87040e1a1160a1c84140298052437206fc065266a059206cc7350c95035606a820b04b23cda06acf43050e47ba067c58b25322e9c9f640cda8d61cdc29f84c510a102d677290e7047a43c2052c65d03f90286a328e4e813f1b7495e4099828e3b6a042c08516d9025676f810b1db9017e02f809521c2082c87640958502093c86d407f8aea15dc07b407382060bfa02fd0e921ba089487a40599e9a08f4903405185a208fc112829d2349013e2598003809e079425880eb0006022c03986a30c760164002805100be01b403f8301212501fe9ed8f1a80a3079417180c51fea01b4750846d08ea11945a196171fda3fcc7f78fbf1fbe3b44281860900a2036202fc00500fe1adc05240598006013c0f284b1011601cc0db8059012a01b41ce80eb1ad20dfc0808ed3006e09f202cc003096201cc045804f03ca03ac17f8f79134e017c03681e51d66040c025404f8006022ca40400380e6000c863404781320162001c047096203ac050800303ca0744039800705b21b0c04c804f11a256a4a9180230aea1a5c1ef81ed037203b4332909e809f12c407580730142001c02382d901321b1400181e503a2127402787f700b308dc1e7404f81d607940e887850f6e01b4073836b016a01b404f81d703c208d40fb8122808f12c402382e30a21011e25880a100e6001c023890501d6000c0f280db003e4414c0480cf0dd2158c17d87030a81011e25880eb0142000c0f281d100e6001c023806d06d6013c15d8f0f00b21b6a050c4b1042e12c403980cd01aa001c24e804b01d602841a68153013a56443ce87990f0a1fcc07183cf0162037c1d783a9046e1a44ad482610371035625882170962035404e804a81ab033425880eb01aa03840d780a103b5038625880eb019a0354174835b03f103562588073093a035402580df800e03ac06f878501c602c417180e101e21fcc3cc81e3042d03c61f580da81c3371409b40df8f3a1fdc0f181d7055e053a06ac4b100e6127406a880b0095) (ReplayFast.packedGroup 6 0x754010404380d2004c03480050046238c039804300aa103a021c7372596002c02192b900fe0bc402c407f86ce451c496826f04be098c75c8ef3061605f46cc407391c64b2c39385fb093210440a489490572139c039826b04be2572039c2b900e608ac79d407383be07ec2828ec280d306443a08069007252a2034c0050641017e04d80890342019442c401f8c3a0baa002c087028e03bc0a0801f000a055c08b80e500be01a4960851d0b9216f403f8367036101a600f805f000a03bc0728117028e15dc5d3814103de008202fc0e5018603bc0a08193022e0a5c3628090803f001408b80e5006e062c25d84170186007c0e781ad0062017c30c810880bf105c18b4005822e001407281a1022e0d9c077819301ca05040e081bb03a21c6c04f404f82161274087404d893a011a025c49d0185011e06180298096013402380290e6a1464027404d80521cd40258519009a020c0ed405988023bba026c073009600a439a80470a32503c39680db2132020c034802300be01342848f3904564802027c09901c603c2026c08b01b1011e02580db00e603ac05d82fd008e00a4396911301b603cc011404780521cd402580db016601cc02781d7009900a6023804b01b602cc0f280b50172038401480bb00b20b34073817101e23b6a014c02901d602d402580db00e60bf205fc03d1bd204f46424029817e02e4070804b01b602cc0f2804700e60614011813f18e20a6c01440b98096146c05a40598096036c05a885908d202cc0f2805900e602e405d96fd091e043482140e181b60384025984d0169038605a80470096036c039812301c203ac05d82fc824702d406d82cc816b012c023804f0169043614d82aa81b30774761408b83da421c0fa9084808f012c06d80b300e613a4023808b01b103ce148906481b307944c68198811711f42074047811603ac02580db016601cc02380d93019011e059804b011603ac07984e900e6506409997f10106503c02c80db008e0434006800b02c6544a086c04b00e6103a023c1cb026e049c0af837d056e058cb7b8c9105be011c09140f3807224e2076c29902bd03660b181c703920f147cb408b8106012c039940f00b202cc04581cd08de0364023810c811702cc041804b010207aa041c0db00e6012c53840598096036c039805914e2022c027817702da012c04180e08117016406d804b3099020e041808b009e05dc0ad816d0166036c0f2804b004600f403782931e990166027816d00960164027817701660794076846f033103b60258073281e013c0bb816d0166036c0f280ed00861a7c209873902fe03cc262417f82624c4c1cd9672809f02cc02741778166012c04080b302fe05b40258073003e05dc09881e683d303340b0408585161974042417781b602cc4c7816082db012c00f84b482d7118463840ed81da05b4821816b02ee096483c41dd9d92093c762416d81da07a4821816d1d92093c76140ed81da0774825825920a507bea0780fe83cf079408581e71db5077607681dd03ea4122034c069242a3d6412c920c80bf036c02f80730166075e0b1840e80bf146c02f40e183ae038415281f5210102be05786bd2f55038e04c81f501c507b612c826b211507ae0f681db83b607ac12c8f5a83db485c903826b1e9907ae12781da83d33c8478f824f1e4902fe06680be83cf409c0bb90cc83c702e49b241e18166068439581ba81db03b475b406980d23d040fa920483bf077c7a0825f1eb1077e13181fb24190776135824f1d6d076e90781f51e850766b7e8112812b61340814013812a004c90e82a523f5024e0498bdc83af3b1476082811d910716080807b11c5040696a840d131a103c2de958b00a5026e080809b02020714798820b1e75075634f81a2838b040412c828723d5031e07284b50185024e33f8b7e80fb42bc85686a52161015e170826d012500de0728057006e030a02bc0e501de015c02d81b90aee02f201bc1d5032203940b4807d00ee00d401b80c7208240fc822938f053a411a063c4fb018e432412190ce818f43449c790ca806f064403e8037018e4a649c785c4818f00dc84b80c71206083c85340c7832201dc07280c680fb01f42328477038a43b40ea90db02d213ec072819103aa061c0eb807d21d617841218209106a218410e9035167a5aac301904f05921a941178229209a40e4a76903283af46fc8e491cb048641020e2c07d01ca07120eac0ef01ca075403d821527c50756a0b8a7b212e075453d8191219507560e68a7b045243b20dbc0b71a7d023626181b6800b02340024027804e0012067c0cf0009015602a800483a30bb40024119823200120e7c30d0009071617b800483870994002402f805e00120e0c2f5000906f6a3f800483770ccc00241b9a7da00120dbd3c30009017602e800480cf019c002402b805600120bfc17f000906d60da800483630c7400241af857e00120d6c2a1000903ee07d80048357145400241a9a8d600120d2c55100090676a43800480930124002419787d2001207ac0f5000904a609480048237046c00240f381e600120c9c1ab0009063e9248004831b4a140024183a0ce00120c0d519000905f629f800482bf4ab4002415d8bd600120adc52700090566c30800482a7535c002414fab8a00120a4d5bd0009051ea308004828b513c0024141a8aa)))) (q (q (ReplayFast.packedGroup 6 0xa007c4b5008d00160778023008e03ac00280330086003c1398024801f011c07580ef000a010c0668161001e119402b400f819a001402180ef02c2011c075811f006500260298e78800b0024077800f003603345aa8009019a312c00280ef00460b541c5803907622dcc01694450fe21fcc3fc87090e0a48ec3aa867b001200a40778023019a15d42bd80e910fe1fa425f8c708073034c066800918f10016066800f000a31dc004c00f01a600e40028e7901a600e4708803b01de034c01c802313ba0b543f887f3247e1e64af180092a6a33c2004c253001100ee077800f0036034c5ee8039877a003c06680390076013c02089dc809f03bc011932f001e006c5d040418fe248fc0df8139002100ee0778023265e36da01cc0ef00464cbc00780051bbd00de01d81a0806b07940278112801f03bc066816100ea003c01a81e50052047a01ac01508ca011a007c035001e01d401480ef0aea15ec01b925f1f42119413d80a6806f01d40f2802901de033406f8029000d00d6007807503ca00a407785750af6186c9c7984d08ba4a9427780650e62001a007c07503ca03bc066800f279211f401a807a801f003c01b803900ea079401480ef0082059409696fd254a4a9c31a873c808303340078037007201d40f2802901de0054ac2807b2dfa4a94953807c807301d403381e5005203bc06680f5024a045442493c9000e005418f804708c603fa01bc00f00a601d40f2802901de0334069803901ea04541918849000e497c232804f006e417201cc00f00ea079401480ef019a00e423e9585260201440b24039805200e41518323000d00e601480ef0081003e03a81e5005203bc007813100b600e2020c04124bd016e066807f00ea019c01480ef08fa0194a1b92a50c6a030c23293ff01fd003e0f280290aea02041a181b3001e01c4151400f80ea016c0078078810301fc03a80ef0ebe4a942e4896080ff01d401480ef00fe02043af92a5254e01f4961408180ea079401480ef0aea0d0c0d980710546497c9c78fa108ca101a03fc07503ca00a4077813100f601942169437254a01f631a873680f700a4077803985464d2492f8465007101d603a80ef004600a402b407581de07a2039d0f3204e05ec866407181de033429d403d80ae008a006c2d5076228ec6e64003822e003401e800280a35c2c1fc403d802a00a496a84990e8100de0118037030a00f43b093508073043c00ac039002901360298e0e80831194061403983220202019c04303c9003e0078033036900de42980f6805f06dc6324027adfa4e2a009c029009601040138029005e01340c880290082009c01781690026464a017c02f08da42e2017c1910082009c014803700e646b48d7802f04be00e420891a30b7a03e201bc041004e00a401b81cf082e0142020c005008242e423b84b480830014027403f88ee011a017d1ad233646bc8c8824d2075009e0c3803a802746348ca8227206d004601d8005005206840cd802700260ab42ff8011004600bc395840320b500be07f885b012d004601d802903c200440e04027804e00fc0a2803b005206840118041005e030a020c02901fe4a6482a809704563b9201fc029035200ec0cd812103420d9c002940b28364fa4a3b949713c6057494384c52542008c880807d22260c142828326804f00ec01481a106ce066c01f81e103824a6407f83f5287e01041368027026a4c44065403f807600a40d083670336008c00d97cf008e00bc01f80ff2836505c39b92a7004100fe95c929920b500be0148463007d004e01d802903420d9c0cd801302061cc40f08859005e0564be74069807600a40d48019031e06840cd910720ca008c1b3850500ae5f3c953911280ab129c04e94a1034d00ee0348055008e119423b819101aa008c04b803b01460464a0d822920a901a601480550046497c02bd10721e2140c832405581ca00dc0ce84170595010e014815300aa01a400d8191000a008c039846508ee010c1ce839b27b6015c03880ad0ce63e0c7d58503122214047b993bb2215010e034807308ee11b403a94810322001449d82d7040601ec021811880f701a40c896772902001449d82d7018a070c03d88f902d501ee0b48fd51f6e3f341138fd280e7001425a406986d201a202bc0a50141015602b80e506d2015202bc0e5000a01cc0c8873f0e362cf402b832904b9015e039807b00ee064401b841701ca06742bb81b902a222f4ae0800529021cfc38d8b3d035e49fc06280570b8901ee00280c680e70da4039406b88b601aa039c0e500d306840d1800502a600ac25a405981262f6a02ad48102a6001425a8255034600ac0d0404da176407c85e824d216d000e08b80290006065402a400d822e00a4001800500f60794080804d00aa0164040800c80b3000c00292c7271e50240ec4055822e00a400180050102026a029c003008d010ea0d85c4803f000c25a401d805202f2001c00503ca000c040806f1dc9003604481c500a5002e0b58105020e2d5405b8b76800b045c01480050046011c021805926da003496a81490016030436286bf2596503413c800f26fe05cc002984d003e059c0cf872b0039007e36286bb00aa007c0888c9080b301640688005008e010cc2686c52356047485d4059800a025402140558d8a5202021c00500d2010c39f874128e2) (q (ReplayFast.packedGroup 5 0x3f41a689b680372c54029923f0fe21e943cc801b13ba0c3a00dc00300170134b8c8dfc8013003400480110016011c00c801f1292012488480632166160410e93dd21b1002e0058139001231e40018e11075e5ad44ee400b8006002a004c02500a600340048021003201a4727809d1f12078c06e400d80a6003459a80370036002201bc053001a2f6c0168003009a014c1cc8b35123e00aa006c053006e000c0f2800d16aa2ebc1de8302801b000cb8c8dfd18ca0b5446b800c806f079400d8e512e322f7200dc0530032008c0b0801a8067001401940358a62008a00ec005003900ce36e9437038d00be0aa8016803713ec00d402d80a631da015c0531bbd00960298bda804300a409d4017805200da007c05305c9002e02982ee800f035c1464003800a010c014818d00060d341b280070016053c0ad83c1035657ac0d780fb2c3a058cbd995c700ba02a400780c91ede052c00b90bf0255002e00281410015006e83280bf030a050c09f97191699002e0028029031a000c1b28043002a0794003813102c20a8c02384650079001e0028043005206340018365000e04c481880050016010c014818d00060d94003801503ca045c27b801b134e069405e945f08ee15dc33989bd27b602140678fb11f22084c7c5401b800e002c007c0050086000c1b28029031a00540f28131022e517c33980851201002e0028043005206340018365000e04c400a81e5022e002c0a7815b07822174861808f001e13dc145865b1202510433997151365003e00280430006002c0a790c3005206341b28007026207940368eb0801700140038019008600a4001801503ca045c1b2834d031a003c927800b005e01b4169806100aa2d52007c005018a000c00a811700321a740218029031a0d94003813103ca003c5a1812f0036016414a809d1d163db40bc8f5e80373ab480881791f71003e0028003002a045c00c869d008600a40c68365000e04c40f2802100b20a5404e801b134e00d4014800f038100867e0901102de3ee200dcf611eda05bc7af400f800a000c00a8029008606341b280070262079423282a2800f001400180150052060c003854b037a1c9c22d815c800f0014261818301ae000c1b2801500520634021802b09e60234393806a800700140a080050052000c3a0818d0086001cb7e84ed283613e401092991b8d001e014803302ca001c021800f1686430c0a7400f80524d2401940078052000c3a0803302ca001c2fe8003000e16f459e85c4800f00a41df80031256227a001c029000600cc003803f02c9001e0028029000600ac0198043031a5bf427c80068007003c0028029031a) (ReplayFast.packedGroup 3 0xcc40948e58801b000403b80130236003a005c029002a002c0f2802f0066004400e80d7220e007c4c680aa801700a40258169003e002a003c0030062001a005c00500de0054014818300e6009c76d4007801a002400180070015004600281e5003e00bc0cb810100bd001e1c58b730fe61e641d887f103a648ec51d80292b6203f400880a302aa008c2a0945b0e0a1d54306802b0cf603a400387e7097e3762008c1e505123732006c053001a0ec4181400d80062eba004c003002e2ebc004801716aa0034012801105aa0e3409c832b16e5005e004800d002e00b4b8c8c64802f000c014801b027200440518017009a))) (q (ReplayFast.packedGroup 2 0x2fc40d48019220e00d45f1400b8012000c00580310019003e967974d1f110036014804b0006431c00780530006057c05888571c9e0aac036814c801700a400480070016012c0f28001218e000c0078003001a0004014838b02be046c07680b1053e215c0c08175134a0f5437487f30f3256c412880fd008a) (q (ReplayFast.packedGroup 1 0x384401480030352006413881890022441c011800103ca003c29882f28017001c004800b001a2f74008c003008e02bc863400d80a600a400082d503ca) (ReplayFast.packedGroup 0 0xa0004014818c8003000c00480070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36219 : (runProg 6 (evenMask 217) (s36219,get4 s36219 0) p36219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h46 h47 h62 h64 h72 h80 h84 h91 h102 h103 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s36219 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7130,(R u1 Z7 1)⟩,⟨Z962,Z4528,Z7770,Z962⟩,⟨Z1735,Z5215,Z1735,Z1735⟩,⟨Z2574,(R Z5719 u102 102),Z2574,Z2574⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3842,Z7354,(R (R Z192 u72 72) u84 84)⟩,⟨Z1148,Z4689,Z1148,Z1148⟩,⟨Z1869,Z5297,Z1869,Z1869⟩,⟨Z2802,Z5849,Z2802,Z2802⟩⟩,⟨⟨Z465,Z4151,(R (R Z7470 u16 16) u80 80),Z465⟩,⟨Z1316,(R (R Z4993 u91 91) u102 102),Z1316,Z1316⟩,⟨Z2197,Z5502,Z2197,Z2197⟩,⟨(R Z2997 u126 126),Z6809,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4352,(R (R Z7617 u64 64) u128 128),(R Z587 u16 16)⟩,⟨(R u93 Z1493 93),Z5108,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z5607,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3392,(R (R Z6938 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R (R Z7191 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u20 Z1000 20),Z4572,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1800,(R Z5235 u91 91),Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z5746,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3876,(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),Z267⟩,⟨Z1190,(R (R Z4913 u39 39) u103 103),Z1190,Z1190⟩,⟨(R u8 Z2043 8),(R Z5431 u91 91),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2839 u103 103),Z6736,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z500,Z4193,Z7496,Z500⟩,⟨Z1348,Z5017,Z1348,Z1348⟩,⟨Z2237,(R Z5531 u91 91),Z2237,Z2237⟩,⟨(R Z3051 u91 91),Z6831,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R Z616 u80 80),Z4397,(R (R Z7651 u64 64) u128 128),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z5130 u39 39) u91 91) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z5631 u39 39) u103 103),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3458,(R (R Z6991 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,Z7239,(R u65 Z69 65)⟩,⟨(R u29 Z1056 29),(R Z4608 u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1827,(R Z5253 u91 91),Z1827,Z1827⟩,⟨(R u49 Z2687 49),Z5775,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4072,(R (R Z7430 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1210,Z4932,Z1210,Z1210⟩,⟨(R u45 Z2096 45),(R Z5449 u91 91),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2879,Z6769,Z2879,Z2879⟩⟩,⟨⟨Z520,(R (R Z4222 u39 39) u103 103),Z7536,Z520⟩,⟨Z1376,Z5046,Z1376,Z1376⟩,⟨(R Z2263 u60 60),(R Z5552 u102 102),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6854,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4443,Z7689,(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1582 93),Z5151,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),(R Z5662 u91 91),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3527,Z7064,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R (R Z7301 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1118,(R (R Z4646 u39 39) u103 103),Z1118,Z1118⟩,⟨Z1849,Z5273,Z1849,Z1849⟩,⟨(R u62 Z2751 62),(R Z5807 u102 102),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u8 Z376 8),Z4099,(R (R Z7447 u16 16) u80 80),(R u8 Z376 8)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4970 u102 102),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2161 u46 46),(R Z5474 u102 102),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u113 Z2933 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z561 u91 91),(R Z4322 u91 91),Z7573,(R Z561 u91 91)⟩,⟨(R u20 Z1430 20),Z5088,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2281,Z5577,Z2281,Z2281⟩,⟨(R Z3263 u125 125),Z6885,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u20 Z894 20),(R Z4490 u91 91),Z7724,(R u20 Z894 20)⟩,⟨(R Z1654 u128 128),Z5173,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2525 49),(R (R (R Z5686 u39 39) u91 91) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3579,Z7096,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7139,(R u1 Z18 1)⟩,⟨(R (R Z986 u84 84) u91 91),Z4551,Z7776,(R (R Z986 u84 84) u91 91)⟩,⟨Z1753,Z5221,Z1753,Z1753⟩,⟨(R u49 Z2578 49),(R (R Z5725 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3852,Z7370,(R u1 Z207 1)⟩,⟨Z1161,Z4696,Z1161,Z1161⟩,⟨(R (R Z1920 u102 102) u103 103),Z5303,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2815,Z5865,Z2815,Z2815⟩⟩,⟨⟨Z476,(R (R Z4158 u39 39) u103 103),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),Z476⟩,⟨Z1323,(R Z4997 u91 91),Z1323,Z1323⟩,⟨Z2209,(R (R Z5513 u39 39) u103 103),Z2209,Z2209⟩,⟨Z3016,Z6813,Z3016,Z3016⟩⟩,⟨⟨Z594,Z4366,(R (R Z7626 u64 64) u128 128),Z594⟩,⟨(R u29 Z1502 29),Z5114,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2381 u102 102) u126 126),Z5613,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3417,(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R (R Z7195 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u20 Z1004 20),(R (R (R Z4591 u39 39) u102 102) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1814 u103 103),(R (R Z5239 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),(R Z5755 u102 102),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3880,(R (R Z7415 u16 16) u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨Z1197,Z4917,Z1197,Z1197⟩,⟨Z2047,(R (R Z5435 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2844,Z6741,Z2844,Z2844⟩⟩,⟨⟨Z504,Z4203,Z7506,Z504⟩,⟨Z1354,(R Z5024 u102 102),Z1354,Z1354⟩,⟨Z2241,Z5535,Z2241,Z2241⟩,⟨(R u124 Z3086 124),Z6836,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4404,Z7658,(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨Z1553,(R Z5137 u91 91),Z1553,Z1553⟩,⟨(R Z2483 u80 80),Z5638,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3464,Z7002,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,Z7257,(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R Z4620 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,(R Z5259 u102 102),Z1831,Z1831⟩,⟨(R u113 Z2714 113),(R (R (R Z5789 u39 39) u102 102) u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4079,(R (R Z7434 u16 16) u80 80),(R Z352 u103 103)⟩,⟨(R u8 Z1215 8),Z4953,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2122 109),(R (R Z5456 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2888 u128 128),Z6773,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z530,Z4228,Z7550,Z530⟩,⟨Z1383,Z5059,Z1383,Z1383⟩,⟨Z2269,(R Z5558 u102 102),Z2269,Z2269⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6858,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4456,Z7698,(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1595 93),(R (R (R Z5157 u39 39) u102 102) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),(R Z5668 u91 91),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3533,(R (R Z7070 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z139,Z3814,Z7313,Z139⟩,⟨Z1122,Z4652,Z1122,Z1122⟩,⟨Z1854,(R Z5279 u102 102),Z1854,Z1854⟩,⟨Z2764,(R (R Z5818 u39 39) u103 103),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z408 1),Z4107,(R (R Z7453 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1254,Z4974,Z1254,Z1254⟩,⟨Z2177,(R (R Z5481 u39 39) u103 103),Z2177,Z2177⟩,⟨Z2946,Z6794,Z2946,Z2946⟩⟩,⟨⟨Z565,Z4332,Z7581,Z565⟩,⟨(R u124 Z1458 124),Z5092,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2285 124),(R Z5588 u91 91),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3320,Z6892,Z3320,Z3320⟩⟩,⟨⟨Z927,(R Z4496 u91 91),Z7733,Z927⟩,⟨(R (R Z1658 u80 80) u128 128),Z5179,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2531 49),(R Z5694 u91 91),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3594,(R (R Z7106 u64 64) u128 128),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z7154,(R u65 Z22 65)⟩,⟨(R u20 Z992 20),(R (R Z4559 u39 39) u103 103),Z7797,(R u20 Z992 20)⟩,⟨(R Z1761 u102 102),Z5225,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2588 49),(R (R Z5731 u39 39) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3856,(R (R Z7398 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1170,Z4904,Z1170,Z1170⟩,⟨Z1940,Z5420,Z1940,Z1940⟩,⟨Z2822,Z6720,Z2822,Z2822⟩⟩,⟨⟨Z488,Z4164,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),Z488⟩,⟨Z1330,(R (R Z5004 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2213,(R Z5521 u91 91),Z2213,Z2213⟩,⟨(R Z3023 u60 60),Z6819,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z605,(R Z4373 u91 91),Z7635,Z605⟩,⟨(R u29 Z1506 29),(R Z5118 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2420 109),(R Z5619 u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3434,Z6966,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3726,(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R u1 Z45 1)⟩,⟨(R u20 Z1008 20),(R Z4595 u102 102),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1819,Z5243,Z1819,Z1819⟩,⟨(R Z2649 u60 60),(R (R Z5761 u39 39) u103 103),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z300,Z3885,(R (R Z7419 u16 16) u80 80),Z300⟩,⟨Z1201,Z4924,Z1201,Z1201⟩,⟨Z2073,Z5439,Z2073,Z2073⟩,⟨Z2863,(R (R Z6749 u16 16) u80 80),Z2863,Z2863⟩⟩,⟨⟨Z508,(R Z4207 u91 91),Z7516,Z508⟩,⟨Z1358,(R (R Z5030 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2246,Z5541,Z2246,Z2246⟩,⟨(R u124 Z3093 124),Z6841,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4428,(R (R Z7666 u64 64) u128 128),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1557 29),Z5141,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2487 u80 80) u128 128),Z5646,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3495,Z7022,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,Z7265,(R u1 Z104 1)⟩,⟨Z1091,(R (R Z4627 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1835,Z5263,Z1835,Z1835⟩,⟨Z2734,(R (R (R Z5795 u39 39) u102 102) u103 103),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z359 8),(R Z4087 u102 102),(R (R Z7438 u16 16) u80 80),(R u8 Z359 8)⟩,⟨(R u20 Z1219 20),(R (R Z4958 u39 39) u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2146,Z5460,Z2146,Z2146⟩,⟨(R Z2892 u128 128),(R (R Z6780 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z542,Z4235,(R (R Z7556 u64 64) u128 128),Z542⟩,⟨(R u20 Z1415 20),Z5063,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2273,(R (R Z5562 u39 39) u103 103),Z2273,Z2273⟩,⟨(R (R Z3233 u61 61) u64 64),Z6864,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4475 u91 91),Z7705,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1628 u64 64),(R Z5161 u102 102),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z5674 u91 91) u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3559,(R (R Z7074 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3821,Z7334,(R u20 (R u8 Z160 8) 20)⟩,⟨Z1135,Z4670,Z1135,Z1135⟩,⟨Z1860,(R (R Z5285 u39 39) u103 103),Z1860,Z1860⟩,⟨(R Z2783 u102 102),(R (R Z5824 u39 39) u103 103),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z440 65),Z4120,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z4980,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2184,(R (R Z5487 u39 39) u103 103),Z2184,Z2184⟩,⟨(R u62 Z2964 62),Z6799,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z573,(R (R Z4338 u39 39) u103 103),(R (R Z7587 u64 64) u128 128),Z573⟩,⟨(R u29 Z1474 29),Z5096,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2290,(R Z5593 u91 91),Z2290,Z2290⟩,⟨Z3327,(R (R Z6917 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z932 u84 84),(R Z4512 u91 91),Z7741,(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5189,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),(R Z5708 u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3614,Z7110,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,Z7180,(R u65 Z26 65)⟩,⟨(R u20 Z996 20),Z4564,(R (R Z7814 u64 64) u128 128),(R u20 Z996 20)⟩,⟨Z1785,Z5229,Z1785,Z1785⟩,⟨(R u113 Z2603 113),Z5737,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3868,(R (R Z7403 u16 16) u80 80),(R u8 Z258 8)⟩,⟨Z1180,(R Z4909 u91 91),Z1180,Z1180⟩,⟨(R Z1949 u46 46),Z5425,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2835,Z6724,Z2835,Z2835⟩⟩,⟨⟨Z496,Z4172,Z7491,Z496⟩,⟨Z1344,Z5011,Z1344,Z1344⟩,⟨Z2222,(R Z5525 u91 91),Z2222,Z2222⟩,⟨(R u124 Z3031 124),Z6823,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4384,Z7643,(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5126,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z5625 u39 39) u103 103),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3452,Z6975,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,Z7229,(R u65 Z65 65)⟩,⟨(R u20 Z1014 20),(R Z4602 u102 102),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1823,(R (R Z5249 u91 91) u102 102),Z1823,Z1823⟩,⟨(R u124 Z2668 124),(R (R Z5767 u39 39) u103 103),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z317,Z4056,(R (R Z7426 u16 16) u80 80),Z317⟩,⟨Z1205,(R Z4928 u102 102),Z1205,Z1205⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5445 u91 91) u102 102),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2870,Z6758,Z2870,Z2870⟩⟩,⟨⟨Z512,Z4215,Z7522,Z512⟩,⟨Z1364,Z5038,Z1364,Z1364⟩,⟨Z2253,Z5545,Z2253,Z2253⟩,⟨(R (R u124 Z3100 124) u128 128),Z6848,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z722 u77 77),(R Z4436 u102 102),(R (R Z7677 u64 64) u128 128),(R Z722 u77 77)⟩,⟨(R u29 Z1567 29),Z5147,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2502 49),(R Z5656 u91 91),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3519,Z7049,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R (R Z7296 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1111,(R (R Z4633 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1840,(R (R Z5269 u39 39) u103 103),Z1840,Z1840⟩,⟨(R u62 Z2745 62),(R Z5801 u102 102),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4091 u39 39) u103 103),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),(R u8 Z366 8)⟩,⟨Z1231,Z4965,Z1231,Z1231⟩,⟨Z2156,Z5466,Z2156,Z2156⟩,⟨(R u49 Z2913 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z551,Z4251,Z7567,Z551⟩,⟨(R u20 Z1421 20),Z5067,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2277,Z5571,Z2277,Z2277⟩,⟨(R (R Z3258 u125 125) u128 128),Z6872,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4482 u39 39) u91 91) u103 103),Z7712,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5167 u39 39) u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R (R (R Z5680 u39 39) u91 91) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3826,Z7344,(R (R Z188 u72 72) u84 84)⟩,⟨Z1144,Z4677,Z1144,Z1144⟩,⟨Z1865,(R (R Z5291 u39 39) u103 103),Z1865,Z1865⟩,⟨Z2787,(R (R Z5834 u39 39) u103 103),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z452 65),Z4136,(R (R Z7464 u16 16) u80 80),(R u65 Z452 65)⟩,⟨Z1309,Z4987,Z1309,Z1309⟩,⟨Z2188,Z5494,Z2188,Z2188⟩,⟨(R u124 Z2976 124),(R (R Z6805 u64 64) u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z580,Z4342,(R (R Z7604 u64 64) u128 128),Z580⟩,⟨(R u93 Z1485 93),(R Z5103 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R (R Z5600 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,(R (R Z6934 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4523 u39 39) u103 103),Z7748,(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5211,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),Z5713,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3618,(R (R Z7117 u64 64) u128 128),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3637,Z7131,(R u1 Z11 1)⟩,⟨(R (R Z983 u84 84) u91 91),Z4531,Z7771,(R (R Z983 u84 84) u91 91)⟩,⟨Z1736,Z5216,Z1736,Z1736⟩,⟨Z2575,(R Z5720 u102 102),Z2575,Z2575⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3845,Z7356,(R (R Z193 u72 72) u84 84)⟩,⟨Z1151,Z4690,Z1151,Z1151⟩,⟨Z1870,Z5298,Z1870,Z1870⟩,⟨Z2805,Z5853,Z2805,Z2805⟩⟩,⟨⟨Z471,Z4152,(R (R Z7471 u16 16) u80 80),Z471⟩,⟨Z1317,(R (R (R Z4994 u39 39) u91 91) u103 103),Z1317,Z1317⟩,⟨Z2198,Z5505,Z2198,Z2198⟩,⟨Z2999,Z6810,Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),Z4354,Z7618,(R Z590 u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5109,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2356 109),(R (R Z5609 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3393,(R (R Z6939 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R (R Z7192 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u20 Z1001 20),Z4576,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1811,Z5236,Z1811,Z1811⟩,⟨(R u113 Z2614 113),Z5749,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z281,Z3877,(R (R Z7411 u16 16) u80 80),Z281⟩,⟨Z1193,Z4914,Z1193,Z1193⟩,⟨Z2044,Z5432,Z2044,Z2044⟩,⟨Z2840,Z6738,Z2840,Z2840⟩⟩,⟨⟨Z501,Z4194,Z7498,Z501⟩,⟨Z1349,(R (R (R Z5021 u39 39) u102 102) u103 103),Z1349,Z1349⟩,⟨Z2238,Z5532,Z2238,Z2238⟩,⟨(R u124 Z3080 124),Z6832,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4401,Z7652,(R Z617 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5131 u91 91),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2466,Z5632,Z2466,Z2466⟩,⟨Z3460,Z6992,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,Z7240,(R u65 Z70 65)⟩,⟨(R u29 Z1057 29),(R Z4617 u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,(R Z5254 u91 91),Z1828,Z1828⟩,⟨(R u49 Z2688 49),Z5779,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4074 u91 91),(R (R Z7431 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨(R u8 Z1211 8),Z4933,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z2110 109),(R Z5450 u91 91),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2882,Z6770,Z2882,Z2882⟩⟩,⟨⟨Z522,(R (R Z4223 u39 39) u103 103),Z7537,Z522⟩,⟨Z1380,Z5047,Z1380,Z1380⟩,⟨(R Z2266 u60 60),(R Z5553 u102 102),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z6855 u64 64) u128 128),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z4447,Z7691,(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1583 93),Z5152,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z5664 u39 39) u91 91) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3528,(R (R Z7067 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R (R Z7305 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1119,(R (R Z4647 u39 39) u103 103),Z1119,Z1119⟩,⟨Z1850,Z5276,Z1850,Z1850⟩,⟨(R u62 Z2752 62),(R Z5810 u102 102),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4104,(R (R Z7448 u16 16) u80 80),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1251 u72 72),(R (R Z4971 u39 39) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2166,(R Z5475 u102 102),Z2166,Z2166⟩,⟨(R u113 Z2934 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z562 u91 91),Z4326,(R (R Z7577 u64 64) u128 128),(R Z562 u91 91)⟩,⟨Z1451,Z5089,Z1451,Z1451⟩,⟨(R u124 Z2282 124),Z5580,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3317,(R (R Z6886 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u20 Z897 20),(R Z4491 u91 91),(R (R Z7726 u64 64) u128 128),(R u20 Z897 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5174,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2526 49),(R Z5688 u91 91),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,Z7099,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,Z7145,(R u65 Z19 65)⟩,⟨(R Z988 u91 91),Z4552,(R (R Z7781 u64 64) u128 128),(R Z988 u91 91)⟩,⟨Z1754,Z5222,Z1754,Z1754⟩,⟨(R u49 Z2579 49),(R (R Z5726 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3853,Z7371,(R u65 Z221 65)⟩,⟨Z1164,Z4718,Z1164,Z1164⟩,⟨Z1930,Z5306,Z1930,Z1930⟩,⟨Z2817,Z6713,Z2817,Z2817⟩⟩,⟨⟨Z478,(R (R Z4159 u39 39) u103 103),(R (R Z7481 u16 16) u80 80),Z478⟩,⟨Z1327,(R Z4998 u91 91),Z1327,Z1327⟩,⟨(R Z2210 u47 47),Z5514,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3017,Z6815,Z3017,Z3017⟩⟩,⟨⟨Z599,Z4367,(R (R Z7631 u64 64) u128 128),Z599⟩,⟨(R u29 Z1503 29),(R Z5115 u91 91),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z5616,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3424,Z6954,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R (R Z7196 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u20 Z1005 20),(R (R (R Z4592 u39 39) u102 102) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1815,Z5240,Z1815,Z1815⟩,⟨Z2626,(R Z5756 u102 102),Z2626,Z2626⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3881,(R (R Z7416 u16 16) u80 80),(R (R Z296 u72 72) u102 102)⟩,⟨Z1198,Z4920,Z1198,Z1198⟩,⟨(R u8 Z2048 8),Z5436,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2850,Z6742,Z2850,Z2850⟩⟩,⟨⟨Z505,Z4204,(R (R Z7511 u64 64) u128 128),Z505⟩,⟨Z1355,(R Z5025 u102 102),Z1355,Z1355⟩,⟨Z2242,Z5536,Z2242,Z2242⟩,⟨(R u124 Z3087 124),(R (R Z6838 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4406,(R (R Z7659 u64 64) u128 128),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1554 29),Z5138,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z5639,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3465,Z7004,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,Z7259,(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),(R (R Z4622 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,(R (R Z5260 u39 39) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2719 113),(R (R (R Z5790 u39 39) u102 102) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4082,(R (R Z7435 u16 16) u80 80),(R u8 Z354 8)⟩,⟨Z1216,(R Z4954 u91 91),Z1216,Z1216⟩,⟨Z2133,Z5457,Z2133,Z2133⟩,⟨Z2889,Z6776,Z2889,Z2889⟩⟩,⟨⟨Z531,Z4231,(R (R Z7551 u64 64) u128 128),Z531⟩,⟨Z1386,Z5060,Z1386,Z1386⟩,⟨Z2270,(R (R Z5559 u39 39) u103 103),Z2270,Z2270⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6861,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4467,Z7699,(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1604 u91 91),(R Z5158 u102 102),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2513 113),(R Z5671 u91 91),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3536,(R (R Z7071 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3817,Z7318,Z141⟩,⟨Z1124,Z4656,Z1124,Z1124⟩,⟨Z1856,(R Z5280 u102 102),Z1856,Z1856⟩,⟨Z2773,(R (R Z5819 u39 39) u103 103),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z414 1),Z4108,(R (R Z7454 u16 16) u80 80),(R u1 Z414 1)⟩,⟨(R u29 Z1255 29),Z4975,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2179,(R (R Z5482 u39 39) u103 103),Z2179,Z2179⟩,⟨(R u62 Z2952 62),Z6795,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z567,(R Z4333 u102 102),Z7582,Z567⟩,⟨(R (R Z1460 u84 84) u91 91),(R Z5093 u102 102),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨Z2286,(R (R Z5589 u91 91) u102 102),Z2286,Z2286⟩,⟨Z3321,Z6893,Z3321,Z3321⟩⟩,⟨⟨Z929,(R Z4500 u91 91),Z7734,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5182,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R Z5697 u91 91),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3595,Z7107,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R (R Z7162 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u20 Z993 20),(R (R Z4560 u39 39) u103 103),(R (R Z7802 u64 64) u128 128),(R u20 Z993 20)⟩,⟨Z1762,(R Z5226 u102 102),Z1762,Z1762⟩,⟨(R u49 Z2589 49),Z5732,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3857,(R (R Z7399 u16 16) u80 80),(R Z244 u77 77)⟩,⟨Z1171,Z4906,Z1171,Z1171⟩,⟨Z1943,(R Z5422 u102 102),Z1943,Z1943⟩,⟨Z2828,Z6721,Z2828,Z2828⟩⟩,⟨⟨Z489,Z4167,(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),Z489⟩,⟨Z1335,Z5006,Z1335,Z1335⟩,⟨(R Z2215 u47 47),(R Z5522 u91 91),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3026 124),Z6820,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z606,(R Z4376 u91 91),Z7636,Z606⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5119 u39 39) u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2421 109),(R Z5620 u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3436,(R (R Z6970 u64 64) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3729,Z7206,(R u65 Z62 65)⟩,⟨(R u20 Z1009 20),(R Z4596 u102 102),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1820,Z5246,Z1820,Z1820⟩,⟨(R u124 Z2659 124),(R (R Z5762 u39 39) u103 103),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z302 8),Z3886,(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),(R u8 Z302 8)⟩,⟨(R u20 Z1202 20),(R Z4925 u91 91),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5442,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R Z2864 u64 64),Z6752,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z509,(R Z4208 u91 91),Z7517,Z509⟩,⟨Z1359,(R (R Z5031 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2247,(R Z5542 u102 102),Z2247,Z2247⟩,⟨(R u124 Z3094 124),Z6842,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4430,Z7667,(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),Z5142,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2493 49),Z5649,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3496,(R (R Z7026 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z113,Z3767,Z7266,Z113⟩,⟨Z1095,(R (R Z4628 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1836,Z5264,Z1836,Z1836⟩,⟨(R u62 Z2736 62),(R Z5796 u102 102),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4088 u102 102),(R (R Z7439 u16 16) u80 80),(R u8 Z360 8)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z4959,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z2150,Z5463,Z2150,Z2150⟩,⟨(R u49 Z2895 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z543,Z4236,(R (R Z7560 u64 64) u128 128),Z543⟩,⟨Z1416,(R Z5064 u102 102),Z1416,Z1416⟩,⟨(R u124 Z2274 124),(R (R Z5565 u39 39) u103 103),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6867,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4476 u91 91),Z7706,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5164 u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z5675 u91 91) u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3563,(R (R Z7075 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3822,Z7336,(R u20 Z161 20)⟩,⟨Z1137,Z4671,Z1137,Z1137⟩,⟨Z1861,(R (R Z5286 u39 39) u103 103),Z1861,Z1861⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z5827 u39 39) u103 103),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4123,(R (R Z7461 u16 16) u80 80),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),Z4981,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2185,Z5489,Z2185,Z2185⟩,⟨(R u62 Z2965 62),Z6800,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z574,(R (R Z4339 u39 39) u103 103),(R (R Z7596 u64 64) u128 128),Z574⟩,⟨(R u29 Z1477 29),Z5097,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R Z5594 u91 91),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3328,Z6927,Z3328,Z3328⟩⟩,⟨⟨(R Z933 u84 84),Z4515,Z7742,(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5208,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z5709 u39 39) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3615,Z7111,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R (R Z7187 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u20 Z997 20),Z4567,(R (R Z7816 u64 64) u128 128),(R u20 Z997 20)⟩,⟨(R Z1788 u39 39),Z5230,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),Z5738,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3873,(R (R Z7404 u16 16) u80 80),(R u8 Z261 8)⟩,⟨Z1181,Z4910,Z1181,Z1181⟩,⟨(R Z1950 u46 46),Z5426,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2836 u103 103),(R (R Z6733 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z497,Z4173,Z7492,Z497⟩,⟨Z1345,(R Z5012 u102 102),Z1345,Z1345⟩,⟨Z2224,(R Z5526 u91 91),Z2224,Z2224⟩,⟨(R u124 Z3033 124),(R (R Z6828 u64 64) u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4390 u39 39) u103 103),Z7644,(R Z613 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5127 u91 91),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R Z5626 u39 39) u103 103),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3454,Z6977,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,Z7230,(R u65 Z66 65)⟩,⟨(R u20 Z1015 20),(R Z4604 u102 102),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1824,(R (R (R Z5250 u39 39) u91 91) u103 103),Z1824,Z1824⟩,⟨(R u124 Z2671 124),Z5770,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z340,Z4062,(R (R Z7427 u16 16) u80 80),Z340⟩,⟨(R u20 Z1206 20),(R (R Z4929 u39 39) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R (R Z5446 u39 39) u91 91) u103 103),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2872,(R (R Z6763 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z515,Z4216,(R (R Z7530 u64 64) u128 128),Z515⟩,⟨Z1368,Z5041,Z1368,Z1368⟩,⟨Z2255,Z5546,Z2255,Z2255⟩,⟨(R (R u124 Z3101 124) u128 128),Z6849,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z724,(R (R Z4439 u39 39) u103 103),(R (R Z7684 u64 64) u128 128),Z724⟩,⟨(R u29 Z1568 29),(R Z5148 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),(R Z5657 u91 91),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3521,(R (R Z7052 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R (R Z7298 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1114,(R (R Z4634 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1845,Z5270,Z1845,Z1845⟩,⟨(R u62 Z2748 62),(R Z5802 u102 102),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4092 u39 39) u103 103),(R (R Z7444 u16 16) u80 80),(R u8 Z369 8)⟩,⟨Z1236,Z4966,Z1236,Z1236⟩,⟨(R Z2157 u46 46),Z5468,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u113 Z2921 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z556,Z4252,Z7570,Z556⟩,⟨(R u20 Z1424 20),Z5068,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 Z2278 124),Z5572,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z6873 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4483 u39 39) u91 91) u103 103),Z7715,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1637,(R (R Z5168 u39 39) u103 103),Z1637,Z1637⟩,⟨Z2522,(R (R (R Z5681 u39 39) u91 91) u103 103),Z2522,Z2522⟩,⟨Z3575,Z7082,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3827,Z7345,(R Z189 u72 72)⟩,⟨Z1145,Z4678,Z1145,Z1145⟩,⟨Z1866,Z5292,Z1866,Z1866⟩,⟨Z2789,Z5838,Z2789,Z2789⟩⟩,⟨⟨(R Z455 u77 77),Z4140,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),(R Z455 u77 77)⟩,⟨Z1310,Z4990,Z1310,Z1310⟩,⟨Z2189,Z5495,Z2189,Z2189⟩,⟨(R u124 Z2986 124),Z6806,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z581,Z4346,Z7605,Z581⟩,⟨(R u93 Z1486 93),Z5104,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z5602,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3337,(R (R Z6935 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u20 Z944 20),(R (R Z4524 u39 39) u103 103),(R (R Z7753 u64 64) u128 128),(R u20 Z944 20)⟩,⟨Z1723,Z5212,Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z5716,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3619,(R (R Z7127 u64 64) u128 128),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3639,Z7137,(R u1 Z15 1)⟩,⟨(R (R Z984 u84 84) u91 91),Z4538,Z7774,(R (R Z984 u84 84) u91 91)⟩,⟨Z1737,Z5217,Z1737,Z1737⟩,⟨(R u49 Z2576 49),(R Z5721 u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,Z7362,(R u1 Z195 1)⟩,⟨Z1155,Z4691,Z1155,Z1155⟩,⟨(R Z1894 u39 39),Z5299,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2808 u39 39),Z5856,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z472,(R Z4156 u102 102),(R (R Z7472 u16 16) u80 80),Z472⟩,⟨Z1321,(R Z4995 u91 91),Z1321,Z1321⟩,⟨Z2199,(R Z5509 u91 91),Z2199,Z2199⟩,⟨Z3011,Z6811,Z3011,Z3011⟩⟩,⟨⟨(R Z591 u16 16),Z4355,Z7620,(R Z591 u16 16)⟩,⟨Z1500,Z5110,Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z5610,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3395,(R (R Z6940 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R (R Z7193 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u20 Z1002 20),Z4587,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1812 u103 103),Z5237,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),(R (R (R Z5753 u39 39) u102 102) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,Z3878,(R (R Z7412 u16 16) u80 80),Z290⟩,⟨Z1195,Z4915,Z1195,Z1195⟩,⟨(R u8 Z2045 8),Z5433,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2841,Z6739,Z2841,Z2841⟩⟩,⟨⟨Z502,Z4195,(R (R Z7500 u64 64) u128 128),Z502⟩,⟨Z1352,(R Z5022 u102 102),Z1352,Z1352⟩,⟨Z2239,(R Z5533 u102 102),Z2239,Z2239⟩,⟨(R u124 Z3081 124),Z6833,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z671,Z4402,Z7653,Z671⟩,⟨(R u93 Z1534 93),(R Z5132 u91 91),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2472,Z5634,Z2472,Z2472⟩,⟨Z3462,Z6994,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,Z7241,(R u65 Z71 65)⟩,⟨Z1065,(R Z4618 u102 102),Z1065,Z1065⟩,⟨Z1829,(R Z5257 u91 91),Z1829,Z1829⟩,⟨(R u49 Z2693 49),Z5782,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4075 u91 91),(R (R Z7432 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨(R u20 Z1212 20),Z4936,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2116 109),(R Z5453 u91 91),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2885,Z6771,Z2885,Z2885⟩⟩,⟨⟨Z524,(R (R Z4224 u39 39) u103 103),(R (R Z7538 u64 64) u128 128),Z524⟩,⟨Z1381,Z5050,Z1381,Z1381⟩,⟨(R Z2267 u60 60),(R Z5554 u102 102),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6856,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4452,Z7694,(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),Z5153,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),(R Z5666 u91 91),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3530,(R (R Z7068 u16 16) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u65 Z129 65)⟩,⟨Z1120,(R (R Z4648 u39 39) u103 103),Z1120,Z1120⟩,⟨Z1851,(R (R (R Z5277 u39 39) u102 102) u103 103),Z1851,Z1851⟩,⟨(R u62 Z2754 62),(R Z5813 u102 102),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4105,(R (R Z7450 u16 16) u80 80),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4972,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2170,(R Z5476 u102 102),Z2170,Z2170⟩,⟨(R u113 Z2939 113),(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z563 u91 91),Z4327,Z7578,(R Z563 u91 91)⟩,⟨(R u124 Z1452 124),(R Z5090 u91 91),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2283,Z5583,Z2283,Z2283⟩,⟨Z3318,Z6889,Z3318,Z3318⟩⟩,⟨⟨Z908,(R Z4492 u91 91),(R (R Z7729 u64 64) u128 128),Z908⟩,⟨(R (R Z1656 u80 80) u128 128),Z5177,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2527 49),(R Z5689 u91 91),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3591,Z7101,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,Z7146,(R u65 Z20 65)⟩,⟨(R u20 Z990 20),(R Z4556 u102 102),Z7785,(R u20 Z990 20)⟩,⟨(R Z1759 u102 102),(R Z5223 u91 91),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2586 49),(R (R Z5727 u39 39) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R (R Z7382 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1167,Z4719,Z1167,Z1167⟩,⟨Z1936,Z5309,Z1936,Z1936⟩,⟨Z2818,(R (R Z6716 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z483,(R (R Z4160 u39 39) u103 103),(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),Z483⟩,⟨Z1328,(R Z5001 u91 91),Z1328,Z1328⟩,⟨(R Z2211 u47 47),Z5515,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3018,(R (R Z6817 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z600,Z4368,Z7633,Z600⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5116,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2411 109),(R (R (R Z5617 u39 39) u102 102) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3430,(R (R Z6958 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R (R Z7197 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u20 Z1006 20),(R Z4593 u102 102),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1817 u103 103),Z5241,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,(R Z5757 u102 102),Z2628,Z2628⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3882,(R (R Z7417 u16 16) u80 80),(R (R Z297 u72 72) u102 102)⟩,⟨Z1199,Z4922,Z1199,Z1199⟩,⟨(R u8 Z2049 8),Z5437,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2853,Z6744,Z2853,Z2853⟩⟩,⟨⟨Z506,(R Z4205 u91 91),Z7512,Z506⟩,⟨Z1356,(R Z5028 u102 102),Z1356,Z1356⟩,⟨Z2243,Z5537,Z2243,Z2243⟩,⟨(R u124 Z3088 124),Z6839,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z696 u13 13) u46 46),Z4420,Z7660,(R (R Z696 u13 13) u46 46)⟩,⟨(R u29 Z1555 29),(R Z5139 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z5642,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3467,Z7011,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,Z7260,(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R (R Z4623 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,Z5261,Z1833,Z1833⟩,⟨(R u113 Z2720 113),(R (R (R Z5791 u39 39) u102 102) u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4083,(R (R Z7436 u16 16) u80 80),(R u8 Z356 8)⟩,⟨(R u8 Z1217 8),Z4955,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2136,Z5458,Z2136,Z2136⟩,⟨(R Z2890 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z536,Z4232,Z7552,Z536⟩,⟨Z1413,(R Z5061 u91 91),Z1413,Z1413⟩,⟨(R u124 Z2271 124),(R (R Z5560 u39 39) u103 103),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3211,(R (R Z6862 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z776 u77 77),Z4468,Z7702,(R Z776 u77 77)⟩,⟨Z1606,(R Z5159 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2514 113),(R (R (R (R Z5672 u39 39) u91 91) u102 102) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3540,(R (R Z7072 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3818,(R (R Z7319 u64 64) u128 128),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1133,Z4658,Z1133,Z1133⟩,⟨Z1857,(R Z5281 u102 102),Z1857,Z1857⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z5822 u39 39) u103 103),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z420 1),Z4118,(R (R Z7455 u16 16) u80 80),(R u1 Z420 1)⟩,⟨(R u29 Z1267 29),Z4978,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2182,(R (R Z5483 u39 39) u103 103),Z2182,Z2182⟩,⟨(R u62 Z2953 62),Z6796,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z568,(R Z4334 u102 102),Z7583,Z568⟩,⟨(R u29 Z1468 29),(R (R Z5094 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2287 124),(R (R (R Z5590 u39 39) u91 91) u103 103),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3323,Z6894,Z3323,Z3323⟩⟩,⟨⟨(R Z930 u84 84),(R Z4510 u91 91),Z7735,(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5183,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R Z5698 u91 91),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3596,Z7108,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R (R Z7169 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u20 Z994 20),Z4562,Z7806,(R u20 Z994 20)⟩,⟨(R Z1763 u102 102),(R (R Z5227 u39 39) u103 103),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2591 49),Z5733,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z3861,(R (R Z7400 u16 16) u80 80),Z247⟩,⟨Z1172,Z4907,Z1172,Z1172⟩,⟨(R Z1945 u46 46),(R (R Z5423 u39 39) u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2831,Z6722,Z2831,Z2831⟩⟩,⟨⟨Z491,Z4168,Z7489,Z491⟩,⟨Z1336,Z5007,Z1336,Z1336⟩,⟨Z2218,(R (R Z5523 u91 91) u102 102),Z2218,Z2218⟩,⟨(R u124 Z3028 124),Z6821,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z607,Z4378,Z7637,Z607⟩,⟨(R u29 Z1508 29),Z5122,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2424 109),(R Z5621 u102 102),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3437,Z6971,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3730,Z7218,(R u65 Z63 65)⟩,⟨(R u20 Z1010 20),(R Z4597 u102 102),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1821,(R Z5247 u91 91),Z1821,Z1821⟩,⟨(R u124 Z2662 124),(R (R Z5763 u39 39) u103 103),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z305 8),Z4051,(R (R Z7423 u16 16) u80 80),(R u8 Z305 8)⟩,⟨Z1203,Z4926,Z1203,Z1203⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5443 u91 91),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z2867,Z6755,Z2867,Z2867⟩⟩,⟨⟨Z510,Z4211,Z7519,Z510⟩,⟨Z1362,(R (R Z5032 u39 39) u103 103),Z1362,Z1362⟩,⟨Z2249,(R (R Z5543 u39 39) u103 103),Z2249,Z2249⟩,⟨(R u124 Z3098 124),Z6846,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4431,Z7671,(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1565 29),Z5143,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),(R (R Z5654 u91 91) u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3498,(R (R Z7030 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R (R Z7293 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1101,(R (R Z4631 u39 39) u103 103),Z1101,Z1101⟩,⟨Z1837,Z5267,Z1837,Z1837⟩,⟨(R u62 Z2742 62),(R Z5797 u102 102),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4089 u39 39) u103 103),(R (R Z7441 u16 16) u80 80),(R u8 Z363 8)⟩,⟨(R u8 Z1221 8),Z4960,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2151,(R Z5464 u102 102),Z2151,Z2151⟩,⟨(R u49 Z2902 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z545,Z4238,(R (R Z7563 u64 64) u128 128),Z545⟩,⟨(R u20 Z1418 20),(R (R Z5065 u39 39) u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2275,Z5567,Z2275,Z2275⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z6868 u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4479 u91 91) u102 102),Z7709,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5165 u39 39) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z5676 u91 91) u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3564,(R (R Z7076 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z176,Z3823,Z7341,Z176⟩,⟨Z1142,Z4672,Z1142,Z1142⟩,⟨Z1862,(R (R Z5287 u39 39) u103 103),Z1862,Z1862⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z5828 u39 39) u103 103),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4124,(R (R Z7462 u16 16) u80 80),(R u65 Z446 65)⟩,⟨(R Z1304 u91 91),(R Z4982 u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2186,Z5490,Z2186,Z2186⟩,⟨(R Z2970 u60 60),Z6801,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z575,(R (R Z4340 u39 39) u103 103),Z7599,Z575⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5101,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2313 109),(R Z5597 u91 91),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3331,(R (R Z6932 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z934,(R Z4519 u102 102),Z7743,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5209,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),Z5710,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3616,Z7112,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3679,(R (R Z7188 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u20 Z998 20),Z4568,(R (R Z7822 u64 64) u128 128),(R u20 Z998 20)⟩,⟨Z1789,Z5231,Z1789,Z1789⟩,⟨(R u113 Z2605 113),Z5739,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3874,(R (R Z7405 u16 16) u80 80),(R u8 Z262 8)⟩,⟨Z1183,Z4911,Z1183,Z1183⟩,⟨Z2030,Z5427,Z2030,Z2030⟩,⟨(R Z2837 u103 103),Z6734,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z498,Z4176,Z7494,Z498⟩,⟨Z1346,(R (R Z5013 u39 39) u103 103),Z1346,Z1346⟩,⟨Z2235,(R Z5527 u91 91),Z2235,Z2235⟩,⟨Z3037,Z6829,Z3037,Z3037⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4392 u39 39) u103 103),Z7645,(R Z614 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5128 u91 91),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z5627 u39 39) u103 103),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3455,Z6984,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R (R Z7237 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1042,(R Z4605 u102 102),Z1042,Z1042⟩,⟨Z1825,(R Z5251 u91 91),Z1825,Z1825⟩,⟨(R Z2677 u84 84),Z5773,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z343,Z4063,(R (R Z7428 u16 16) u80 80),Z343⟩,⟨(R u20 (R u8 Z1207 8) 20),Z4930,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z2083,(R Z5447 u91 91),Z2083,Z2083⟩,⟨Z2876,(R (R Z6764 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z518,(R Z4219 u102 102),Z7532,Z518⟩,⟨Z1369,Z5042,Z1369,Z1369⟩,⟨Z2257,Z5547,Z2257,Z2257⟩,⟨(R u124 Z3102 124),Z6850,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4440 u39 39) u103 103),(R (R Z7687 u64 64) u128 128),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),(R Z5658 u91 91),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3524,(R (R Z7053 u16 16) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R (R Z7299 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1116,(R (R Z4635 u39 39) u103 103),Z1116,Z1116⟩,⟨Z1847,Z5271,Z1847,Z1847⟩,⟨(R u62 Z2749 62),(R Z5803 u102 102),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u8 Z372 8),Z4095,(R (R Z7445 u16 16) u80 80),(R u8 Z372 8)⟩,⟨Z1242,(R Z4967 u91 91),Z1242,Z1242⟩,⟨(R Z2158 u46 46),Z5472,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u113 Z2927 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z559 u91 91),Z4314,Z7571,(R Z559 u91 91)⟩,⟨Z1425,Z5069,Z1425,Z1425⟩,⟨Z2279,Z5573,Z2279,Z2279⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z6877 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4484 u39 39) u91 91) u103 103),(R (R Z7717 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1643,(R (R Z5171 u39 39) u103 103),Z1643,Z1643⟩,⟨(R u49 Z2523 49),(R (R (R Z5682 u39 39) u91 91) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3577,(R (R Z7094 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3829,Z7349,(R (R Z190 u72 72) u84 84)⟩,⟨Z1146,Z4679,Z1146,Z1146⟩,⟨Z1867,Z5293,Z1867,Z1867⟩,⟨Z2792,Z5839,Z2792,Z2792⟩⟩,⟨⟨Z459,(R Z4142 u91 91),(R (R Z7468 u16 16) u80 80),Z459⟩,⟨Z1311,(R Z4991 u91 91),Z1311,Z1311⟩,⟨Z2192,Z5498,Z2192,Z2192⟩,⟨(R u124 Z2987 124),Z6807,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z585,Z4347,(R (R Z7611 u64 64) u128 128),Z585⟩,⟨(R u93 Z1489 93),(R Z5106 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z5603,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R (R Z6936 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u20 Z945 20),Z4525,(R (R Z7758 u64 64) u128 128),(R u20 Z945 20)⟩,⟨Z1729,(R Z5213 u102 102),Z1729,Z1729⟩,⟨(R u113 Z2557 113),(R (R (R Z5717 u39 39) u102 102) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3620,Z7128,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3642,Z7138,(R u1 Z16 1)⟩,⟨(R Z985 u84 84),Z4539,(R (R Z7775 u64 64) u128 128),(R Z985 u84 84)⟩,⟨Z1752,Z5218,Z1752,Z1752⟩,⟨(R u49 Z2577 49),(R Z5724 u102 102),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3850,Z7364,(R u1 Z200 1)⟩,⟨Z1158,Z4695,Z1158,Z1158⟩,⟨(R u109 Z1917 109),Z5302,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2810 u39 39),Z5859,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z475,(R (R Z4157 u39 39) u103 103),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),Z475⟩,⟨Z1322,(R Z4996 u91 91),Z1322,Z1322⟩,⟨Z2205,(R Z5512 u102 102),Z2205,Z2205⟩,⟨Z3012,Z6812,Z3012,Z3012⟩⟩,⟨⟨Z593,Z4356,(R (R Z7622 u64 64) u128 128),Z593⟩,⟨(R u29 Z1501 29),Z5111,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z5612,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3397,(R (R Z6941 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R (R Z7194 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u20 Z1003 20),Z4588,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1813 u103 103),(R Z5238 u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),(R Z5754 u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3879,(R (R Z7414 u16 16) u80 80),(R Z294 u72 72)⟩,⟨Z1196,Z4916,Z1196,Z1196⟩,⟨(R u8 Z2046 8),(R Z5434 u102 102),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2843,Z6740,Z2843,Z2843⟩⟩,⟨⟨Z503,Z4196,Z7501,Z503⟩,⟨Z1353,(R Z5023 u102 102),Z1353,Z1353⟩,⟨Z2240,(R (R Z5534 u39 39) u103 103),Z2240,Z2240⟩,⟨(R u124 Z3082 124),Z6834,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),Z4403,Z7654,(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R Z1552 u126 126),(R Z5133 u91 91),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2482 u128 128),Z5637,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3463,Z6995,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z7242,Z88⟩,⟨(R u93 Z1070 93),(R Z4619 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z5258,Z1830,Z1830⟩,⟨(R u113 Z2708 113),Z5785,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4076 u91 91),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u128 128),(R (R Z351 u72 72) u103 103)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z4952,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R u109 Z2121 109),(R Z5455 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2887 u128 128),Z6772,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z525,Z4227,Z7546,Z525⟩,⟨Z1382,Z5058,Z1382,Z1382⟩,⟨(R Z2268 u60 60),(R Z5555 u102 102),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6857,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4455,(R (R Z7696 u64 64) u128 128),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1594 93),Z5156,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),(R Z5667 u91 91),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3531,(R (R Z7069 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,Z7311,(R u65 Z130 65)⟩,⟨Z1121,Z4651,Z1121,Z1121⟩,⟨Z1853,(R Z5278 u102 102),Z1853,Z1853⟩,⟨Z2757,(R (R Z5817 u39 39) u103 103),Z2757,Z2757⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4106,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4973,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2175,(R Z5480 u102 102),Z2175,Z2175⟩,⟨(R Z2942 u125 125),Z6793,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z564 u91 91),Z4331,Z7580,(R Z564 u91 91)⟩,⟨(R u124 Z1455 124),Z5091,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2284 124),(R Z5587 u91 91),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3319,Z6891,Z3319,Z3319⟩⟩,⟨⟨Z926,(R Z4494 u91 91),(R (R Z7731 u64 64) u128 128),Z926⟩,⟨(R (R Z1657 u80 80) u128 128),Z5178,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2530 49),(R Z5692 u91 91),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3593,Z7104,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,Z7152,(R u65 Z21 65)⟩,⟨(R u20 Z991 20),(R (R Z4558 u39 39) u103 103),(R (R Z7786 u64 64) u128 128),(R u20 Z991 20)⟩,⟨(R Z1760 u102 102),Z5224,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2587 49),(R (R Z5728 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3855,Z7386,(R u65 Z232 65)⟩,⟨Z1169,Z4720,Z1169,Z1169⟩,⟨Z1937,(R Z5419 u91 91),Z1937,Z1937⟩,⟨Z2820,Z6719,Z2820,Z2820⟩⟩,⟨⟨Z486,Z4163,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),Z486⟩,⟨Z1329,(R Z5003 u102 102),Z1329,Z1329⟩,⟨(R Z2212 u47 47),Z5516,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3020 u60 60),Z6818,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z601,Z4372,Z7634,Z601⟩,⟨(R u29 Z1505 29),Z5117,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),(R Z5618 u102 102),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3433,Z6960,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R (R Z7199 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u20 Z1007 20),(R Z4594 u102 102),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1818,Z5242,Z1818,Z1818⟩,⟨(R u20 Z2647 20),(R Z5760 u102 102),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3883,(R (R Z7418 u16 16) u80 80),(R (R Z299 u72 72) u102 102)⟩,⟨Z1200,Z4923,Z1200,Z1200⟩,⟨(R u8 Z2050 8),Z5438,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2856,(R (R Z6747 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z507,(R Z4206 u91 91),Z7515,Z507⟩,⟨Z1357,(R (R Z5029 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2244,Z5538,Z2244,Z2244⟩,⟨(R u124 Z3092 124),Z6840,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z714,(R Z4424 u91 91),Z7661,Z714⟩,⟨(R u29 Z1556 29),(R (R Z5140 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2486 u80 80) u128 128),Z5643,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3489,Z7016,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,Z7261,(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),(R (R Z4624 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z5262,Z1834,Z1834⟩,⟨(R Z2731 u125 125),(R (R (R Z5792 u39 39) u102 102) u103 103),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u8 Z357 8),Z4084,(R (R Z7437 u16 16) u80 80),(R u8 Z357 8)⟩,⟨(R u20 (R u8 Z1218 8) 20),(R Z4957 u102 102),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z2139,Z5459,Z2139,Z2139⟩,⟨(R Z2891 u128 128),(R (R Z6779 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z539,Z4233,Z7554,Z539⟩,⟨Z1414,Z5062,Z1414,Z1414⟩,⟨Z2272,(R (R Z5561 u39 39) u103 103),Z2272,Z2272⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6863,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4469 u91 91),(R (R Z7704 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1627 u16 16),(R Z5160 u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2515 113),(R (R Z5673 u91 91) u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3555,(R (R Z7073 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3820,Z7321,(R u8 Z159 8)⟩,⟨Z1134,Z4660,Z1134,Z1134⟩,⟨Z1858,(R Z5284 u102 102),Z1858,Z1858⟩,⟨(R Z2782 u126 126),(R (R Z5823 u39 39) u103 103),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4119,(R (R Z7459 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1278,(R Z4979 u91 91),Z1278,Z1278⟩,⟨Z2183,(R (R Z5484 u39 39) u103 103),Z2183,Z2183⟩,⟨(R u62 Z2963 62),Z6797,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z569,(R Z4336 u102 102),Z7585,Z569⟩,⟨(R u29 Z1470 29),Z5095,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2288 124),(R Z5592 u91 91),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3325,(R (R Z6902 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z931 u84 84),(R Z4511 u91 91),(R (R Z7740 u64 64) u128 128),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5186,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R Z5701 u91 91),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3613,Z7109,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R (R Z7173 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u20 Z995 20),Z4563,(R (R Z7807 u64 64) u128 128),(R u20 Z995 20)⟩,⟨Z1765,Z5228,Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z5734,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3866,(R (R Z7402 u16 16) u80 80),(R u8 Z249 8)⟩,⟨Z1173,Z4908,Z1173,Z1173⟩,⟨(R Z1946 u46 46),Z5424,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2834 u103 103),Z6723,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z492,Z4170,Z7490,Z492⟩,⟨Z1343,Z5008,Z1343,Z1343⟩,⟨Z2219,(R (R (R Z5524 u39 39) u91 91) u103 103),Z2219,Z2219⟩,⟨(R u124 Z3030 124),Z6822,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z611,Z4381,(R (R Z7642 u64 64) u128 128),Z611⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5123,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2435,(R Z5624 u102 102),Z2435,Z2435⟩,⟨Z3451,Z6974,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,Z7227,(R u65 Z64 65)⟩,⟨(R u20 Z1011 20),(R Z4599 u102 102),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1822,(R Z5248 u91 91),Z1822,Z1822⟩,⟨(R u124 Z2665 124),(R (R Z5764 u39 39) u103 103),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u8 Z308 8),Z4055,(R (R Z7424 u16 16) u80 80),(R u8 Z308 8)⟩,⟨(R u8 Z1204 8),Z4927,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R Z5444 u91 91),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z2869,Z6756,Z2869,Z2869⟩⟩,⟨⟨Z511,Z4212,(R (R Z7521 u64 64) u128 128),Z511⟩,⟨Z1363,(R (R Z5035 u39 39) u103 103),Z1363,Z1363⟩,⟨Z2251,Z5544,Z2251,Z2251⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z6847 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4432,(R (R Z7672 u64 64) u128 128),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1566 29),Z5144,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2500 49),(R (R (R Z5655 u39 39) u91 91) u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3512,(R (R Z7038 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,(R (R Z7295 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1105,(R (R Z4632 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1838,(R Z5268 u102 102),Z1838,Z1838⟩,⟨(R u62 Z2743 62),(R Z5798 u102 102),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4090 u39 39) u103 103),(R (R Z7442 u16 16) u80 80),(R u8 Z365 8)⟩,⟨Z1229,Z4962,Z1229,Z1229⟩,⟨Z2152,(R (R Z5465 u39 39) u103 103),Z2152,Z2152⟩,⟨(R u49 Z2908 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z547,Z4240,(R (R Z7565 u64 64) u128 128),Z547⟩,⟨Z1419,Z5066,Z1419,Z1419⟩,⟨(R u124 Z2276 124),Z5568,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6871,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4480 u91 91) u102 102),(R (R Z7711 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5166 u39 39) u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z5679 u91 91) u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3566,(R (R Z7080 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z182,Z3825,(R (R Z7342 u64 64) u128 128),Z182⟩,⟨Z1143,Z4676,Z1143,Z1143⟩,⟨Z1863,(R (R Z5288 u39 39) u103 103),Z1863,Z1863⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z5831 u39 39) u103 103),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4132,(R (R Z7463 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1307,(R (R Z4983 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2187,Z5493,Z2187,Z2187⟩,⟨(R u124 Z2975 124),Z6803,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z579,Z4341,Z7602,Z579⟩,⟨(R u93 Z1484 93),Z5102,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R Z5599 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,(R (R Z6933 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z936,(R (R Z4522 u39 39) u103 103),(R (R Z7747 u64 64) u128 128),Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5210 u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),Z5712,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3617,Z7113,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R (R Z7190 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u20 Z999 20),Z4571,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1799,Z5234,Z1799,Z1799⟩,⟨(R u113 Z2612 113),Z5742,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3875,(R (R Z7406 u16 16) u80 80),(R u8 Z263 8)⟩,⟨Z1184,(R Z4912 u102 102),Z1184,Z1184⟩,⟨Z2041,Z5430,Z2041,Z2041⟩,⟨(R Z2838 u103 103),Z6735,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z499,Z4188,Z7495,Z499⟩,⟨Z1347,Z5014,Z1347,Z1347⟩,⟨Z2236,(R Z5528 u91 91),Z2236,Z2236⟩,⟨Z3042,Z6830,Z3042,Z3042⟩⟩,⟨⟨Z615,Z4393,Z7646,Z615⟩,⟨(R u93 Z1529 93),(R (R Z5129 u91 91) u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z5628 u39 39) u103 103),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3456,Z6989,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,Z7238,(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),(R Z4607 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,(R Z5252 u91 91),Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z5774,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4070,(R (R Z7429 u16 16) u80 80),(R Z347 u72 72)⟩,⟨(R u8 Z1209 8),Z4931,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u45 Z2084 45),(R Z5448 u91 91),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2878,Z6766,Z2878,Z2878⟩⟩,⟨⟨Z519,(R Z4220 u102 102),Z7533,Z519⟩,⟨Z1370,Z5043,Z1370,Z1370⟩,⟨Z2260,(R (R (R Z5551 u39 39) u102 102) u103 103),Z2260,Z2260⟩,⟨(R (R u124 Z3103 124) u128 128),Z6853,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4442,Z7688,(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1581 93),Z5150,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),(R Z5659 u91 91),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3525,Z7056,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R (R Z7300 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1117,(R (R Z4636 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1848,Z5272,Z1848,Z1848⟩,⟨Z2750,(R Z5806 u102 102),Z2750,Z2750⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4096,(R (R Z7446 u16 16) u80 80),(R (R u8 Z374 8) u16 16)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4968,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2159 u46 46),(R (R (R Z5473 u39 39) u102 102) u103 103),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u113 Z2928 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z560,Z4319,Z7572,Z560⟩,⟨(R u20 Z1427 20),Z5072,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 Z2280 124),Z5576,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6884,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z883,(R Z4488 u91 91),Z7718,Z883⟩,⟨(R Z1653 u80 80),Z5172,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2524 49),(R (R (R Z5683 u39 39) u91 91) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3578,Z7095,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3830,(R (R Z7352 u64 64) u128 128),(R Z191 u84 84)⟩,⟨Z1147,Z4680,Z1147,Z1147⟩,⟨Z1868,Z5294,Z1868,Z1868⟩,⟨Z2796,Z5846,Z2796,Z2796⟩⟩,⟨⟨Z460,(R Z4144 u91 91),(R (R Z7469 u16 16) u80 80),Z460⟩,⟨Z1315,(R Z4992 u91 91),Z1315,Z1315⟩,⟨Z2193,Z5499,Z2193,Z2193⟩,⟨(R u124 Z2988 124),Z6808,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4350,Z7612,(R Z586 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5107 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z5604,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3340,(R (R Z6937 u16 16) u80 80),Z3340,Z3340⟩⟩,⟨⟨Z955,Z4527,Z7769,Z955⟩,⟨Z1730,(R (R Z5214 u39 39) u103 103),Z1730,Z1730⟩,⟨(R u113 Z2558 113),(R Z5718 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3632,Z7129,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36219 ok36219)
