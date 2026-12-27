import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 9003074047650059616292) (lf 57349)) (node (lf 8486322024707295297670) (lf 109960827093064) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 864786791201767470) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1071941932995690510) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 918820090991370268) (lf 8781623065464292442182) (lf 9597722763)) (node (lf 1071952929991475342) (lf 7896026204447548293148) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7583932489) (lf 100063880265782) (lf 7583932489) (lf 7583932489)) (node (lf 70926084153393) (lf 972868789379727398) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14161436819) (lf 918841539252813888) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 810734799580200990) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 117661435084876) (lf 15101272279) (lf 15101272279)) (node (lf 9408965512754617893054) (lf 1062958374113345606) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 85837127663780156267462668) (lf 1335420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 1376368) (lf 4362592303) (lf 4362592303)) (node (lf 1056865) (lf 137998775795720) (lf 1056865) (lf 1056865)) (node (lf 3260709) (lf 118753161936904) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3482023) (lf 140746078847024) (lf 1204363)) (node (lf 11611234443) (lf 14362476630) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 95665833754670) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541313192) (lf 1071941933398343700) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 95118293049483) (lf 92369916772382) (lf 9445795942803289505896) (lf 95118293049483)) (node (lf 12282405043) (lf 7896125283639350624284) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 109964048269376) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329169461) (lf 10402431024) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230220957683957892) (lf 1144019866924638272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719529) (lf 918821193724297246) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810587) (lf 117656066375758) (lf 1810587) (lf 1810587)) (node (lf 141304291655872) (lf 1062977065811017832) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 6509813789) (lf 1144000076923781148) (lf 6509813789) (lf 6509813789)) (node (lf 12819226783) (lf 864785691690139692) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 138003205521416) (lf 1925349) (lf 1925349)) (node (lf 3211569) (lf 1071975465952673800) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 1153052355081388080) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 864783497901375516) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 139649654702126) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 1071941933532561430) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046286980976582788) (lf 13087604814) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64324987297813) (lf 9371900838335818137628) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854716052) (lf 9371900858127027437632) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 140204310421687) (lf 140754333728816) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14429708439) (lf 112161125793868) (lf 14429708439) (lf 14429708439)) (node (lf 2056381) (lf 94569275195436) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 116556554960980) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 1108015258960576620) (lf 3260681) (lf 3260681))) (node (node (lf 29140078338053) (lf 11275468878) (lf 29140078338053) (lf 29140078338053)) (node (lf 140750441922744) (lf 954857684640317484) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852597349) (lf 698140415009931276) (lf 7852597349) (lf 7852597349)) (node (lf 3408193) (lf 1152999578522746894) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 9664315459) (lf 1098987168514752580) (lf 13355835527)) (node (lf 34637904994343) (lf 6715398554930970476572) (lf 34637904994343) (lf 34637904994343)) (node (lf 129757137707148) (lf 12080513076) (lf 129757137707148) (lf 129757137707148)) (node (lf 140203773485231) (lf 1062939682415673380) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 711647915559436422) (lf 95668451278894) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857884217955877012) (lf 92369580572702) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 13422411848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419772) (lf 138003205521476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14496743572) (lf 14227767363) (lf 14496743572) (lf 14496743572)) (node (lf 8389140541) (lf 954875282463555660) (lf 8389140541) (lf 8389140541)) (node (lf 6376054863) (lf 15033401440) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 90163174998024) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 864790094165835828) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9371954890327439704108) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1130537656284774412) (lf 7449944167) (lf 7449944167)) (node (lf 3211601) (lf 9076861016248450646038) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548871) (lf 3211625) (lf 1062940778772693030) (lf 548871)) (node (lf 128105521160357) (lf 954875280852942924) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745223) (lf 900815590502498350) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 1153059502846640142) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7453250302387237781643) (lf 954848888547205148) (lf 9076870049835984470086) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 9371765730346996776988) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271052682756168) (lf 117659958689846) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 1990771) (lf 1062940781927301158) (lf 1990771) (lf 1990771))) (node (node (lf 46732801187861) (lf 954868679756505152) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 810734802667208734) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 9371954907919625748556) (lf 14564368585) (lf 14564368585)) (node (lf 70927023841345) (lf 1098987171132375110) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 990878240020267148) (lf 17046683715) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 17047027838) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095064) (lf 137999849668616) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211559) (lf 134148203773960) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 1071965570347876400) (lf 7158066364012550996100)) (node (lf 15771984011) (lf 139647641436272) (lf 15771984011) (lf 15771984011)) (node (lf 15570903238) (lf 954858786836348974) (lf 15570903238) (lf 15570903238)) (node (lf 16040960235) (lf 1130493676490096662) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787525) (lf 89620801503262) (lf 9076897092324469669996) (lf 112709673787525)) (node (lf 16308953267) (lf 918820094212669468) (lf 16308953267) (lf 16308953267)) (node (lf 64327672045589) (lf 918839884616663104) (lf 64327672045589) (lf 64327672045589)) (node (lf 134706416615604) (lf 118757658394672) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47832446984211) (lf 963880284506996808) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526453) (lf 963857189192777758) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 1144037459110920270) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 1099005862830047336) (lf 3187075) (lf 3187075))) (node (node (lf 158336117096476) (lf 864777999537930270) (lf 158336117096476) (lf 158336117096476)) (node (lf 4362575929) (lf 105564659515436) (lf 4362575929) (lf 4362575929)) (node (lf 1925351) (lf 138004547862536) (lf 1925351) (lf 1925351)) (node (lf 3375413) (lf 1153049056546455560) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 8707908139066776682552) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 1008898685977493532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551710733) (lf 7896071253637961613364) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307833233612) (lf 747687708499165220) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9961448981879698046982) (lf 783720904101576748) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973740197) (lf 123155772080156) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 1008911877164236864) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050111280365750) (lf 1130512370469748792) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 100615985488019) (lf 117653516173379) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 900818892795478068) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 1144030862041382996) (lf 8389369885) (lf 8389369885)) (node (lf 3440907) (lf 1130537662861443182) (lf 3440907) (lf 3440907))) (node (node (lf 10773348927598900822020) (lf 918828891647868972) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 614467) (lf 11543363628) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 828747552983023628) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 9076870019049658892302) (lf 3195205) (lf 3195205)))) (node (node (node (lf 891803995751956615) (lf 10939924592) (lf 1062968266563715140) (lf 891803995751956615)) (node (lf 25841409253391) (lf 783712102304301084) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449731143) (lf 7527136373262611120182) (lf 7449731143) (lf 7449731143)) (node (lf 131407344877742) (lf 1098968479434702884) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206178758790) (lf 954870335466537012) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772796951) (lf 6420241643651337650206) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 123158724870216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 138004547862596) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 116559507521614) (lf 4094009373) (lf 4094009373)) (node (lf 6375989279) (lf 17046683760) (lf 6375989279) (lf 6375989279)) (node (lf 3473693) (lf 91264028819464) (lf 3473693) (lf 3473693))) (node (node (lf 10847144907794593103878) (lf 864791193677463606) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 8264952088618760306734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 738675560569667598) (lf 7449927751) (lf 7449927751)) (node (lf 3408215) (lf 90164517273636) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 9076861025044543668262) (lf 1138821)) (node (lf 127555698237606) (lf 1144026465202847820) (lf 127555698237606) (lf 127555698237606)) (node (lf 7047028805) (lf 918829989012013102) (lf 7047028805) (lf 7047028805)) (node (lf 1621357445551800392) (lf 85222083657748) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 42334217805837) (lf 85769423708188) (lf 9003074076237361938520) (lf 42334217805837)) (node (lf 1369129474381430828) (lf 8265006121918684200988) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150867) (lf 1008906380411404342) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 1098969578946330662) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295408787) (lf 105564055928896) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 8265006123018195828766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 1144026463994871884) (lf 761931) (lf 761931)) (node (lf 70926889525345) (lf 1153030366660919366) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 2080563215) (lf 92369446895644) (lf 2080563215) (lf 2080563215)) (node (lf 8523341855) (lf 7527082324569524437036) (lf 8523341855) (lf 8523341855)) (node (lf 140752589652184) (lf 16844718088) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375405) (lf 1044943972181000200) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 1062977062656868400) (lf 2483101701)) (node (lf 26941055131661) (lf 756691609286066204) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 9371909855430677545006) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 137998776008726) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049477) (lf 1008913529518686238) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638579237) (lf 85769423798300) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 1008911876090347584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134705476960436) (lf 129752774836272) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10256777031044682629126) (lf 1144024269602144328) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 499755) (lf 9371954882630858309662) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 17046683726) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 1153059508886437992) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 1008893187614048286) (lf 319523) (lf 319523)) (node (lf 8657575993) (lf 109962706092076) (lf 8657575993) (lf 8657575993)) (node (lf 1990891) (lf 138005084798984) (lf 1990891) (lf 1990891)) (node (lf 3309881) (lf 1108016358136594440) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1543626759) (lf 89620802043934) (lf 9445795916415010439224) (lf 1543626759)) (node (lf 846771849111306380) (lf 774704903049543708) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7315496973) (lf 109963242962996) (lf 7315496973) (lf 7315496973)) (node (lf 1067481769849749676) (lf 828752501791981604) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87420906365067) (lf 94568939651116) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025317) (lf 85770229383196) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 12885819456) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 1062950677531951160) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782210711) (lf 639043) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 918839888374759488) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 117656066588758) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 1108019656671526939) (lf 3244301) (lf 3244301))) (node (node (lf 99517145063557) (lf 11543904300) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 116559775957036) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1130512367516958732) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 1153002877057630228) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188989884648439812) (lf 1597584) (lf 1153049056546455620) (lf 1188989884648439812)) (node (lf 91277957943850287122169870) (lf 9371729701549977747484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197523471) (lf 105565330604086) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584211053) (lf 91269867372582) (lf 7584211053) (lf 7584211053))) (node (node (lf 1187982) (lf 13087703092) (lf 1187982) (lf 1187982)) (node (lf 65424767508503) (lf 8264916051025648255006) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603593) (lf 139651399532616) (lf 48934106603593) (lf 48934106603593)) (node (lf 115457101795695841518534718) (lf 138005084799044) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1286299) (lf 15033983072) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 139649252048974) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 127553751703656) (lf 15101321375) (lf 15101321375)) (node (lf 3408159) (lf 118753161773064) (lf 3408159) (lf 3408159))) (node (node (lf 100616656707719) (lf 12214992950) (lf 100616656707719) (lf 100616656707719)) (node (lf 963880284776317062) (lf 819750794927980590) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 828747553117241358) (lf 6912794663) (lf 6912794663)) (node (lf 3342681) (lf 1062939679261065252) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3244399) (lf 1153022668266995760) (lf 1138823)) (node (lf 3020251147) (lf 9664692302) (lf 3020251147) (lf 3020251147)) (node (lf 57729259970569) (lf 963865983540903982) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 891797948303196180) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9887797121271134789636) (lf 10469531676) (lf 9445804941206451241048) (lf 9887797121271134789636)) (node (lf 1369155863667154988) (lf 9371810766343270563868) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 8929188018558074372242) (lf 12214829110) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 1153012774474874918) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295474325) (lf 12885450816) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558581) (lf 918821190637289502) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 1144030862041055310) (lf 1827037) (lf 1827037)) (node (lf 141304358772929) (lf 1062968269717995608) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 999903581552459926) (lf 85771571281948) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114341567) (lf 7896026213243641315372) (lf 17114341567) (lf 17114341567)) (node (lf 827427) (lf 16844881928) (lf 827427) (lf 827427)) (node (lf 3408175) (lf 1107994367903711240) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 1099008059235991600) (lf 2483200005)) (node (lf 59926672416805) (lf 711654510547943452) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 9371954891426951331886) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930661) (lf 891797948437413910) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 6346382602072256233604) (lf 13087522846) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987412517) (lf 8265096193911231774748) (lf 64324987412517) (lf 64324987412517)) (node (lf 990910679573217428) (lf 1144019866924728384) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 69826975162423) (lf 134150821412912) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12282159251) (lf 112161125695564) (lf 12282159251) (lf 12282159251)) (node (lf 1564861) (lf 139648580960286) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1008922872280514644) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 1099008061853302892) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 94569275457580) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 8265060173910305767468) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990819) (lf 140754333728776) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 9445795892225754628108) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764917767) (lf 105564056191040) (lf 972886377069330500) (lf 4764917767)) (node (lf 1062952877763625100) (lf 774704905331245084) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 120960038027404) (lf 117659824472116) (lf 120960038027404) (lf 120960038027404)) (node (lf 69826572574767) (lf 1130512369127571492) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96217938927759) (lf 94568939749420) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936804533563976614036) (lf 774711505488019486) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 1144019866925105216) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056435) (lf 1153059505665212472) (lf 2056435) (lf 2056435))) (node (node (lf 14563860629) (lf 139651063988302) (lf 14563860629) (lf 14563860629)) (node (lf 1548349) (lf 954873083440300104) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 1144031961553010774) (lf 6510338135) (lf 6510338135)) (node (lf 3490067) (lf 1153059509691744372) (lf 3490067) (lf 3490067))) (node (node (lf 8412526040113757855906) (lf 918829991159496750) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926090784102505085681668) (lf 963864886579478572) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 1062934733606715404) (lf 15906676901) (lf 15906676901)) (node (lf 3342663) (lf 738672805482364950) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006739467) (lf 783712101566103580) (lf 1108016358136594500) (lf 1006739467)) (node (lf 131404458746023) (lf 98966515908636) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510207049) (lf 7896125297933001785398) (lf 6510207049) (lf 6510207049)) (node (lf 7584210993) (lf 91269867536422) (lf 7584210993) (lf 7584210993))) (node (node (lf 82814444134824463330082835) (lf 107214598438966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855654) (lf 783713201815928862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509781) (lf 112158508171340) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445881521099734106334) (lf 140754333728836) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1286173) (lf 10939760752) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 123156577517664) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 85221680726024) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 140746078683144) (lf 3244321) (lf 3244321))) (node (node (lf 127005875298439) (lf 1008911879311720512) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 100067235512366) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 972862741193359374) (lf 15638257831) (lf 15638257831)) (node (lf 3539291) (lf 1153011673150652452) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90117) (lf 3228003) (lf 9076861023945032040484) (lf 90117)) (node (lf 101716168335525) (lf 109960827371592) (lf 101716168335525) (lf 101716168335525)) (node (lf 5973286983) (lf 8265006131814288850990) (lf 5973286983) (lf 5973286983)) (node (lf 16577781927) (lf 1130534357884059662) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 918841536836894748) (lf 9445705852119044259910) (lf 13624254603)) (node (lf 1071961176664260750) (lf 8264961085922410414108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7584096333) (lf 954863184077553718) (lf 7584096333) (lf 7584096333)) (node (lf 7584161841) (lf 1130522264866586662) (lf 7584161841) (lf 7584161841))) (node (node (lf 7748434236364146507923) (lf 105564055650368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 8264952079822667284510) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 1008918474234003532) (lf 14564384969) (lf 14564384969)) (node (lf 2105473) (lf 1130533262130511942) (lf 2105473) (lf 2105473))) (node (node (lf 103914386137229) (lf 1015875) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 11275305072) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490649) (lf 90170355646472) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309861) (lf 127550328700936) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3424627) (lf 972886377069330480) (lf 1335435)) (node (lf 15772000427) (lf 15033565280) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 1144009971320078382) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108407095464) (lf 1153006726691160084) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 112710479093899) (lf 107213659291678) (lf 9445804950002544263272) (lf 112710479093899)) (node (lf 12148170899) (lf 8265060165114212745244) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 918839882334961728) (lf 48933972254741) (lf 48933972254741)) (node (lf 64328208916533) (lf 16844881968) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1237015) (lf 918844280247222307) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 10603839518) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 1144031961552699470) (lf 1827027) (lf 1827027)) (node (lf 141304291655872) (lf 1130533264412213352) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 6510092319) (lf 92369581113374) (lf 6510092319) (lf 6510092319)) (node (lf 17114325167) (lf 7822284272944942678060) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 127553751547912) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 1153040260453302280) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 1153055653616320560) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 900812294920405020) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996997) (lf 7084369478396991160372) (lf 5167996997) (lf 5167996997)) (node (lf 110016824881924623630630988) (lf 1130534358420930582) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1171471) (lf 123156577935456) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 963856089681149980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 8265105220901695832128) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 101165472186424) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12282159239) (lf 112158508154947) (lf 12282159239) (lf 12282159239)) (node (lf 1564851) (lf 94569275293740) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1144030862041284692) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 1130538762238869612) (lf 3293449) (lf 3293449))) (node (node (lf 55528894341157) (lf 11275468912) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441906360) (lf 963864884029276204) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258181) (lf 738675560435449868) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 8781478919489890746382) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 13087408206) (lf 1107994367903711300) (lf 11208417415)) (node (lf 26941189316623) (lf 7084333436405832597532) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302214727) (lf 12080611380) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452463) (lf 1130533259848810532) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783705509597364358) (lf 11678277678) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 1008898686111711262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 1144024264971239496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 127553751547972) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118759605059732) (lf 14228676692) (lf 118759605059732) (lf 118759605059732)) (node (lf 4094074925) (lf 13691584588) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 139653010145376) (lf 8523604055) (lf 8523604055)) (node (lf 3375389) (lf 90164517175304) (lf 3375389) (lf 3375389))) (node (node (lf 30239724199943) (lf 98965710815284) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834058006599) (lf 11543642156) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 1107970729880502284) (lf 7986815079) (lf 7986815079)) (node (lf 3244369) (lf 9445795897723312766998) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3228009) (lf 1153012772662280230) (lf 155659)) (node (lf 101166412513444) (lf 112159850627148) (lf 101166412513444) (lf 101166412513444)) (node (lf 48933166964745) (lf 109962840309806) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621357445551800420) (lf 738675560972320788) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1155085) (lf 954870333855924252) (lf 9445804931310846591046) (lf 1155085)) (node (lf 62125695688749) (lf 7527136358968959959068) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271053890732104) (lf 963870384137617462) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 7986913395) (lf 1130533259983028262) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981059645083369476) (lf 954870336271843392) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 9371756724247253647390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 13691125836) (lf 15101272265) (lf 15101272265)) (node (lf 70927023743073) (lf 1130537660177088582) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 990895282651873428) (lf 17047249022) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341879) (lf 7527055302971760164908) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942040) (lf 3221446664) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227943) (lf 135247849619464) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1153030364848504880) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1179772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127557845983430) (lf 963865985285799982) (lf 127557845983430) (lf 127557845983430)) (node (lf 15906726059) (lf 747682760361295894) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293082253) (lf 107212987547678) (lf 9445831973799331790956) (lf 95118293082253)) (node (lf 16308920467) (lf 954848888547295260) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 112163071557696) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416484532) (lf 138003205521456) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 30238650327047) (lf 13423108168) (lf 30238650327047) (lf 30238650327047)) (node (lf 12416622761) (lf 117658348077086) (lf 12416622761) (lf 12416622761)) (node (lf 1728715) (lf 917582) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 1130537662458789992) (lf 3195139) (lf 3195139))) (node (node (lf 158336117375006) (lf 918821195066474526) (lf 158336117375006) (lf 158336117375006)) (node (lf 4362575921) (lf 864785694777147436) (lf 4362575921) (lf 4362575921)) (node (lf 1990887) (lf 130852286480392) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 1099008059235991560) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3539327) (lf 8781695115361749106744) (lf 1543577607)) (node (lf 90673421238059478307602444) (lf 11275567132) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6241755205) (lf 8265006135112823734324) (lf 6241755205) (lf 6241755205)) (node (lf 130307833233580) (lf 1130494776941264932) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9961593105863866925062) (lf 864785697394393132) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 99517816152213) (lf 1008892086760243228) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 123158187999296) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050111280234678) (lf 972878684984377400) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118208171532435) (lf 123156241842254) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 918833291304992820) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 123159664394326) (lf 15101305045) (lf 15101305045)) (node (lf 3490059) (lf 1108016360619688046) (lf 3490059) (lf 3490059))) (node (node (lf 99517413531813) (lf 94567664304172) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 94566322126892) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 85221546950668) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 738671705970737172) (lf 3227973) (lf 3227973)))) (node (node (node (lf 145136138895364) (lf 9664593987) (lf 1071975465952673860) (lf 145136138895364)) (node (lf 34637770711055) (lf 7895990175650529263644) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302181903) (lf 864791189248278582) (lf 5302181903) (lf 5302181903)) (node (lf 139654017663150) (lf 1107975678689460260) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 9731948684) (lf 107214464221236) (lf 9731948684) (lf 9731948684)) (node (lf 34638441930775) (lf 6641602572536254922782) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 13422690376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186634747998) (lf 130852286480452) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 237595) (lf 14362894422) (lf 237595) (lf 237595)) (node (lf 8389107757) (lf 123156577386574) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 139646433460336) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 891803990382395400) (lf 3490077) (lf 3490077))) (node (node (lf 10847144912192639614982) (lf 918834389206007862) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023060679) (lf 98967723868206) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 747682759824424974) (lf 7449927719) (lf 7449927719)) (node (lf 3424599) (lf 891802890870849572) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 9445795906519405789222) (lf 1204357)) (node (lf 127555698237604) (lf 116557896908878) (lf 127555698237604) (lf 127555698237604)) (node (lf 4899512329) (lf 112161863598126) (lf 4899512329) (lf 4899512329)) (node (lf 1621357445551784008) (lf 828747553519894548) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 9887797112474035109892) (lf 107212853608476) (lf 9076861052532334362712) (lf 9887797112474035109892)) (node (lf 1369155862660497452) (lf 864776897878818844) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14295916691) (lf 9371954895824997842998) (lf 14295916691) (lf 14295916691)) (node (lf 16443662515) (lf 1130537658029604902) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670547) (lf 105560633008192) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 864777997390446622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 116555749425230) (lf 761883) (lf 761883)) (node (lf 70926889525313) (lf 1153059506604736582) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 86441664369572064459407374) (lf 819740903752515612) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 8264952087519248678956) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 101165472088072) (lf 843877) (lf 843877)) (node (lf 3391789) (lf 1062958370958917640) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 1071984262045827120) (lf 4630585349)) (node (lf 24741897609229) (lf 6346391615862070296604) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 1008901981559586862) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1130504671606538262) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 107212987826206) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579221) (lf 10469621788) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 105560633098304) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 138004547862576) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238822162438) (lf 112155421147203) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516139) (lf 10604118046) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 139646433460302) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 1071986464089030764) (lf 3449251) (lf 3449251))) (node (node (lf 352291) (lf 86871083188254) (lf 352291) (lf 352291)) (node (lf 8657575985) (lf 900814491796176940) (lf 8657575985) (lf 8657575985)) (node (lf 1925315) (lf 135250333057032) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 1153052355081388040) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 107212988088350) (lf 9445804923614265196600) (lf 2617368583)) (node (lf 1062952877763674276) (lf 7822194192156302082076) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 112162266251316) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307430383788) (lf 90170355908644) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 96216999387275) (lf 94565516730412) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025301) (lf 1144000075715706908) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 105561438683200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1024123) (lf 1071957876786708536) (lf 1024123) (lf 1024123))) (node (node (lf 118209782145159) (lf 1597518) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056363) (lf 1008911880922333248) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 1144031961552912470) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 1108019659154571380) (lf 3162383) (lf 3162383))) (node (node (lf 125906229469349) (lf 94567664681004) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042086981) (lf 8265105209906579554348) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 972862741059141644) (lf 16443580645) (lf 16443580645)) (node (lf 3162439) (lf 9003074038853966594068) (lf 3162439) (lf 3162439)))) (node (node (node (lf 145140366778374) (lf 878288799225069596) (lf 1099008059235991620) (lf 145140366778374)) (node (lf 131403384971431) (lf 7527082315773431414812) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302231113) (lf 9371810780636921724982) (lf 5302231113) (lf 5302231113)) (node (lf 62129856946225) (lf 137999849750566) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1187980) (lf 878307492667850806) (lf 1187980) (lf 1187980)) (node (lf 30239992635415) (lf 774706004842872862) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 1008918473160114252) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304358953199) (lf 135250333057092) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1302683) (lf 1335408) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 14228455508) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 130852286586990) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 127550328537096) (lf 3490079) (lf 3490079))) (node (node (lf 127004935774343) (lf 918839886764146752) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035937878814244998) (lf 7896026214343152943150) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 85221681168398) (lf 16040927463) (lf 16040927463)) (node (lf 3359067) (lf 1071946878650023972) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 108856349327408) (lf 1204359)) (node (lf 7181017131) (lf 139647641436238) (lf 7181017131) (lf 7181017131)) (node (lf 7047159881) (lf 1008901980485697582) (lf 7047159881) (lf 7047159881)) (node (lf 128108541542568) (lf 1044920335634071572) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 86321394720907) (lf 13087506460) (lf 9076897081329353392216) (lf 86321394720907)) (node (lf 1466419) (lf 7527172387765978988572) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 139650191573046) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 1153059504457252902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147925125) (lf 13087801408) (lf 12147925125) (lf 12147925125)) (node (lf 171528109367350) (lf 8265060166213724373022) (lf 171528109367350) (lf 171528109367350)) (node (lf 1810643) (lf 1008923970718318670) (lf 1810643) (lf 1810643)) (node (lf 17249059040) (lf 1071975468972752984) (lf 17249059040) (lf 17249059040))) (node (node (lf 999903581552459918) (lf 1008892088102420508) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 8264961094718503436332) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 108862053597192) (lf 843843) (lf 843843)) (node (lf 3457327) (lf 1153030364848504840) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 1108015258624950320) (lf 4630683653)) (node (lf 33538393350157) (lf 86871887822876) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 11677859886) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 1044920335768289302) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7526974222789667537028) (lf 100066832859171) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638464533) (lf 954848890426392604) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 954868681635692608) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975031351) (lf 138005084799024) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429642899) (lf 112163273179212) (lf 14429642899) (lf 14429642899)) (node (lf 1548467) (lf 783720904437121068) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 123159530176596) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 1130537662727225452) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 95668787085358) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 112161729380396) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 698136016963354636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 9445804899425009385484) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 112159850332195) (lf 1044943972181000260) (lf 4765048839)) (node (lf 1433647) (lf 94568469331996) (lf 1433647) (lf 1433647)) (node (lf 129756131049612) (lf 123157382692916) (lf 129756131049612) (lf 129756131049612)) (node (lf 62129856700463) (lf 972867689868099620) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911371) (lf 107213927448620) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 783718704742776862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 918844282663174216) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056427) (lf 108862053597252) (lf 2056427) (lf 2056427))) (node (node (lf 14564139159) (lf 116555749425219) (lf 14564139159) (lf 14564139159)) (node (lf 4362575925) (lf 109962437984328) (lf 4362575925) (lf 4362575925)) (node (lf 6510338127) (lf 15033303136) (lf 6510338127) (lf 6510338127)) (node (lf 3195157) (lf 1153059509825962102) (lf 3195157) (lf 3195157))) (node (node (lf 8412490009117514285188) (lf 95667175931950) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 1008900882047959084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1130533258238197772) (lf 16443547813) (lf 16443547813)) (node (lf 3375437) (lf 9445471638550141501462) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2885787659) (lf 810733699330375708) (lf 1153052355081388100) (lf 2885787659)) (node (lf 131403384938639) (lf 7527091322972686172188) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583948873) (lf 112162400469046) (lf 7583948873) (lf 7583948873)) (node (lf 7584194665) (lf 137999849914406) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 8264925058224903012382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441764553) (lf 954875278705459276) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445881521099734106302) (lf 1130522267014070342) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1946329101) (lf 8322416707) (lf 1946329101) (lf 1946329101)) (node (lf 864795044384964764) (lf 15033761888) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 794717) (lf 137998238859272) (lf 794717) (lf 794717)) (node (lf 3178789) (lf 101159633616904) (lf 3178789) (lf 3178789))) (node (node (lf 8486322024707362447522) (lf 12886081600) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4899528773) (lf 819750798014988334) (lf 4899528773) (lf 4899528773)) (node (lf 16577847527) (lf 1044920335231418382) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 9445561718239270469668) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 9445795905419894161444) (lf 90119)) (node (lf 128104447402149) (lf 13422952520) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047028807) (lf 105564793733166) (lf 7047028807) (lf 7047028807)) (node (lf 15503777959) (lf 1098963530759962638) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 85767142006812) (lf 9076861042636729712710) (lf 11476787339)) (node (lf 1071961176664227982) (lf 100066027552796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7584096329) (lf 116560447045686) (lf 7584096329) (lf 7584096329)) (node (lf 8657969201) (lf 1044926383417786406) (lf 8657969201) (lf 8657969201))) (node (node (lf 1220629) (lf 105558351306816) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 810734801861902366) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493385) (lf 123158993305676) (lf 123709622493385) (lf 123709622493385)) (node (lf 70927023841393) (lf 1071965573368102982) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 121506572181645) (lf 1597564) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523358271) (lf 139649252049008) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474265) (lf 137999715434504) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326245) (lf 129749620391944) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3277173) (lf 1044943972181000240) (lf 1597579)) (node (lf 11745452171) (lf 1179760) (lf 11745452171) (lf 11745452171)) (node (lf 127557845983430) (lf 8265096203806836424750) (lf 127557845983430) (lf 127557845983430)) (node (lf 1925227) (lf 1153059503249293332) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 878307491057238046) (lf 9003083094431732973676) (lf 86321394720901)) (node (lf 16308936883) (lf 918820093407363100) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 7896125303430559924288) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724904574675183108148) (lf 108862053597232) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 30238650327059) (lf 918844288233209928) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639145) (lf 954849989938020382) (lf 12416639145) (lf 12416639145)) (node (lf 1827019) (lf 123152819290190) (lf 1827019) (lf 1827019)) (node (lf 17248813248) (lf 1071984265065775208) (lf 17248813248) (lf 17248813248))) (node (node (lf 6510092317) (lf 783713206245113886) (lf 6510092317) (lf 6510092317)) (node (lf 17114325151) (lf 8265006130714777223212) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 138004279394312) (lf 1876163) (lf 1876163)) (node (lf 3309873) (lf 1062977062656868360) (lf 3309873) (lf 3309873)))) (node (node (node (lf 90169886736517) (lf 3441023) (lf 891813885987291192) (lf 90169886736517)) (node (lf 90673421184014633310388236) (lf 918826693429919772) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928551710789) (lf 100067638165556) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 1130538756467507222) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 25840603750411) (lf 1376419) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 117658213859356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 117660629778496) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310192311) (lf 138001057873976) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429642887) (lf 112163273277516) (lf 14429642887) (lf 14429642887)) (node (lf 1564843) (lf 95668786544686) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 14228095060) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 1153059509154873452) (lf 3326217) (lf 3326217))) (node (node (lf 10773132750418740527108) (lf 1376400) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 565315) (lf 1008900880974069804) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 747682759690207244) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 9445624756539425865742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 123156242235488) (lf 1153030364848504900) (lf 13355901063)) (node (lf 61026184060967) (lf 7379481341585722294300) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449731147) (lf 139650057355316) (lf 7449731147) (lf 7449731147)) (node (lf 139654017663206) (lf 1071946881670430756) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 783713206245908618) (lf 13087653934) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1499191) (lf 92369580851230) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 116561655005256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672121417788) (lf 138004279394372) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14497022102) (lf 116556554731587) (lf 14497022102) (lf 14497022102)) (node (lf 4094074909) (lf 112161461338188) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 1144037459111149664) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 891802890870751240) (lf 3391773) (lf 3391773))) (node (node (lf 10846928735012479320070) (lf 98965711093812) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 11543740460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274567) (lf 698139315632504846) (lf 7047274567) (lf 7047274567)) (node (lf 3391829) (lf 9076897045045469675542) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 891803990382641190) (lf 77978150488493595035746308)) (node (lf 127554691580068) (lf 13691387980) (lf 127554691580068) (lf 127554691580068)) (node (lf 57729259986953) (lf 9371846805035894243374) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 747682760227078164) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 24740957888523) (lf 1008895937198424092) (lf 9076897071433748742214) (lf 24740957888523)) (node (lf 62126769446959) (lf 864776895597117468) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890715720) (lf 9371909859828724056118) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 111830139851395719213236274) (lf 1071947981182058534) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10537312403) (lf 1008911880586788928) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 100066161770526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638600) (lf 13691224140) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 70927023743041) (lf 1107994370387132486) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 990895282651873420) (lf 139648916504700) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228243487) (lf 8264925065921484406828) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 10402267144) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309863) (lf 140746078846984) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3187075) (lf 1044953867785797680) (lf 872488965)) (node (lf 1417261) (lf 17046831230) (lf 1417261) (lf 1417261)) (node (lf 127557845983430) (lf 117659421818926) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040943819) (lf 1130494776001740822) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479126669) (lf 954870333990141982) (lf 9445831974898843418734) (lf 112710479126669)) (node (lf 8929043885775664726162) (lf 963856087936253980) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 954868679756595264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 127553751547952) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47832447049751) (lf 13422362691) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526441) (lf 123155906297886) (lf 12953526441) (lf 12953526441)) (node (lf 2056403) (lf 8322416718) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 1108013062084804712) (lf 3219847) (lf 3219847))) (node (node (lf 158336117375004) (lf 86871082909726) (lf 158336117375004) (lf 158336117375004)) (node (lf 4362543153) (lf 9371810775139363586092) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 138004682096648) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 1108015258624950280) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 85771571191836) (lf 8781713129760258621496) (lf 2617319431)) (node (lf 103915460010125) (lf 7084324429206577840156) (lf 103915460010125) (lf 103915460010125)) (node (lf 7315497029) (lf 105565196386356) (lf 7315497029) (lf 7315497029)) (node (lf 1067481769849749676) (lf 90170355744804) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9961593105864873598986) (lf 918828892922937388) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 103916265447589) (lf 9371954881531346681884) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 1008911877969543232) (lf 47834326425623) (lf 47834326425623)) (node (lf 1112522164304265398) (lf 1044936279022436408) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488007) (lf 7516831811) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 12080971828) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1008923972597448790) (lf 15101305037) (lf 15101305037)) (node (lf 3522827) (lf 1130538762373087342) (lf 3522827) (lf 3522827))) (node (node (lf 95119098552453) (lf 954857688666898476) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 8265096202707324796972) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 137998105083916) (lf 7852564517) (lf 7852564517)) (node (lf 3260741) (lf 9445471637450629873684) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1188989884648439812) (lf 13087408240) (lf 1062977062656868420) (lf 1188989884648439812)) (node (lf 61026049777679) (lf 8264925057125391384604) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449862223) (lf 7822284278442500816950) (lf 7449862223) (lf 7449862223)) (node (lf 139654017630382) (lf 1130538757407031332) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9731948684) (lf 12080930868) (lf 9731948684) (lf 9731948684)) (node (lf 31339772698647) (lf 7084324430306089467934) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1144024264971518024) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634616894) (lf 138004682096708) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 253979) (lf 15033720928) (lf 253979) (lf 253979)) (node (lf 8389107741) (lf 1376334) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 17046683772) (lf 15101321431) (lf 15101321431)) (node (lf 3522845) (lf 4563795976) (lf 3522845) (lf 3522845))) (node (node (lf 100617059377319) (lf 100065222443062) (lf 100617059377319) (lf 100617059377319)) (node (lf 118210990497927) (lf 7084369475098456277038) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 85221681004558) (lf 7986798663) (lf 7986798663)) (node (lf 3490135) (lf 972867685371478052) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 9076897053841562697766) (lf 1335429)) (node (lf 1400875) (lf 9664593998) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 918829989817319470) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608430249) (lf 85222083821588) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9887797121270128132100) (lf 10469269532) (lf 9445795934007196483672) (lf 9887797121270128132100)) (node (lf 11216124835161333678124) (lf 105563585773596) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16309215443) (lf 12214730806) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 1107976778201088038) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 107215269527616) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 105563719991326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 14227767374) (lf 680011) (lf 680011)) (node (lf 70926889394241) (lf 1044953871208480856) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 855771350710796430) (lf 864776900026302492) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 98967589650476) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 138001057775624) (lf 876645) (lf 876645)) (node (lf 3457325) (lf 1071965570347876360) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 1099005860212703280) (lf 2483134469)) (node (lf 59926403964941) (lf 7526983236581629083676) (lf 59926403964941) (lf 59926403964941)) (node (lf 7181295691) (lf 123156980039726) (lf 7181295691) (lf 7181295691)) (node (lf 68726792478797) (lf 85222218039318) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552835717) (lf 10940039198) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864371) (lf 85770229104668) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771093) (lf 12885540928) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826975260727) (lf 130852286480432) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10256777044239291965446) (lf 954875276826345539) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 417835) (lf 86869741010974) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 963886876006727764) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 1130534364192292972) (lf 3482023) (lf 3482023))) (node (node (lf 417827) (lf 10604380190) (lf 417827) (lf 417827)) (node (lf 96718788228421268288241712) (lf 918828887218683948) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925283) (lf 138005219033096) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 738667307924226060) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 94568939913260) (lf 9076897063737167347768) (lf 4764852231)) (node (lf 1062944631225090188) (lf 7895981168451274506268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939107644646129676) (lf 12080234548) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 137999715696676) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 107213927350316) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915996881045) (lf 10469998620) (lf 103915996881045) (lf 103915996881045)) (node (lf 103366625961301253300994070) (lf 12885917760) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1040507) (lf 1130534360702631992) (lf 1040507) (lf 1040507))) (node (node (lf 7896026205551422750854) (lf 8322138179) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056347) (lf 12886278208) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 14362312790) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 1153055653616320539) (lf 3244303) (lf 3244303))) (node (node (lf 99517413499013) (lf 1144008873016803372) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412128261) (lf 963864885774172204) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241445) (lf 1044920335097200652) (lf 15638241445) (lf 15638241445)) (node (lf 3227975) (lf 9076861015148939018260) (lf 3227975) (lf 3227975)))) (node (node (node (lf 145140366778372) (lf 92369916755996) (lf 1108015258624950340) (lf 145140366778372)) (node (lf 131403384971407) (lf 810733700068573212) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510207053) (lf 7896107283534492270646) (lf 6510207053) (lf 6510207053)) (node (lf 7584211049) (lf 828753601303609382) (lf 7584211049) (lf 7584211049))) (node (node (lf 1204243) (lf 900819991971561526) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 94568603549726) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549291054346977352) (lf 112157702864972) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 141304358887647) (lf 138005219033156) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269907) (lf 917571) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 117659019378774) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 85221546491912) (lf 14967038111) (lf 14967038111)) (node (lf 3178785) (lf 129749620228104) (lf 3178785) (lf 3178785))) (node (node (lf 100617059360903) (lf 105562780581952) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 8264961095818015064110) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 891797947900542990) (lf 16577798375) (lf 16577798375)) (node (lf 3391835) (lf 1098968476816900132) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 118753161936944) (lf 1335431)) (node (lf 3154468875) (lf 116557897138260) (lf 3154468875) (lf 3154468875)) (node (lf 5973286921) (lf 95665028448302) (lf 5973286921) (lf 5973286921)) (node (lf 1049465172316979368) (lf 1062934734143586324) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95117487743115) (lf 1144000075715076124) (lf 8781713156148537688168) (lf 95117487743115)) (node (lf 3691421747) (lf 109961632350236) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 7527172407557188288576) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 101165472088112) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 105564056027200) (lf 14295408773) (lf 14295408773)) (node (lf 171528109367348) (lf 918821192918990878) (lf 171528109367348) (lf 171528109367348)) (node (lf 1810635) (lf 117655261069390) (lf 1810635) (lf 1810635)) (node (lf 17249059008) (lf 1130537661385048152) (lf 17249059008) (lf 17249059008))) (node (node (lf 8191210140077751713934) (lf 85771571560476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 100067101294636) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 138001997414408) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522863) (lf 1044953867785797640) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 1153051255569743920) (lf 4630814725)) (node (lf 59926672416781) (lf 774711505353801756) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 1144009971320356910) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 1130531059885998102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046286980976582794) (lf 107215269986368) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64325255864357) (lf 116558702215196) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098997070630109332) (lf 116561118134336) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13798732086116386390102) (lf 135250333057072) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10671546503) (lf 13690830915) (lf 10671546503) (lf 10671546503)) (node (lf 1548459) (lf 918828893258481708) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 9371954912317672259668) (lf 8389402717) (lf 8389402717)) (node (lf 3211529) (lf 1108015258624950299) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 105564391735360) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 918828890305691692) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 698139315498287116) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 738668407435853838) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 112159850332227) (lf 1062958370958917700) (lf 10134610055)) (node (lf 26941189349415) (lf 774704906136551452) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464460) (lf 1008905280899776564) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438094895) (lf 1044925283906158628) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96217938911367) (lf 864786796906020910) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 864783498035593246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 112163608428616) (lf 135804250415255) (lf 135804250415255)) (node (lf 70926889558125) (lf 138001997414468) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14564139157) (lf 116561319690324) (lf 14564139157) (lf 14564139157)) (node (lf 4362575917) (lf 13423149128) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 123153624727648) (lf 8523620447) (lf 8523620447)) (node (lf 3277077) (lf 891794094777597960) (lf 3277077) (lf 3277077))) (node (node (lf 8412526037914533249156) (lf 95667176210478) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 123156845821996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008067021611172) (lf 1071941932861472780) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3457357) (lf 1153003976569258006) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5033271307) (lf 864776894858919964) (lf 8560262136579375169606) (lf 5033271307)) (node (lf 855780147877691534) (lf 819740899323330588) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7584096335) (lf 1008906378532208694) (lf 7584096335) (lf 7584096335)) (node (lf 62129722695729) (lf 891803996086911014) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 13087719478) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 783713204097630238) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384981) (lf 116561923440716) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099733975230) (lf 1044943975603830854) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4093878285) (lf 13087244400) (lf 4093878285) (lf 4093878285)) (node (lf 1564735) (lf 123156577615968) (lf 1564735) (lf 1564735)) (node (lf 8657838169) (lf 85222083428360) (lf 8657838169) (lf 8657838169)) (node (lf 3195173) (lf 891813885987192840) (lf 3195173) (lf 3195173))) (node (node (lf 8486285992611741450374) (lf 105562780958784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964805) (lf 9371765740242601426990) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 1130531059349127182) (lf 16040911047) (lf 16040911047)) (node (lf 3514795) (lf 891802890871013412) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3178857) (lf 9445831934216913190948) (lf 155655)) (node (lf 128105521160359) (lf 112159850348620) (lf 128105521160359) (lf 128105521160359)) (node (lf 4899528713) (lf 900815588220796974) (lf 4899528713) (lf 4899528713)) (node (lf 1908841) (lf 1107970730014720014) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 107212853329948) (lf 9445795924111591833670) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 819740902410338332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513262256589733960) (lf 963870383332311094) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 111225898279995991999184944) (lf 1130531060959739942) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 46731190509587) (lf 107215269249088) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968418967) (lf 98966650126366) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272277) (lf 1008918475039309900) (lf 15101272277) (lf 15101272277)) (node (lf 70927023841377) (lf 1130534361642156102) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 846763051944411276) (lf 17046986878) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 1376380) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942040) (lf 91269867290632) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162407) (lf 130849266237448) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3162487) (lf 1062958370958917680) (lf 1597587)) (node (lf 15772016811) (lf 9664692336) (lf 15772016811) (lf 15772016811)) (node (lf 14497161414) (lf 116559910174766) (lf 14497161414) (lf 14497161414)) (node (lf 7449976939) (lf 738675561106538518) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743109) (lf 918841536971112478) (lf 9076870070726705397868) (lf 95117487743109)) (node (lf 12282388627) (lf 112160655638556) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 8265060184905422045248) (lf 51132995510293) (lf 51132995510293)) (node (lf 134706416615636) (lf 138001997414448) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 47830836371475) (lf 109964249645128) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288703145) (lf 116558836432926) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056415) (lf 15033172046) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 1130534363923857512) (lf 3162371) (lf 3162371))) (node (node (lf 158333969612828) (lf 819742003264143390) (lf 158333969612828) (lf 158333969612828)) (node (lf 1581121) (lf 864785693971841068) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 129752774836232) (lf 1876131) (lf 1876131)) (node (lf 3162419) (lf 1108013059601661960) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3473791) (lf 9445624779629170049080) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 92369446354972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 864790089736650804) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 1153059503383511062) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43433863667727) (lf 1597608) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025196665124454420) (lf 9371909845535072895004) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254343) (lf 9371909865326282195008) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050111280365782) (lf 891813891691561016) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14429905047) (lf 1144026463994478659) (lf 14429905047) (lf 14429905047)) (node (lf 1564827) (lf 1008901985317683246) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 139652204838996) (lf 8389369933) (lf 8389369933)) (node (lf 3391755) (lf 1099009161364930670) (lf 3391755) (lf 3391755))) (node (node (lf 10773348923200854310916) (lf 864785696119324716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 94565516820524) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 85221546786828) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 9076861011850404134926) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 9664593955) (lf 1044953867785797700) (lf 13356032135)) (node (lf 61026184060943) (lf 7527055294175667142684) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989319) (lf 7379562420672666271798) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712696983726) (lf 1130534359360454692) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 783713206245908614) (lf 1144021519413788718) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339772796967) (lf 11275583518) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076770979996205891734) (lf 117661166649416) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852565098911132447113276) (lf 129752774836292) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14497022100) (lf 14362632278) (lf 14497022100) (lf 14497022100)) (node (lf 8389107765) (lf 1144026466813460556) (lf 8389107765) (lf 8389107765)) (node (lf 8523604047) (lf 1015920) (lf 8523604047) (lf 8523604047)) (node (lf 3440925) (lf 1153011673150554120) (lf 3440925) (lf 3440925))) (node (node (lf 10847144912193109418018) (lf 12080775220) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217785703672605851654) (lf 139649520484396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 698140415144149006) (lf 7047274535) (lf 7047274535)) (node (lf 3424597) (lf 747687701318516772) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 9003074048749571244070) (lf 1106053)) (node (lf 1044936279962468516) (lf 112159850725452) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5973286981) (lf 8265060175009817395246) (lf 5973286981) (lf 5973286981)) (node (lf 1621353597059760200) (lf 1130494775867523092) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42333143932939) (lf 1008913529384468508) (lf 9445840960107865620550) (lf 42333143932939)) (node (lf 62126769446957) (lf 7822284264148849655836) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 123157516910646) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1130534359494672422) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925139) (lf 1008913531800387648) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 7527136360068471586846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 139651667968076) (lf 778333) (lf 778333)) (node (lf 70927023611969) (lf 1130538759688732742) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1302559) (lf 711654512695427100) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 7379508371979579588652) (lf 8523341871) (lf 8523341871)) (node (lf 140752589668568) (lf 8254783496) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326247) (lf 972886377069330440) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1071975465952673840) (lf 1409359877)) (node (lf 26941055131685) (lf 139647641436284) (lf 26941055131685) (lf 26941055131685)) (node (lf 15571026121) (lf 963865986091106350) (lf 15571026121) (lf 15571026121)) (node (lf 16040943787) (lf 85222217875478) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552868493) (lf 1008895937332641822) (lf 9445840982098098176110) (lf 112711552868493)) (node (lf 1482805) (lf 1008892084881047580) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 963875879145553984) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1103514964915290292) (lf 138004279394352) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10256632915856606773254) (lf 13423370312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864792845495992488) (lf 1008893186271871006) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728667) (lf 1015886) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 1130538761970434152) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 954849992085504030) (lf 303139) (lf 303139)) (node (lf 70922862534705) (lf 7527172396562072010796) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892515) (lf 134150821412872) (lf 1892515) (lf 1892515)) (node (lf 3277113) (lf 1153051255569743880) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764803079) (lf 107212853870620) (lf 9076861034940148318264) (lf 4764803079)) (node (lf 130303739076749) (lf 7527046286976412385308) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167947789) (lf 7527172400960118521908) (lf 5167947789) (lf 5167947789)) (node (lf 130307833036972) (lf 137999715532836) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 9961593105864873598982) (lf 918841537910636588) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101716973625493) (lf 10469900316) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003799) (lf 9371954901322555981888) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050110474928310) (lf 1130531062167699512) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118208171532423) (lf 13087146062) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 12215189558) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 14362214486) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 1153059509289091182) (lf 3195149) (lf 3195149))) (node (node (lf 125905692598437) (lf 94567664582700) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 954857686519414828) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 891797947766325260) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 1062930883168043028) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188989884648439812) (lf 1335440) (lf 1108013059601662020) (lf 1188989884648439812)) (node (lf 91276186993368266130636814) (lf 95667980976156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449731087) (lf 8265006136212335362102) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696983726) (lf 1153059504323035172) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9731948684) (lf 12080144436) (lf 9731948684) (lf 9731948684)) (node (lf 65424767508519) (lf 7527046288075924013086) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 13422788680) (lf 53332287348821) (lf 53332287348821)) (node (lf 115457138711704186097745982) (lf 134150821412932) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 221195) (lf 15033172035) (lf 221195) (lf 221195)) (node (lf 12953559221) (lf 11275305038) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 10402881584) (lf 17114603743) (lf 17114603743)) (node (lf 3359007) (lf 108856349163528) (lf 3359007) (lf 3359007))) (node (node (lf 96218610196615) (lf 100065222721590) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575462789314) (lf 7379517380278345973806) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 137998239137806) (lf 7986798631) (lf 7986798631)) (node (lf 3277145) (lf 1044925280483147812) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1062950674377408560) (lf 1597573)) (node (lf 3154485291) (lf 1179726) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 954858784151945262) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 137998641954836) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9887797121271134789642) (lf 10940022812) (lf 9076870059731589120088) (lf 9887797121271134789642)) (node (lf 1369155863667154990) (lf 864776898684125212) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14430134419) (lf 100063880544310) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 1130538757541249062) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147990677) (lf 12886237248) (lf 12147990677) (lf 12147990677)) (node (lf 1515577) (lf 109961766567966) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 116556554731598) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926084087873) (lf 1130531064315183192) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 999886538786652302) (lf 918820095554846748) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 810742499248603180) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 10402430984) (lf 942181) (lf 942181)) (node (lf 3359023) (lf 1098987168514752520) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 1071986461069115440) (lf 4630618117)) (node (lf 26941055082509) (lf 8264852999531353325596) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214667) (lf 1008901982364893230) (lf 5302214667) (lf 5302214667)) (node (lf 68726792478765) (lf 137998776172566) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552966797) (lf 10603749406) (lf 112711552966797) (lf 112711552966797)) (node (lf 29140480991253) (lf 1144000075715428380) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269854716114) (lf 105561438404672) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69826975162455) (lf 138004682096688) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10671546515) (lf 963882476215304259) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558540946620442) (lf 10604216350) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 117661971955796) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 1099008059235991579) (lf 3514795) (lf 3514795))) (node (node (lf 1351843) (lf 1144001176435408926) (lf 1351843) (lf 1351843)) (node (lf 141300197744825) (lf 7822338316140471222316) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 140747891277832) (lf 1990851) (lf 1990851)) (node (lf 3473723) (lf 9076861010750892507148) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617434119) (lf 95668451541038) (lf 9445831945212029468728) (lf 2617434119)) (node (lf 1062952877763674252) (lf 8264916049926136627228) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 129757137707210) (lf 116560312827956) (lf 129757137707210) (lf 129757137707210)) (node (lf 69826572574799) (lf 891802896575283236) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 96216999387271) (lf 11544059948) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322458773) (lf 139648446742556) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 139650862661696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089211) (lf 1130538758749208632) (lf 2089211) (lf 2089211))) (node (node (lf 12416376981) (lf 139646433083459) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150015983770) (lf 918844286421270600) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 139652339056726) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1153055655428358260) (lf 3293455) (lf 3293455))) (node (node (lf 6641602578041397330052) (lf 864786795630952494) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904130) (lf 117659287601196) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 1130531059214909452) (lf 16443613413) (lf 16443613413)) (node (lf 3293511) (lf 9445795896623801139220) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138699) (lf 107213659275292) (lf 1153051255569743940) (lf 1138699)) (node (lf 105015105872015) (lf 8264952078723155656732) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583948877) (lf 109963377180726) (lf 7583948877) (lf 7583948877)) (node (lf 62129856913457) (lf 1130504672680280102) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675923) (lf 900827140072210486) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 774706005648179230) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346960968) (lf 13690847308) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 141304358887615) (lf 140747891277892) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1269899) (lf 1597552) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 14362673238) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 137998104625160) (lf 17114587295) (lf 17114587295)) (node (lf 3211553) (lf 130849266073608) (lf 3211553) (lf 3211553))) (node (node (lf 127005875364007) (lf 954868683783176256) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 819750797209681966) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1130512367651176462) (lf 15638257863) (lf 15638257863)) (node (lf 3490139) (lf 1107975676205858852) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 130849266237488) (lf 1597575)) (node (lf 11745468587) (lf 14228258900) (lf 11745468587) (lf 11745468587)) (node (lf 7047028745) (lf 11677581358) (lf 7047028745) (lf 7047028745)) (node (lf 1049465172316979368) (lf 1130533258775068692) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112709673787531) (lf 1144000075715338268) (lf 9076861061328427384936) (lf 112709673787531)) (node (lf 92487031301390908245950482) (lf 7822338307344378200092) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 900825483825446976) (lf 64327135158293) (lf 64327135158293)) (node (lf 64329148440629) (lf 138001057775664) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14295670933) (lf 1144019869408149568) (lf 14295670933) (lf 14295670933)) (node (lf 12416639157) (lf 112160789856286) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 14362001486) (lf 2056413) (lf 2056413)) (node (lf 141304291655872) (lf 1153059507812696152) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 4362330141) (lf 10470162460) (lf 4362330141) (lf 4362330141)) (node (lf 17114325175) (lf 7527136367765052981292) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 118757658394632) (lf 1892581) (lf 1892581)) (node (lf 3178801) (lf 1062968266563715080) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 1108016358136594480) (lf 10000375941)) (node (lf 59926403915789) (lf 783718704608559132) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 11677958190) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722466349) (lf 1062934734277804054) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980775231620) (lf 112163273637964) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 954848891231698972) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 954868682440998976) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310421719) (lf 138005219033136) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12282224791) (lf 13691805772) (lf 12282224791) (lf 12282224791)) (node (lf 1548443) (lf 1008900885806055468) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 14227996756) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 1108015261108060268) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 112161461502028) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 9371864818334892130348) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315726437) (lf 1130484879725854732) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 8781397854696597929998) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 112163273441356) (lf 1071965570347876420) (lf 11208351879)) (node (lf 61026184060971) (lf 9371720694350722990108) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472097464460) (lf 9371954894725486215220) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110620845065368920025317422) (lf 1130531060825522212) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6420178585566483398790) (lf 107214061289518) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002839869819446395028) (lf 918826693564137502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 109958679609416) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419804) (lf 118757658394692) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12349259924) (lf 14228414548) (lf 12349259924) (lf 12349259924)) (node (lf 4362575901) (lf 112161460961356) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 1144037459111051360) (lf 6510338079) (lf 6510338079)) (node (lf 3162391) (lf 1153003976569045000) (lf 3162391) (lf 3162391))) (node (node (lf 8412526040113556504708) (lf 11678122030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 1008900882853265452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1098963530625744908) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 9445624760937472376854) (lf 3178833) (lf 3178833)))) (node (node (node (lf 80396297311661228071944203) (lf 878307490923020316) (lf 8707836089169320017990) (lf 80396297311661228071944203)) (node (lf 1071961176664260774) (lf 7822239228152575868956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510190665) (lf 12214452278) (lf 6510190665) (lf 6510190665)) (node (lf 7584194609) (lf 1130512369261789222) (lf 7584194609) (lf 7584194609))) (node (node (lf 12013723795) (lf 918839882200670272) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 95668115193886) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509769) (lf 9371900864724097204300) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445881521099197104318) (lf 1130531063107223622) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 33537050976269) (lf 139648916504688) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592311) (lf 1144037461929738336) (lf 4362592311) (lf 4362592311)) (node (lf 794713) (lf 85222217662472) (lf 794713) (lf 794713)) (node (lf 3227941) (lf 108856349327368) (lf 3227941) (lf 3227941))) (node (node (lf 8486322021408760414342) (lf 1144019868133081152) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 7527136368864564609070) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1062934733740933134) (lf 16040911015) (lf 16040911015)) (node (lf 3162467) (lf 9445624768634053771300) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p29880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c43245217811603ca8f6c3ad0635461e8f686488f93461c3e4521583060482909c03323d548462fb920f879a108c1f9520d836217c40f5514d8bf245323a3c74700fd48160d882ed03d648143c3520b84c607a2904c3c7036217c40f583e905ca130c366520784b603a2902c82d0e7601ca901c7d723ee07a2900c3c70bda131c1f451ff874a47f62bb8198a3f7203430751f98d961b342fd8cc8a3ef1fec3c651f58a4a115a8f9d169100d47c613281e8a3df192c8f6c5b10d4d47ae1e285cb09420f72274ca17144a195c51644e789ce148c27451e980ce44b28f3c4a307b947960198070a3c70bdc8e651e18bda13441f451dfa36e013c8eec80d23b701c4189c7fb0e850c461888343062504c60288191026147662e9861ea39b06c48e651d7873243028eac78b0eab20a43aa51d389b60fd28e8c1b103d2473e8c68070a39b179c02b81ea87df0f341f742e380c20fca16fc2e306760b7a8e5c54b239315b42c4511180ce44428e3c1410aea13928e2c1190aa612ea8e1c4d907dd2e5e1b0835b06ba2e5a8e0c51f0a320e7c37e51bf836e01040eb46b18d422af2355c54b0a0a1622329c6b10b461aaa327c6530b42193a8dec8390f2b20843ca51bb8b1215bc8dcc71d0b1d46de2f2860ea36b085c138483384e220cc41a8798a367020405c51b18d1e1aa2100c39d074208028d7c39b0615433e2dc8028901f09c436a90ce8f271ef440745918b221e4a0e3c1af006a08fc0e351ab810200a2367d0ed06ae1a5c15646cb8d9616ac367516f866e45bc4184591906a210a089c1132355163e2c885190b1d46b642587bb866e1f143dd42fb85f621143d6c82b0f5946ae2a990b2831b05c40c651a98ae216228d3c0810175469604080e0a3471bcc33242218376088401451a187ce45f4039519f809e46028cec2ef03d5466e1ca83b8a333096c3345197803a16ea8cac5f107cf0f1c1f3518b8062462a412c3c700b60fa23c0c781103620928c9c33f06a209428c8c1b90bfe16ea8c7c1b105ee01ac0f5918d8cd61cea8c5c1af080e01340e3918980de1df63be9187905e1cf2405c80b0f4720a43d151858c1a07a48c1c66b100d1e7e416879ea3030f1c1f3917f80de45f63e9882d0e7545ee00d802101c145e620f84051b3945de2569175906e1f9e41587e6a2e716ec36c86950a6945c62f9861a948f291c23e8a48a2df21043d9516d87020ed28b5c3610dc10f6e1e283daa2d320b43e951678a4214cc22c5165835e071a370c6d30dc1458e13e86688dbf1b4c36f51618da60d9c370515f8be618628aec3c50b8610441ed515b8cd2087c1ab51598b8610543075157828215d40ce40c18aee0e9437f40bd817a004406047ff873a1ffa8aac55108b1454e36b85730d8a1bf26b2c36b0c821b920ccc173033133262b786d70e320e6437f472d8e0a358a1e1c3c3199e33243828ccc87870f0c6af87091ab90f0e38687131ac90f061e1833907811cae006872d0e554546316843e87ef01941e684df0c020fda8a7c5d5040a18728a6c1b90602081c0ff514b8cee178430851498b8a071a8a3c4d907e945162e9861aa2870aa41ab51418aa21172380c6d70e0144fe40d87ae8eb720bc3ad4817905a205a701ce031c0214d23e7c7fb0f9d44f6417877ca2771a3c36651398bee44da3c2c0fd06ad1cc63988784811305dc04447ef90361fba1f8c3cd07e144de1e683f2a26b17f4302827ea25b0f348965133839a00a2898c6290cc900262f18008a25f1b5c10085ff0c061c02896c60507e544ae0dc8200a16f153c85b512986f2062a893c111023a00a2892c5b10d51062e2a9818aa247154425c5121879a0fda88fc32d21e144761e6860507ed443e0b8910ea23706e43028200a2330dcc1df475190521d42886c17122191d763e6881b0eb9204e4148812a22f1a3c35351158a9a1162889c82f0f91444630281fe8fdb20d43c947eb8ffa1fb2399c7330fd5443e2aa910d86e60632885c7cf0ff61e0a884c37121d542e62aa90b88df71b5c37d4009801200042e183db0c1e441e3e4882f101144160b9817701c1440e314864aa2031eac4158836a1ff087c13f50fd8bea1862311c59f0d911886310859f0c4543ee2d585b10cc943e62cf85a10cc943de39b883a903f17ec36447358e6a207a86fc36921bd43d641f8830a1e71b542b386570dd543c61b883b8a1df0cb41dc50c186524302876c1bb037a0d5a875c21f04ad0a1e0618286a1d30cf413f50d38da6434a3b2c8350ec9439e86c83b4a1cb072c1ba825097670d841ae8bb2a1c70f3c1e8853489af123c26b50e18c7a091a86fc5490c7a1b9286ec2a121b7087c1ba8356a1b3431c3e050d786ee045c85950d5864a0592869c5490dc5434608f81668fff05cc09f81988cdb174c30c466b905a1e1a073c66b0b5219b2072c0e50032039a3e1c84b076a1ce639c87c28f3b1ce43ce47298e521ffc2ce50cf8dde211c3cdc8210f35433663b831918a1432e1d183950e391e5e4208796a19303ec014419b82e6066a863c83510651dbe420876e8ee721243fe8772907f210441f50c587720cec18650c3864e43061b783b8a17f087c85ec37504a542ee41f88410f7d42e60b880b7216f0de40c647378e6e1daa0c5c1710232062a85ac5b10b5205cc0cc8141027e1b32859c171031542c623e848319ed) (ReplayFast.packedGroup 6 0x4572974c4a307b14b9e2e8861aa5cb120c51252e38b7a45c2970c39f06ad4b7e19e818ca5bb17f489052db900e4a5a8c1c0530d06460a245c57f09154b661d292d78aee066a96ac5c30c1d49d601b9274a5a71a3c92f52d18b960f72967c1eb0fae0fa2966cfed09963fda965c263231d4b261b990b2a58f0e5c0ca52c5983204b45f852c38bea4982960c59307b54afe29285888c271ee43e544f58afe13d2308c6130b26184295ec571032d4aee2358a16833b15dc0ce52b98876022295bce571cb214d295ac44f07b54ace8839296a307460c94b52b1a52e170c01d880922260f72946c5e507cd014e029928ca543179c0f452978b86183293fc5d10c3149d6227915ca29345248ca52538b82184a921c09b0051482687d86c6a40743e48af51f79086431c3de51e18ae2066a8efc5f3226147562a78188a31f032c8ea81e8a30b015495685f104c645263ec878f03d144be2ff81fca1c318141fa50df8bee0fd2062c0c50e55359602d92089083012c8c74835881a477a417c5e7230920b62df927e905705cc94b48298bd2480a411c1b9225d20861b590e0900b1024943480380924a323fec67324e91fee026920a8ff3015c92147f780b647da3fac3c723c11fce02d92528fc706bc8a447c58da63592373c6d30dcd07160d781c4839306bc0e4418182d606021ebc3c507ad0f661e283d887bf0f141ef419382da064a0f2c1b103c90fa61e383e883d306c40f441e78362079a378c6d50de11bb636a86ec8dd71b5437547bd8da6437a371c6d30dc50f961e383e48dcb1b4c37246ef8daa1bba20ac41525411d2e3e2874a8edb1f143b647a78ffa1e9a07cc7fd01f11c9e3fe87268e8b1ef43a2472f8ff61cba3abc7fb0ead1f7641087dc8d1b20ac34647ab90561eaa3acc8350eb11d2641a87488e8f20d43a347b590821ed23dcc8290fc51de641487788e9f20bc3a7429f905a0a7a006c82d00191a36411868c8b3b20142ce47b79006167228bc7f90a2d1ed63f985168f4f1fdc28b47598fea145a19bc7b9066d1d363db83368e931ed419b429f8f4e0a7a07cc75901f101fe3a4807e8e971d3403f47278e9601fa006c72700191cbe397800ca3df175c8f752af8b62192a956c5f100b64aae23583e6a49f05c4927525780aa495a954c54f2351472e27c91caa41b016c9065237881648da171c3cd05c508060dc8200838f17240e3519580b646528abc17322ad45461e79150a54f0e54878514f8bf2453a85bc171216d040e0ba81028d371b6434d422b837608aa37cc6d70df11bf636b86fc8dff1b5c37f41fd837207f20fdc1b903f510fe1e7843e830f05c40c3418982e206220efc1b703bd07760db81dc83b306dc0ec41db836e076a318c6db0c610fd61e683f4855b06f4156449987a212620ebc1b703ad065e0b98196833b05cc0ce419582e60652869c36d21a549de3009276a29b018c8a65153873e454a060c6d70181446e033911aa54b0d2c1a2830ca54702043d7c1370051165620a87ae84b3165432f425584aa0cf412c529d8a2e0cdc94e87f6a3cf10548f352a18076479a94fc5fd226d43761cd90dc8ed71dac19b929d8ffa1ee294dc5ff0cc91e3e3de878e812705ec049525f8bf6497a8c2c1b104ca19dc8c25299a306183235ec5970d79206e31485ba8f5f00ec8ac910723cd0c6e40d87af06354a5e0dc8201032947ce8f9860ca52b06e4181860303f548960dc9224a38718048e147e5906a1f928f3c3c50b86479a89dc603060644ea949c06722390f761e283dca523170430741eb836207aa920c1b10bce4902901c1b124ae09b4901525f8de61b1a8f6c5d7222d1ec603982e50e871d0c3fd87b123d944460dc91108f0f497c3c3528f805e01c28f8c1b123e144461809110a51b179c905528b80c24482944c5c30bc219dc30652878b8246da912c60324494a1631491a2a507441c8db52818c5219223c9c7930e8949fe33e860ca4fb01ac11e874305261fec3d2527b8bee49e61fc9136a3a701948e95277879a019426f83f487e70f3403383f2902320bc4084753905a1d4a40cc829103149d611e85c708a648fa939c787105a49c639d806aa4df1e7c149526d804203a2923c1b1248d207632f878f0f7a2072935c56f0b1949a611e84530129499e1d682968f6721043d983368ec31d8440d8740a4cb06c41318073231a0792931c4a30076042a905c1b12415498634786c68fa71f4c92fc82d0e7601ca92ec6cd24b7168c30d40758ba201d292cc2bf0956042a92bc5e908e20f9a92ac5b10cd1494e176920ca4a30e6486144c18372444225ec4bd0a3613023eac0cb0eaa1f52927c5530311493630d924b8b4219a2924c5f50c35491e0f482970f3f1e7c3c352458076128c07b83dd02661f1c3afc82d0ebd490e2cc859324830bb40f5519d8362467291fc6270c8948f626186caa47700fc86451d38bee0f3421191d2a47316b42d7802885fb0bf41ab51f7878e0bdc8f0920d0faf47dc3eb5147879a17d42119146a46f013c9004801905e20042ce52358cb635a20ffc1b903fd209e4168826a4671cf40365231806648be8f5922d8f9201b2915c021017d48a62e8921ca44f06c4026919d8bde467203ac6290c9901ce039800100e9489618181fea4470f1401983dca44318a4334521f8be619a290ec2070c35486e116864ca433)) (q (ReplayFast.packedGroup 6 0x40447d682090baa00bc024806b0e7a1cec889866b2416164c2cd85f1210a4cfc84984a501ee3f84032913907f247669889074894b1d6c7d6802f04e640440d88fc700921cac03c8fb70082077415782d1021612948544f438b9a0b04035877d039109e6021936284e741d4990909f1f5a3f1c0248051006609cc85485cb04f2413c7a1900300d61cf4889913d03920b047ea815d2126105c8f54f43840e1d0e2ea917084f33eb4019805126b61cf489e935326ed09ce990909f1f8e47641029003262a3eb40198fc7009240ec02885ff2642427c3a1806d0e7a444c139913d23b2081480185cf07b611047a1904f006a3edc8b2822d0e7e1de47f082bb1faa09e401f8019017e05e40c883ad034d476602885d322e13d0e2e9820722e120ae10281dc84f34c8484f8f431e7e09e42e791d884f33eb40198fc7009201442ff9321213e1d0c036873f0ef21cf489e911307b61104990909f0ba601448b8820520064594116827901e202f23a1c5d307f21862349cfad0066126c25a934307b909e681d9321213e09cc7f08fc700a217fc0bc882b0322069c1d6828f209e081c5724273a642427c7d68fc7207601442ff80491e863cfc031914d209e1d0c0ff912b040a096c13c8273200600c4035873d0e7e444c89e87a326a642a498a82af05763f540ac80fb21260eb414881c3046e3edc83a841707ba126c90a83570d260ab29bbd0030baa4dda98acfad009200c4035873d227a4c540e45377840a45c23a1d321213e3eb47e3903b009241d41728fad229a413c019874300d5485601f921487e701442ff83f31f594d7e02185db05ae0772990d35f210a4c8481d53758d061842990c0510bfe019c93c868326414d7e7d68fc7009210349af85e525571cec8b492aaa6434c849af53738b8a00d28a8c3932181020e0419150a6e34c84039536f80de4c861899320a6db1e8c149536b8bca103401893698b8a4372317c62f04550fce1fc840d07e6421297ec5c50bc219dc97e8034a6cf00b4024806ea6cb080c888535f80e63eb2853c02d0bc219d486e405180a2427c7d6841f214d4d2e22083daa3f70c4c8fd534180de3eb2853d0a700a2427c7d6903b00e60c4c406914aa673183491dc80d23e70c4c03950dda3ba183213bc5e10cea11a48f942018b9e4c42028c051210a4ce483a90a700a242142f48fad006611a48cf405180a2429c7d68f431e7e01841008001009601347f0901123a6424c20e80730e7a444c89e907521ba400c13b804100863edc9a08fd4a1bb3eb48e99093083a06e403083cd26a243747db8fd5010248ea100c05100c249ec853903b1f5a08047ea802f00d61cec335914f20221cf489e911300a201847a18f3f20ea4d047db90dd23b3400c0208276a1bb3eb401785f70b9e072498893310582424c82790a90846081c8ec42019f5a4d249ae903b214e014403083cd1f5a01bc39e873b0e7e444c33587a30f72453c80881b921ba3edc040803f040200a407d8fe0a1bb4374021900326a241d286ecf431e7e41d49a8900304ef081486e42018246429c81d914f202206e402880610bee0f34040803f04ee44ac0fe8029054e081c187820101d147c609984c32241453e2f591f084ef00fc81d90a700a219e47a18f3f04b60a4c116914f26be09dc9a5535f830600fc0408061079a43b4938c10d0051453e0408061017e110424691390afe108c8494051a076429c7d68fc704ce453c82792710cd61d4c9af9011229a3f842378050a4e3453c82793651f5a012493853659f5a00ac018802f20063f549b1c2090baa4d8616781dca29f3eb48a7935d806641d28a7cfad2076429c024935b0e7a1cec89e866b22d24d7c80885f926c242149ae914f200619b49a990a8a6c34ce492b535f8bd61fea9a9c2bd26a54d767d6804920764d6c853935d0e7e1ee41fc8423212619e4245535d88de429a9adc06b1f594d660329138a6af11049aac5cf07b54d1e2f5802d268d4d4e2e681c8a6a3173c95a534f887218c29a6c5f705c54d2e80885eb03d14d267d6841320e94d1e13691d0a68b46340f45343882e424a9a0cfad23024cf4842533f8bee108c30f533da272108c22792e921254cee30281fca30317a4027802d08d2460299cc4071f594cde024917f24ad4cd634184050c1947ce8f983e6a5eb4bd41ed4035806a08dc8b25333a62a400a998c03b05760722997c05705da07aa996c5c320e94cae2ed81dc90170a4c4058610a65302bc22d53278276040a992c5d503b54c8e1ca90c2a5fb44f497e5321901a184298fc4b9263b148c2c4531b807a173c98882bb26331f4439881c8a62f0eb40d653158b9e41d2989c05b0be247c2988c4a307b94c3e87a86eea61b132420183e8a1bb17e42ea81ff03fa077486e81daa6170dc41dc834504ad460e08b83770aaa42ca230c5e72305116e22d851d08c14c262f8805b04ca11a48a452e980764ba2941c5c3250649d2983c27b0bfe44aa897c27b225d4ace9599274a60b03dc097530386460ee2980c7950e991f5602a925704ce1f5297fc6830cea3fca113c2270b75033e8838610819b033c00280cca5fb202430452dba2d24b6a97dc26713b54be62d48648a5df1aec63f405180a24bba97bc4430f694bd68838608a41317ec90452f3a1f245c2978c5f325cd4bbe0c880cea5db155496452eb889a) (ReplayFast.packedGroup 6 0x1cec39f85f10cd645a43bc932f03d207ac1f48fe104b6097413082e5098619a491885b3031e0eb40d380771f6e0104951407785fe04c410290110412413c33583f30be207ac173932f1fc206c40db8fad00660f1479e8f4102f605f47ea8337008603ec014815900ee424c00684c501f1145e7d6803305fe0fe41f980510be6002c1e6806108464d0489090930e7a1cec2619113227a19ac3af91eb2152145c80186911fc21d2c7db844f267a0f647ea849b05ae194a3a5c2ff0262081480881b71f5a00cc1f9800b0082020401480fb02963f54074931104b6164c0f4469185fe04c4104904f040a40440db8fad00660f141f9800b0ff20bb492283db02663f5422780f5008646ac7db45179f5a00cc84983f923d642a417f81310c2e002c02885cf26a2072498883dd1f6e0abc7ea849b01021ab401f85b90d2243ec014857301f613921f9c05105fe17cc0058fad008e012c026804f1fc24044842827b2236051c89042ff801601447d6909f05fe400c28b804b009a013c7f09011210a4d9413d83f32236413c3d8903a8e4f020407945178a2e421484f80510bfa002c03092791f5a40ec2bdc68326e103f607e82ac8a2f3eb49ae92648757017c98341ab886e1d2c3938517066e15ec1d581aaa4cb427c7d6840d26820c4c406903b1f5a10349ba523180ba49b40aa51e7806246249b942ff9f5a0bfc842804f213e40ec341936a85ff06fc098800b00a217f4030912123ce3edc0408213041a4c1c13d923105fe03a42ba8198a4634c1c13d815101d1479e84f80510bfa002c03092791f5a00c40df813120764dcc109820d0f064c1c189830100de012c7f0474d8bce0134950874d03d504c6098903a8e9b0a741c3844b84e21e6c3a64131a6923eb4028800b018a40440268131200600c40378313101a1d043f7844b00c217f489084c3043a476484f842309ea424a8ecc5e70b8a1a0c306444ba10a4764028800b018a40442f893491f5a04c48018031009a3cf47a0919f00de1cf439d9113227a19ac8b49165039248340f483e906c60a741c382170ac20cdc83a846307b60f74225848f0f4d47660989332843b018494f413180a23eb4098821d07f24a7c2039084843b47647ea935f21523eb4028800b018a4044026821d210a04c494f91e7213e17042f3923b0c1d479e7d6842320ea48c484951d98262087484280510bfa448494f907523b2427c2ea861aa3b33eb4028800b018a404402691d90a06424a8ecc02f251e1f248f3512f809a48b27e3d22d093d1e7607989be8e870104079421d80a208743a1909e893f12ac968427389860b94967421da65a3eb410e8fd5005e20d210ecfad26be42a42e0879c8263002c02e8061210a3eb4098909f081a09cc02880c5202217c47f0804d1f8e0b3c7ea802f00e21cec33581e901ee48341c38fad081a01341678fd5005e01c439d9169232a119c39e875b05a242a4157810b093e08727e3cfad001601848428131213e003c0ee85bd0f3b41d4254c033106908767d6840d0be20f1c02681b10016030c02886551e7a3d0415782cf05a23f54854802f0b8201c439e873b06261d6c395866b22d2203408581e9232a4cd4254821d08c609c43ce851684e7014400580c5202217c47f08fad009a481482741318baa45c402840c580be44ba005c13100163eb47e3804920ea00cc037873b0cd60314139901124ca400c021936323b149967d690750066002c7e3804900de1cf48898131018a057484991eb262a055c7f08317227a041413990111e7a3d048b281c906c640ec117926505e60bd43d987a905894c5e189880d2483179c30746938bce456209ac03f242a048487692428263413c0058fad1f8e012483a803300de1cec3af866b04e640440988fe10fe60bb49029241210a177c84f819102ca04d421184c307dd04c6827800b1f5a3f1c0249075006601bc39f87790e7a444c06280fb02b2424c8f590a9262a04c4349857f26f24c5c81d5379818a05e49bc812082634c540058fad1f8e012483a803300de1cf489e80c5055e04c29bccfad20ea00cc0058fc7009201bc39e911307b644f40628043007e400c7db809122c94d6e1b983b8a62b002c7d68fc7009241d4019806f0e7619ac13990110b264c52098c1c905ae400a005c0511f5a41d420c909f0be6100484283f907de130c20b909323a63f8413990111f8e01249ad873b0ea61d7c0c8813100160324131903aa6ef0494395535ba0ea3eb40198fc704d7012403542698b8a00c42f380490e7a1cec89e866b0fc6072440192a103d60a741b1826904d64c163d98791048d49563a28072a3b3427c401903a894b16ac92a40c584e640447d68fc700923f5401784a5209e01ac39e80c522263f8498285930be2179c842909f23a647629a1c02f082e4c42982cfc71f5a012413990111faa00bc9a140c58e761d7c335873d03624cbc17680f70b3607940629304a68701ac39d866b262b482c81d41c585760712252cfd5094a427c98a903aa643136c890531584e640447d6802f1f8e0124029878d0626107c03744a59f5a00bc7e3804900d609cc8088fad094a400c0178fc700921cf439d91130cd640ec9058f430b2617c485490850ba64c548ecd093083a476298ac0510be6108c30c51d99f5a00bc8ec44a5894a40ea8edc78d07f2476a252cfc704e6))) (q (q (ReplayFast.packedGroup 6 0x110e28a8443095d0a1623a8c9e85030a141a28280a49f046492751fd86ee4ed25d9c217048d2e5e04580ec875306b46508a05162e06b49bc8b9719e247f458b8b970752153c1c1856f0b12141c6778bb3279233aa1d4c54f278a4f3c1d683b1075233c42b7858909da141c6288bb119ce33bc6758ce50c7a150c24786a10dca20dc41c87e70f2a12c408282bb279a06223d3c7a70dc94ee636293b8a7a7128467252a58ca6410a7d6c1ed254a09fa5cbc54f172e4f146734b97962e28145cb8fad19ca046428393d29f5b4f3c628856b0706123c7d686b30d7631dc9ec8cdd015a0cdc677833b06721c242a19399061e20c4091876f0326030c07653d9a79e314467785410ad61b540b68709273220c49ec87b49f5b4f3c6288fad19dd4f662198ce09f5b1c242a18fad27314f5e0a28164a7ab17540ef53d3972e059a9e8c3a30dfd2e5e0d68b17172e4de49e7c54f21ad4f3604580ad0496190466e53cb8a0e46ea5cbc1ad162e47f49bc8ca119d6153c8dd8b97062e141c677838327932ec4389828f0c7a0ed43e090c70dca150c67253c7815a06229e2c56d0a0216229ddc3990e324eea0d6c1ad19d54f0e1ca827e858b1a8416253c1872a43ba500c47d14014efe1b99302835b06b450253bd8ada1404272851b0b114ec62b583910d764ec29ddc36f06520ef29ced39d106d4ee60a3830ea59f0e442b586ee835b2c5c0d692cf274e33a49dbc48319b94ed608b8186a74717640ed41ad962e47f40d68bb1153a33bc9d18cdd0a9a4ebc6788705276a1ef29d1c47719c11db61ca90c087e70da481d86a10eda20f49d141ad8af20e9c0bc837303164e9c2a783f3035a42cc04d80a50ef2043408b873f19ba2ec431f864f125e24ac6728cdd0ca6314467780290d42011c8398fab07aa01b29dac831107e4e4467053b38a8e1b92982c21726091a5634a8498a76304b437887738ee6064a9d7c71924d51e463d9879104854eb62ec81d8856f0adc0c053ab83da09fa9d4c33d06720cec0f6827f0de60c329d3c0ad221d428e07390a2a74b085c1458246a74719042a386e6a74320fc9ae47c58a8e1f12880c6a122014e7e1958166a73b1f9c258539b83ea46ba9aec56726b94c0e1c99302a7330d9c35086e2a3fb47f458b539786420ee29cac1cb05460b629c9c54d0b114e260539388a72315a41c8935ca71f072c16c538d8bf218629c5c6590ddd4e2604e8028a70f072c10553858a4a11729c1c7b50fce4e0622184ac8f4f1e9c41d537fa1ce1b8a9bec63b26f70ed486c86e4a6cb02bc07952718a9e42dc859803f014249c2880c36722021b8a9b1c05f050547f68fe8a04a6930de49a451fda3fa4d94650837926c54de69b18ca0a6cb47f494f93651941124e2498102a6cb4d249b1c19f15394d7632b86eea693153c3d8529f99d2068c65051fd86e2281494f839923fa0ee41df90c106460cb43818c7719d24d7496780ab26914d7610a8c5107120a74677816d0da614f41b387b310621b8c35092cf031633929a4c18704ae094408a933ca683094499ec5d903b94a7e94f8cf0a6670cb40b2532d822e0b7298ac37121914c1e24884e2a53f4a7c9678a0525a302ac07952cf99d2068454e52a38156061a94fd29f259e0f0294fd29f0e0615ac1c8837119d62a74677836d0a92281496783b9254e0d14605865925454b3e1968b5ca5471bbc42190c70dca18cc31d8257015e337294fc3f30156281217cc25d05f149e62b887fea4db46f4121517d8daa1aec14e917ca0070e8480152658bf61b1a922c65d0ddd353e35d8d4ea20344041625219811606028fec3990e320efa8d6c105097146ae3208ad0a32b43d437148498f4e21228bed1ad0de143261ca83bea1530e54141509f8ace0f8c35d84f1091e134a849c54f2591421635d86eca0eb148c25b504f853a1eca81dc3630a820244808c1090301400e06c91e09fc3141c2a5858a9fab0cb41e04fb78e320e6488c4fada1ea1bb27a0c0d9050507ee2fc81fa8fd71fac4244f3d8bb607623fcc43f0a691ec6055818c8e97094411186488d23175c90c86a88d1b12d432941d78086075a28bc1ed04f913162ea81d887e7153c88643378a9e063217fc06507e10bd61c9832307790b9e026840b0be201c48be83e8806b173c01a422fa66206163be807281f300fc0908171030a14d2005c051001601dc10e908505fe4d2411783f30be63eb4038873b0cd603e433485a10c3108be9ae8fac8263017486440f987e6002c028825b04f6404403fc5f103d101de81d8fad20ea00cc1e282ff02620fe41f980510be6002c0618f3d1e82145c842807700be01748088fe1036217c4173873d0e76444c89e866b22d21fcc90681e9232a0fa4827812905e6096c12e84cd04121cac3349003086e18942e7880126a20f740e4869f0d1a01fa03bd0750a2e42147d6803307f20fcc00580511e7a3d0403b90030b9e05f47db808101f23f84173873d0e76444c89e866b22d20f6c1ee9165039215041b1822f08860cdc80885f1241a46541f482f5053a1584247929c866f09ec1d580e701d20e7c8fe42e787f20fcc9a0417da31200d207cc077200641d428b84270b9e3eb401983f907e601bc39e913d039205647ea82bb02b6413a03bd0750a2e42147d6803305fe04c41fc83f300a217cc00581b7040a08249a09011209e) (ReplayFast.packedGroup 6 0x3b9c00383f9080244e478040079dce49f473085d51c3a33ec39e873b22261d6c335800724c63c049038e89040a17e430d520782ee05cc2f887fb240d498e2ea85f724c6108c8a3861f001608141048e89233a3b42931ce1d1dce3c6422792e8800f1754003804f009a012c7808e891c7e08148e981d91e320abc9314cfb99f649540378f191c7e013c8e98f00a4fb00d43c18313279a3c8493e8f01009e100403753cd806a1e0c189841926ce01bc97e8dff009a3ccc9f5827b1d1149f601a87830f9e49ec9a85255809601aa67dc41d00e52cee1fc807288a301e404a41c7867e0d4412b81c71aea08f611e85330a4211742288b3a838f4f8493e81c71baa00ac6e5841925d6206692a87d0838f071c93e88191b9e17f49f085330a42117433f93f30086372c9f18dbd226e448421193cd1ba6128c67d53f3a4fa19fc9f0802b27ba370c2e493f30efe1e0c3d183130526096c9f5826b1b75206693e93e1080e00ac027806f0e7a444c0158818a7e74f748b28dc2a7e3013c0bb817301d209ec6e293df8be24fb29edc04f0cfa16fc20693dea4fb4f8c299852108ba08f4934c33f06a2095c59d50dd809a179c9f64bb587f2107c10e8efc967703cc4e4480b809e01aa3fec171149e14842978109176e142425c465fa45a0f6a322c17702e609ec07441c7838e096c3228dab1aea19cc11e82930f4220443fe8d968c8b0d441a381c704fe0a0c12d93e10056197c9ee86450b9245943bf87a30cfe0a4a32fc351068e071c13f828327c20cfc12b85330a42117c12d802b0cbe202c3398bb524fa372c2008b3a976b19cc037873d0e7e444c3d18bb49017096c6ee8eeb047a114c59e82051e4a19f420c880a8cbf001432f80730e7a1cfc889874f0f4643746ee92691dd543763398bb5852608f440ccdcb0b8e4f8c1ed465f809e0fe459d88190cbe3c1259dc3f90cbe373a40cc673047a0a4c3d088110ffa3b6c32fc60505c5191601585330a52148429793dd1cca19cc59d82930f4a0c4c039806b07f2013c86e41c7a7c2197c9ee88190ce6071c6c186450f3e3922322c65f038e360c19f835104ae4f8440c867327ba00ac3228b3b22562ed41038e5127b61cfc3d183ad05314f6e039802b0a6614a4290852f07f201ac027804b256e389c0a390e0976b00ac3398d831676084c72e83011c4e012c03585e10b7e19cc29985290a4214bc39f83130f4620345da860d1bd20fe420690dd85c64ada59dc5df0c0a17e472b8e5d009e16fc20690dc8c8b05dc0b98b3b04ce03a46f441c78c8a4f8432f881927ba19cc0e3877f10261e8c5da87fd02ee05cc0748df28c8b4f8432f881927ba1912853c04d229d19166e185c90ce6189c01591650efe204c9f18644976b099c14948199cca17246ee81c70f061f3c40c4b8b81d2380a40ccddd00563bac22983db082636aa32fd3e1067e0d4412b853302e21484021845f0cbe3bac6ee8e2108a608f40bd8a4e902b17e40fe465f8a4214cc22f93e1067e0d4412b86270ce6205440c8dcb1aea171c32f8dc503fa177c2fc93db1ba920660bb8173047a20642298b8b176a03a49f74bb5971614a41a381fd0c061c045df865d1769206611e8d97103239e40fe86050bf23b6c771804f081a16fc853481984ca2cea40ac673008600ac0e88819047a20546cb93f11cf21e7e13285eb009a0a4c3cf81e8a7e3081477185e1083e48ec4164815847a05c422985c70ffa2e2c5278b91102a09943e783db07be04247068d7d040a106470d48198ce6189c6e58d750b8e197c6e282051baa17849ed465f82ee05cc13285eb009a07a43c588190cbe03a42378dbaa7bb4fc49ee8dd8a7e308dc11e8e60a7df4fbc13382631d194fbe29985290a4214bc6f582651c054fae0bb817301d14f9e0748deca7c30cfc1a882570a6614849f08eb11b8e4fac22e8e4d047e11449f353eb9b8e3ac40ba8177036e00a475083cd08a6171c01b8ea527d60f6c3e88d8d0e8a4f929f5c4011b194f869f0853302ea14840bb93eb047208f46e181b70052117c9f1867f12754fb60bb817301d2096c8e853eba7c20cfc1a882570a66148422f93e327cf05d40bb88cd119e00a29f0c17502ee4f840148ee7067e0d4412b81b71cc2376411b85330a42117c22788cca7c30cfc1a8825727c2376474483cd1e02016c2f88ee7006e05dc0b98da7080201bc39d866b2416481e0f492071bfd4f8629981750a4205dc0dc8029079a169422f93e11bb23b9c780803727ce39840ed82051b4e3c849f4c41923f7013c2f285c323f601ba9f3cee7046e113c46753e5809e01ba9f0c5210a66117c9f085210a66117c11c88cf27c711442268dcaa7c316941e693e1047a114446753e19b96373c6e185c703b608146ba8dd500661064027867d27bf179486e53dd8472370a9edcdcb1aea106499c414f8bae12da0a5c14b029e00a29ecc55d0daa05ac29f8758a79b124427d84b8a6f30b5c9bc53c9844a0a0a1cec3cf08ad05461ce857502a206629dac5ab0b3e1ab294fc42f084e17dc8905071873a04fc0ca4fa98aea05040cb43318aea05040cc424b873a05340ca424584960cc41224995932a06844d44b17882610447d447a79f1a107c83847738da61c4c3d343a987221dca0d6c1ad162e0ea494f4bb386ba0a245d953798bb6077a64fc1ef0415145619281f10415)) (q (ReplayFast.packedGroup 6 0x149428c110c5217442998351067e148412884c69823483c6c3800906a20d1c13f8dab04ca19e46ba85330a4211646cb844f1821483e0049285000a17441e6853306a205d419f852102ee483c6e2804d280e11649fb806f0e7619ac8a793ff1bb9501e90784131b95483e942927b241d50162098e78a8070134939914ea803104c775461d800a17441a88175067e05dc314864d0c3a09440e681b70051483e0049285000a17441e6853306a205d419f852102ee116490793ff8c52193412881b700520734978520f805a0f340ba817727fa06dc0148043241e0134037873d0e76444c335914f1dd6388422792e924223c6a907d3fd02ee05d41e681b70052010c2fb8e791c1a113c039873d22264ba49078e80a7fb00b49fe8e791c924d4601a910b26a14ff6016804d00de1cf439d913d0cd6453c73280351dd54a1616b80091baa368c7428ee3009a00b4227841300de1cf439d91130cd60f6c2c987fb03d24a146fd53fb9b8a3a3473e87d51bd54fe613f93eaa7ef00b40198dcaa43b17e490e53f5974a29340d08aeca24b449432553f38bd2467a9bcc031005a370a9b9c04326f14dae33587fb1bf54bf6027917f246d4b4e2f98664a437226c0d088b8a3bb073430d4ddf840a186a16bc2d71ba7107c2088d969b7b1cf4035485f9e364a2476f48278cd6200a402c44124350b5e004882705ae00146ef8dd30d0647746de8dc30b8a01cc189880d0c1a177c2f1880510bd377e30381731bbe3d4e21481ac9bbf14cc2908f5308b200142ec92811bbd4a1612d93ea9bbf14cc290845900120b5c30386831bbe3b7c217844f19b5377e00488271ea61a0c0bb8175036e0f3401485330a4211640028ddf1dd648ec2f0860d0b823bbc94280f313854a162ec81d1039a19342d885a90d5a142427e83f49ea700244138f53104e01cc39e911324ea394a8f6c08d0019377e91d9289252e177c2f188051e9536f68ee83cd02ea05dc0db85d90052372c01580431b7a01cc39e83132226203424f9289252e377c6ee85e30bce18a46f18dc50d1e46428eecdcf0bca013c6e580332347477494b5159809e4daa3eac07908e21f52413cd9705ae367c6ba80090d06209a89dc5fb2509209e2e192752226202430485df0bc617946d98d9b100b136489046bd89b244ea16bc2d71b2e0024002923b0c22452c3408eeb1dee18a4039873b22d2209c4028edb0bfa4484942866509863bcc37485e30d7a4f82402c5e5246e201440d8ef31dde130c9694f53830a4dca42fcde31cd6479c97e804d00923d2c74a86451c0d0b5e00482d70009206e02783e885af170c0ba81711036183c2ca8809101a444c89e831300e635d46be8037006a0f748f58d83093636bc02182d70241206e2ef85e10bc6206c39e880910be01cc30886291b661a048d18db69037179c2f2817502ee444c89e841510361844406831300e635d46cd8d871afa00d40dc8d8300860f34014485f80e636aa40dc5e30bc2177c2e18681103636ac6d992851b6d206e019921307b60f74220849b10363d1c7a992851ead206e2eb91ed25023d2a349c62923210b9e78691ed1e1100260028dc705ce3ab40048d8d005a1084039873d0626444c4068693079a3a8475285e522b11a4e75085c323d61a4c8ac93e11d7239c42ef85e11d7a175c34781b910363ad2004c2e71d5a00242088ea080130b9c756885f00563aa46e38d8d001249a403753e78b863a829f1d1130056126c1ee8ea0a7c3178c30753cd83aa0942934c73d222649d4750400982ea05cc027804d00963a947388e2f09b605541848ea11d7a113c00450cf82ea05dc2db90ce90bf00141a88175067e05dc42f8029036e169c2da825124d1217e6e385330a42217a9a3c44f127d49f60d0848c85cf371c29981750a4205dc173927d0052217e7508459089e03cc42f527d867e0d440db82510b6a00142e89269a2ce193291cc17502ee48e2312c6250e51498e1a8834702ee05cc2f985f904fe03a2903c4a316c10b9e1738ea91d42371c6c68417089e481c708881925d1481e20b802b0086393440c935085cf3a846e38351068e0b9c2f985f90bee3ad4738827f1d4a363402d817702e610049a393e685cf3a8401580051b8e0d4419f82e7008636341288e4d0ea23ad4209918126a23a943e891d30e8a38bc3bec04b00dd1d861fc842323023a923a8c5d10a66148431484c788b21932173cea1005600142e88dc702e23844173862924fe0fe42118ea522ce3634022804f089e193403781d5039a1cf45a58a45222604241ec42e79c223a8401580050ba2371c75a80451b1a104c8c08ea50846187c17382051ce1114e631870918c90b9e02691d321be451c71784c31d7a03dc92a82f70ec204ca0e3c175068e0d340b9815502b60c32003c4c705cd001600380051d41024e3be806a800b001c6e38eb127c2171c2299207047e39340218e111b1a00ac00283f9083210040e38eac800b0f6c3e587d10ea21d1403680050125481e290853308be001c6e38eb108a649a20e3d1391d49001e0e380071b4d33ee0b981ac800f071c19f835104ae4f847738dd9005649f47308043000e3c8420c8cfb21ba481c79950dda7d609ec86e8e88a40f19dc2f092b299f7071c19f835104ae4f84773802b1bb249f47308043000e3c8420c8dff26ce1cf48899274800f) (ReplayFast.packedGroup 6 0x18a426385d1001211b46bc8351067e165c978820904a2192a2cbc6290be617446c68669220608b402e8d7f00c2366c02f8d871b261fcc3c587a305da0d341a3830b02e205cc12d80d70522264c0cf89a6893b131c004846d1af2017c6c3805d1afe35d46c6800f068e0d343268237093a360c1048d9306160bb42cb8d871b1a0d441a38dab04fe09945fb464d801211b46bc805f1b0e363402385991b56165e263817f07f2165a2ccc26524de453a2cbc4c7001211b46bc805d1afe017c6c380611b3635d46c685330a421fdc9848db31b5617d43148d9708b2113c50580d70cd1131e004846d1af201846cd805f1b0e17c46ba8d8d1b461a0c20292b31b2d129e0cf899e88db00242368d9b00ca35fc6c680671b0e098c1a380c306a209f4253449d845a1272236c00908da018c6bf80c302e603bc23581911359129e061817301d606444d2446d88da361a24ec2372746360a236c0091b1a17c46ba8079008e11ac9654465932a27e2228c4a112c50bae20284111db50ba69b6877e85af22ac0cf8906853f220c453819f12010a560d0890e82c714cc29485210a5e373c11b92b6825f37ec1318e84820f18a490f409587f63b8a046c351068e4fe203ec46b04c6237a03dc351067e1d44128820525e1002604a93f7011a002416b807b00fa0014083847304b2113c6e7812f02c5096676d804f08d211ac7758df30c5217cc334827b27be39e20b1c1631b9d041e04a807b020e373c2038009011a110400282d700fa17448cf85e925023772083c095011a110400482d700f601f4002844f1db6101c083800905ae01ec03e808d089e096419f835104a206dc002800905ae01ec03e85d102ea05dc50a894f01de00a493191dc84b3110400285d1001219e49408eea812b02346ba844f1b2d0236002800905ae01ec03e85330a4202346ba84591b2e08c404a423b840a0312118c5d1250102566cd83fb006e05dc0b98dab0cf211a42f487d5012a35e43f087df01d2444c40b825b04b20f6a0eac32b041505fe2e8915e811b01ec0468133880e104c76d408d80f602340998dce82c711a46ee4133809e00249fb8dcb00de1cf439f91130f720f6c04a85931bba467c097c46b27e236ea046c00905ae01ec03e80050a660d4419f8521005a02340df911104a2116476d810780ea041a046c00905ae01ec03e80050a660d4419f85290a4214bc0468251256e4604097408d811a00b4004800505ae01ec03e85330a4211640b1817f040a39f4026806f0e7a1cec3a7866b08a2453c099417f82ee05d40db8171167a2d5c52288bf084e00a402181d51c322d2c084850916c1058e02785330a421164046802d00120b5c03d807d000a01bc8c0873d0e9e11440b18133840a06dc0ba8177026601d40e6893f0051058e299852108b2001400482d700f601f42e889bf01de498c30d41338a660d4429483470a4214bc0bb817304fe2e2a083d1811dd5025633c846909110236039873b0cd61cf40048237045a00b400282d700f601f404a810723020234097c7511cc902368c083c7222608b4016853302e214a4290852f08b201d477583db0b2616642e5919f1e8e11ac9b98e031c424fb474682050119041e8898237045a14cc0b885211cae116476d8075078a0f6c78285990b96453c7848e7d26e6081470c808d948a0234083409580120b5c03d807d0a661484027804d1cfa395c10284590f3901f6299817502e214840bb8dd51b463bf40168407078e013c03e8095046e39740db845908523b8c54d8923124a023401480431c3648cc083d1130e56041c1ec40959baa368c77e807d009e101c016853302ea05c42908177012a39740db845908523b8c54d8baf124a00a402181d51c36313c084806d0f920f6204ac07d009e101c016817702e64604037817d1e4a1cf42c9874f08a237ec9f680e904f63a1203ec44f1dc501ee00482d702c6193479286791b4635c46ea817702ea0f3426381b9005200ac30281691dc6104c22791111cba010c70d807b047608c404a8e3b009601f403682e50e7a1cfc26091130f72080c1ec84891d9a129c24e846d08ca0bac174929c812b05dc0ba83cd037200a40158dd5222239740218e1b089e104c30280730e7a444c97493211e2901f602580f700da1cec3af91f080f7002416b84c702c637546d1864d1e4a19e47718413089e05dc0ba83cd037200a401591111cba01f40218e1b0a66148422c8d7102d22ebc21787fd1722074499d84c1223a096c17284db00f638ea03ec17702ea0f340dc8029045a073499d825b23e61e94149407b809603dc036873d0e761cfc889874f0ebe1e8c1ed83d9012a0264099812f052a165c2cc84a7093a042403e807b02fe15941c1829f2539193600482d702c6368c6ea817702ea0f3426381b9005200ac002853302e2148422c8ee3089e444472e80431c36193406280ef02f6265a326c6290bb20734326511188264d42608c20725e1058e00285d1098e14a42978163040e444499f922509ca4a7c86f461d883a104c76f4163a272108c299852108b205dc0ba83cd098e06e401480050c3a081402184c102c6447230ec351067e09443274163828e058a263d20f1aea4a142fb80050ba20f3429981750a4214bc0bb8c110c52131c0db802908b2365c021861d0c9a113c6be8423039a367c25c9206898f)))) (q (q (q (ReplayFast.packedGroup 6 0xf1c3a9873d035e07cc6f68dc71c5e01e43958127019107ce341915882c73bf475281630fc6395a01ac00910e608340f9804726f2014c413806f0e7645a401a887f0f3a45642cd91e70cee377243fd221000900d6004804726f2014c413806f0e7a44f47568e5d1baa00d47714827904e10342454827883e3bf23cecde924ae39922cdc79d1d4a37b47568eb50bc211c6238919e80a70024033806100a60834439423b8bd6453c0f4826d1bd904be7428e8d251239e2029c00900ce0d1c030835104fa019402380ef10fe014c097841f1bf504be20f8dd51c763a14097802d00f2166c39d925480a701840328067008e014c6ea8e3b1bf63a14097823a80a7019c030805327de276c4138deb1c0236ec0169402904f01cc237873b104e3a32029c01d000a18a42ec801f0bfa16ec030806500ce011c34180531bd6379c6dd85e7005a01bc39d83130cd620348f1860d1c0e221e2e0868f1c09014e03380730e7a1cec889866b00a6371493a8e7890ff00240308ded1d5a371c20f926926cd21ce07789c490834fec73841db8082076a3e4c351068e4a549b192248eaf17e491447558a0644822cbd12d1b0d122e2008ee283b7176412781da852b0a540cf81a3111d0a5614a887e88db229443981a5116111969628af8812b025477e445d82ea05dc2d985b500510b5e2fd866884d71f24947423b805a4d9c03c859b0e7507962f7884082f7098c176826b231a0792047c351067e05c40bb80bb017a0104129407788020f9a028c17502ee06e40338028800b01440788ee700a237fc03b8e61000a3764047822d1b4e104c02480cb8b9e00f403ed18922c901467588077000a37642998351067e05c4290817704a6032c028806100ee39840028dd91b4e00c40b9803f1dce387420985cf035a01cc39e8313222620349a18f1908463c8486e92891e65014603b8e61000a37641a8833f04a6369c018807d02ea05dc0b98f01080e06b40bd804f00de3a2439d81b900be45a4014803f1dce10a470e85cf045e3b448a682071c7e031491287f500a105ee0028dd906a201dc19f82531b4e101c73080310a6605c4290817700b617c49f6800f0197115c05f408f8a6605c42908457017901f60b8852102ee005c1ce80be80ef00146ec817502ee06dc02080771d12119404780291dce0f34780805b0be201f46d3803327d901f60028dd902ee01040ba808f1d6206dc01483cd1e0201dc7448351068e37fc13e807c811f023c023846500ee05cc758817b1c7e032c6d3846d035a0824214417b811e3c0423280771d1201748c28dfe819700146ec80411dce023c023846500ee05cc0918da708da06b421485d504760772047c04708ca01dc744806100ca369c6ff8e3f1dce00cc758826308c201bc790873b0baa17dc33581e505da3b44104861a80ef369c0658077008e017c03380631bfe369c7808e3f08d6023c0bd423b806609e41688e1d1f8e3ce20bdcf0108d605cc0c88ae0811f081479085e5234101de0028dd9008206dc0ba817700520f3478080771bfe11ac493808f040a10a2047c17702ea06dc0028dd9008200a41e681731e0237fc23588ab02e2221c2d2923903ba07fc0cf9151120d01de0028dd902ee01040b88175036e00a41e68f010b4a48e40b981ad085208ec41582051e6607fc234888722a20b5a002c08b00ee37fc232848b02f6369c03b8dff0116165c7908005005a0134037873b22d219ac39e81e1036214cc290808b08ba05c40b9806100ba3c0471f846d078e17c490683e9041204b40948adf1462023c39545979b4e00b4026806f0e7a444c93a8ee689173a2402f800882f739840bd8ee688cb032c6d3417b9b4e00b48888eb080ef369c06185330a42022c22e8351067e05c403b800904ae03bc03385971e0101de03b80cb88263b9a03bc07900923a2403b8e3f005a4d9c39d859b04c63ac203bce89005a012406593670e7a1cec889817b0cd607ac172807682f7164c95a8ee68197101c20f841d1e023c848e98f1880ef1cfc3dc873b22d201dc02480c3011605d40b885290a4205cc9568f0100ca055426d84df1e32002c8ce8ed102ae03b42c48e1d08ca122c0bd832d148d01de03b80790092252c79980c3011614a4290817308d6031c78080650bfa448426d8f1901da16242bf89b080ef01e4024894b1e661d54065846b1e0201941fb85fd226e01dc1fc85ef268a4d9a3aac0490eae1d543c6873f03d24d9c2f885ef07f23c0493b8f3e929709b42f5846f231d166e0d887530cd607a40f280c90b36049400649258a1614041f74923883e179c9b4490f84c627622cbc46b0b2d240e03093ea9203101c5da48bf801e03a2454d3dd047e3932309c61307b5229e0d08b0e910716fc306481780be03a23fecb531492067c57147f3944628b438789fa8fc315241b686e48fbf11a475247d582e61e9607980e48f3b3ab42068ea48ebf131c237846b1e091d4645489030346252a326c46f1bb9165e4cc89cb0122281a263c5330a5214842978e0308d237d2232c17302e21194263898f0346266a263c1a5033e26c2232c17302e2119224ec173134614cc1a88529068e14842978283138226ec0638ded1c064fbc23480671be911b67448e3f1e023b442f88407240908f66c6833f06a211b412b8d75047a369a236cd8d093a11b433c8daa88db) (ReplayFast.packedGroup 6 0x1cec889866b229e08049a183db1cb63c6c22080cb045a01d2100c041000a173c732812f8ba202d63148649016a192a07bc61d009a001470a8e53251e500c7a1873b1dd63bbc33586290b761a3c77985ef0ff64fb46f94053801a003c004804100a603dc097802b0b361af43c380730e7a444c89e87c91d86080472847c9801e002401f8041067e0d3416c852f0a4212e401580050f92394c24f92e91cd2110434847c9800a1d340e29353045a47bc77747879dbe396c76587558b9e08ba3a6c5cf26611af6297800f000a14a435e459b801a003c004805301ee001401f812f0a5214bc2cd8e130d7b081c8a68c110f92139488e459b801e0024020803f1c1638542e7802b001a0014039873d0e7e444c89e87a326aa4594220822d00ea003c004803f1c4219e41a883470b360a0c6f2826708de30722cdc17702e603a412d9266825f003c90840f780a600340078009008200fc01581731cf2383472485cf00e61cf488993111d02108c0d64053801e49ec006c00d1ba600342098ee2801b04bc7568ee30066014c74286bd1dfa00342f8804d00de03dc9b5873a801b04bc0298e85009a00347718033000a166c0378e5d0e7a17640ed824f03be444c10882cf05a2386c24f8f288d7b04bc0298e85009a00347568ee3006600140b881770d7a003c030859b1bf601bc72e873d0e76093c889866b017e482c22092c08d7b0f34097800d02ea05dc35e8e5d036e010401446bd801a014c0978e851d5a0134771803300de1cec335914f1e4a17f439e913d222605c40df85cf0b3608341ee81c9007e386c98881091e2a1d545214053825e00347718053079a014401f80411c3639742e7822f0d7a3b340258e3b02b601cc78a873d22264d0a35ec12f001a3b8c02983cd00a2010472e85cf007e386c019806f0e7a444c89e83dd093e072424d82691e5119de32280f08b373b8c20ac5cf006605c40bb818580de032c39e822d22264d2c05f412f80a6003433b8185001e00fc020812f0b361a0c3a686450f0e170c91d9289252e399471085e3045e3d2c76988192512127c20a8f470d7a217a3c3ce530b8a3bac2f093388e9b1a0c020803f079a00143c38e531c2a37cc2e2804900de1cf4189913d101a072430682c10bc617847778ef30e9a3baa3c3c683008200fc1e6800502e220648ae844101e202f411680730e7a0c4c89e880d0fc64a2494b8e0b0bc6127c7328e6b1cd21d36314868f0bae46422cdc18527ce00340208e4d1d4219dc01f8e1100e61cf4889913d27c6127c0e48eb904d30abc329412f80e600340c28041007e005433b805301160c4c406859b025e0134134412f8626203439e9113079a00147388e79025e383434186290bfa127c94b8e910bc6175c74a868f0b7509a62e2873d227a07243f183630626203439d866b02d2476449192a11ade19d410b82690e99166e7298e4d1c92170c34185e70c19061633b8053079a05d40bb8051030a11043c387d500de1cf439d91130cd6166c8ae8e531cf206dc401802900c237ca3eac17502ee011c0268029036e39223c3c677030a110402983cd00a206fc10687d50f0e01ba3eac4410e7a0c4c889880d0b3645748ec8e788f0f05d40b8817702e6011c02680291ce239e443a88a10d0645743e587b924f906160298677001a05c40bb80bf045a1e1c0c287e28f0f00140bb8171017e093c1e680511c9a3924341804d0bce01bc39d83130cd6203440192a1252e1e1a33bc053079a0034002802b006600c401780510ced1e1e6f9825b120519de7298e150bb2076c12781df059e08422cdc44122ba3a82263c00f2209122e11680be846f3a943ef919f03e700cc75040f7809a003c01593ec80a705cc7a9400d801a014c03440c98fbe467a034c00906a20d1c02f827f0fa9014e00286290012003402e805f00a6240407b80691dfa3a1471d87f705ae3cb2034c00d12021e1c029800d120203dc00286290012017402f82d700d239f471c91e31e1901a6004800d00ba017c0238069019200b4037873b22d21a0c0b1ce2f0fea3af207bc00900ba017c023825b01ae03dc77e8e7d0f0e4a8207bc009008e0f1c07b8dd51d0a00b42f891d081ef002402381710f0e4a847388dc51c561a0c01689c310ce2674501806f042210b439d873f02ba1e8c706829301ee47b2064c069005a03242458e851c761fdc79640c9881a4dba034cdd51b8237146f1840d0fed0036029800d1dfa37d46e7841f26ce0c4c40693751d49003600680530012011c064840d0bca01a40b1802d00de467c39d831322d2203423584c7008e018c6f387f51c0e37b42f280050bb2007c3149191110e4cd20b1c5e5081a36ec955807280d31034034802d1b8e36ec8c28dc480d30d1c1a8827d001201a42068047000a14cc29485210a5e01bc39d866b02c637b46f5914f1c0618a40f982d71c0d07ce037873b0cd64bf48ce8df902b637c20b1c40d0bca11ac8cf41278b860f6a064cdfb01de4aea01ac6290de6199a006c0530012011c1a8834702e6464c9bc882700de1cf439d913d22d2058c1e3803504b609f40fa806303de00347568e5d1baa37ec71d81af02fa08dc03c872b0b262b6409383e8801b0f1c004804726f201bc39d875322d217941f481f31bd2370c71380790192049c09688bb001907ce004804700de1cec8b485e507d2)) (q (ReplayFast.packedGroup 6 0x11c032806104fa04a49f7807903b6093c10480bf0882058c019806f0e7a1cec889866b07b204bc24d91ee82c738d473c8eeb1d8617ac902412f80660f6c2c985cb03d23a42094c5f7244101e603c80ef82e205dc7328eeb0062032c037822d0e7a02fc889935680f305c40bb867900f208b405f844100f6453c3c5878d0f720c4c244806f08de00cc6f9407b9c9239e4018922d26a901e62cc8e49019639e203ac01d00a600140068351068e002400f916700f60144030807904fa03bc8c9807527de4ff44ed864d1b7501ee00e80690012459c0238005001a17446e7802d00de1cec335807b00be39f48a792811e0901ee1a883471bea03bc03d8f050ebe0a0c97d407980a600740049167008e007c0068351068e0144032806104fa03bc9fb806f0e7a05f403c8dc51b8236ec0bd8dc880f30d341a3830b02e604a473c8e2b1bd60f14227807910b626ac9bb89ea8253058c0948e35025e379a0bec009000a0824978849c82c73b0c6f8812f889e243a094c347069a0c5c176817b061637cc22789ea80d301a49fb8069006200cc7298005001a01a40178033009e0f840b981db02d2082470a8e791d8617c49028e35035a0564213406982fa01a402783e1003a014c0068005025205a4097806f0e7645a43ce875f009e01bc39e911302e205dc8cf87c90bd208b405f844126aa3baa097c1b9009e05d40bb817300be433c01480e900de1cec8b48163233e0f942f484c3025d05a610281da82c7013c037873b22d205dc0ba81b90052433c1f0817308d206b42138503025f00140ba833f02e604bc7a587f51c8245340aa8ed3233607b41d688bc825f17e42e886cd03da186a094c08b009e0f1c0b4812f02c6030c046805d00de467c39e873b0e7e19ac8b4877907d211a42338d731d1a39040d8807f241a1334130825d05e604a409681ab0e55058e097816282fb01a4002800d0ba218a42f986490c961104116824f015e061400285f30c52013c334825b038e09ec0be80cb03de37cc23589c0838f013c03780cb0e7639e4335807e830b013c729806f0e7a1cec889866b07b6164c8cf846b0cd237a412d827b00fe39220bec04f00de1cf489e83e1000a4594065859304b2467a064c01f232d01a60048005001a01a403d805d00be17442f98629009e01bc39f87a30e7645a4335801d06a20cfc325822d04a219a4332825b052201fc71587f51d2a1bcc9788e9904120ebc73a407b8be618a41a8834700f6458a034c04f00de1cec8b4866b003a001400685d100d203242fc81630b2617a46ee817d1bbe1e720b1c5330a521484297919f08d211ac701412f8bd217c474640c987c221049f7807e803b0614029812f1d4a101c0068ea1006600742fa81632471007611d800d1d4200cc0978ea5080e071c0f982371bda017c73885f10192007400f80050ba218a42dd868f0c92192c75c8441045a093c2e58e4d07b6442c8b24237806600140978ea5080e013c00685d108d601bc8cf873d0b2617a488983db1d6a110494041f3838e3a840198053025e3a94203804f06a205d41a38177219e1174037873b0cd645a46b28e71037200a40f98ded24ae11ac75a88c107ca19a426185170d9907ce0978ea5080e191475a85e9046d071e7508033025e3a942038ebd0bda071c064c0c91d69071e0978ea5000a101c0f98ea10066058c0e38ebd0bda18a48cf846b0cd209ec6f641c79d7a39c43fb8e2f0a06071a0b1cebd0bda013c037919f0e7611ac8b48ded00ba058a11dc00d03e63a840198005025e3a94203804f0ba214cc1a8833f0a4200246e38459003e00740378761089e1cf439d8eb5222619ac31485f300ea0f6c2dd92e704a2172c10482051d723a74738868f233a3af20f9c12f084d06160978ea5080e33ea097c12f08263a82097c12f068e0f34029805106a2018413e8e71009a00342fb800503e601c439d866b0476488475a412f879a014c0288e71009a05d40b88177001200a40f981b71d4239342e78413030902d6220848a80a7014c7508413001e002401f80531c2201047268ea10056003400280b51d4a04bc3ab8e9d26361f54754804b23a638ba097c053016a3a9400780091d42010472685cf007e3844015800d02e639c4026806f0e7a06b4889842326863aa207bc00f025e002205ac00f001200fc0298e1100823934750802b000a00342e8804f0faa3a743ab80b51ce23ad404688291bd9014e0078009008200fc015800d06a20d1c02980f70bf211c4099859b050607f41038755009e1f7c3f187fb00e21f5439d91690f391fee77593371be51f8e0078009007e00ac71093371bc91f7e76993371be11f568c4874c8eab3b6c70c8e570eaa3b1a3e4c73d0e7644f48b483e70b2617a48b28e648f0f05cc21381ac8b37003c0049105014e02a42cd461d88d24fca2cdc64f000911c6006800f001204bc00240f781ee014c0078009000a00342e880b5001e39e473e840100563a3404685e908e237aa07bc053001e0024002800d0ba204cc05a80f6840317c48a440f783c200ac007808d01ee37d49848e0081ef0134037873b0cd645a48a792ad1e09014e0078009001a014c908804d0bee010401f802b002a003c00b80050ba2187407b82011c1601bc065873d0e7608b4889866b26aa453c22080751c41080630e804d008200ac002928f0e7a) (ReplayFast.packedGroup 6 0x15640bf42eb8b824f8202bc5cd00ad0256175809480ef013c03b43d9873e4ee2179c3772659071601c81c482df05bc3a342018ad608020e3c38b038d0b9e01e935480ff016c03f42938a864e62148c4172425099e01d849e84c70de43d842618baa20aa02cc0590fe909761cb91e084b3439c8b0423d86e6062a097c5d9025d08ee03390e0846f0e5c198422f8ae2141c2c5420187221bb20f9c1ed235d071e2b19084835f0de493841ab815a493a0cec7250181061619c825283070ddc0c5417f89de135a0bec39b0a2d05ee2bb83a50df905a60cd81ac82c715540c64133874a0672097c041049e077a094c03327d103de01885c5106903be01f818324564852046c04d254101e626c86ca80eb175c8c340578582072202ad29903d1014602e8154806b0174074401d833e329a006c00506a20d1c006801d1b1a367c01a8d7900aa015c6cd85f71b2e103c0288d8704fa098c03c8075180d01e623792211b5501d60068d8d006a35e40288d8704c60d1c1a8827d00ae366c1e68055047a00740028175069a05dc0b9807500f206dc0ed8209005201941f68d7f0616119203cc00d003a015c6cd8347006a0d44028827d1b1a35e46c3826300ea0f340b9807900ca0fb46bf8b4515f214549624079868e0d4413e817502ee00a4078885680eb36346bc8d8704c60d1c1a8827d047a365c6cf85210a5e00fc6be84b90946305a028c01d001a367c02a823d000a015c6cd8d97081e0f340288169007e360c6be931b0d7a364a02bc00d003a367c20183e10f0d015600680351af200746cf8d8d1b461a0c20d80571b3611ac02a85e507ce4b6c6cb4057803a00346cf8da30836363401a8d79079a015c0288d8708c2365a02bcd9f1b46106c6c6800f1b2e10bc2308596806b003402b80611b3600746cf805d1afe132402f8d870be214a429784e3008e3634002852108064c2498687f71b561f646d9878f0bf601fc12d80350b0e36dc2be8d4a80af00740068d9f047a0014294852102e616246cb840f035a109c21783cd0bee01d402b8051040a081c01f8d831b264c6c6be4075a5ce001202bc3cd02e6367c2bf817502e205dc03a8029111a22bc0cf805680eb365c6cf8d8d047a1484297803f01ee35f425c8dab094619e469c4057836e2434029c32d0415007600e83cd001a00140b8823d1b1a014c1fc84231b46365c34185c300ae0144015803f008235f46c180791b5e175c03a808d10124a243068dab0bc618a48c8868f1b650236889913d22ba01a4220822d017901d6006805307f200746cb84231b46170c1e6805700a200ac11e803f1afa01046c180791b5e363434180751b56178494492b11012126c89e8269039101d6006801d00a6015c033867680af365c2118da31b1a1a0c1fc8d870bce118494b8d79100e018433580750bfa240c890825b09b607a402b8d7e80eb01840464053803a00340298da3269a0034002801d00a6368c8e98d7f1b1a0f341a88347069a35e40bf8dab050611bc13391392386019c6d9831500ea361a029cdd319f5007600e805302e60bac0d6401d803a014c0b98095035901ee02d820080f3127c160931880a710a400ec00d00a6365c6cd8d8d07f200142e880791b0e007431485f300f6186c1048d83007a02d43bd87c700d220149aa40b58be2016c335919903d101ee2f980050c52003411e85d10c36082c127864a80f300340298d971b3608f41fc80050ba205a490e807900f61a3c28486a680f7364c6c1803d0b9e0d542998175067e14a41a6852f05b636bc9a987830f9e0f7424f849b01f235f203cc0050ba248741e3800d1b6617b40068d97000a08f40b48d83007a173c2fc81b907f217446c9807900f61f4439880690e9a08b46be84b523dd01ee01e85cf26aa0f74220849b230d01e66c98db31b0606bc19f834d0a5e0b6c6d7869b0d160af49a988f10ef618942dd4053800a17449c680050ba2457c0294069807a173c8b24053801a363400ecd9b1b56365c6c383fb26110036034813300d20fe4006801d008e44e200ec06907f20f340298051003a0d440ba834702ee01e4030821d280a5004014827f04ca238a03cc005079a014c028800d06a20d1c13e8129079a014c0288079000600cc73c8df312963baa03cc3cd00a6014400e8069280a500ca00407585ee2fc2034c07900d20014006807500f605a472b80531db605cc2e78415009638e48a68ec7035a08bc21381591c3101ee034807900ea014c002800d02e205dc73e804d00f6076c1278edb041202fc0198ec7088201bc39e873b222619ac1ec83db233a126c2e582e680f701e40348e7d009a01d40298e57082a3b6a03cc075003a014c006817502e214a4290817702e60f34028812f005206dc03c816300f606b421180b51dbd01ee1e6805102ee05d401481b700f605c4294852102e600cc037873d0e761cfc889866b0f46453c077821d27da240c211859304b616241ed8441017e08b41488293074e11dc3a8407b80f639e20b1c1b702e214a42908173009a012c71591d31d0202d62c4857f11862234457820b033e0cb44864079879a014c0288079009a01246f54079868e0f34029805106a209f400e817702ea04bc01481b708ba01d400685f70cd201e203dc17102ee392403d80b5019504be03a800d000a0f340298051003a0d440b8834702ee))) (q (q (ReplayFast.packedGroup 6 0x99470c4497892e419c200907c9c4306ec1294e1d87fe3e3a24bc40d08324162151c4970545386e2e985d505b538662f592469c2b1aec6624e138a7e14ec29c8a9e9c23355c2778d469c1b0bbc5a74e0b8aaa115a703c32b023e36ba51ac1b714693816054802885470a8c9934add8342068c54a49bd962a069451d4991937a06944c84a318a2a0e9493b81988d831b040d181a51461290629e853f0a722afa360c6c115b91a6e01f869a946b06e4105494b817e03ca453c94b114e2a2a4a5c1a3034a28d2360c1a114810b364a58adc85530e7c36082a885930b341644e038dae0a849704e0182c20b3c0b249958546043c081498f932a06940d1898e9bff276414489c88c8b0ddc0b890ed0c8a0d5a6c7c5ab0b3e1a9a43ac1b7037a21d26c5c1cb03a9058e056816290eb16e42d3887495b7363c6c587b295b3146c081494b95b60a2456c475792961d5a6fdc5b70b5a1b326fcc55304c537d600d800f024137ce2b2812d032516469d2859107c91a1e34388469be3095c021933c848b18fc04882449bdb0f9487a849c9bd743d43724de9853a341a6f3c5d12205379633186cc9bc7176c3544ddd8aa606326ecc321064e0ab2357c5db0d5d037e183835680a3037c0284dd3816204540c34307860e374a071c01101c50386008800f01c1037e010801b01bd37562b993d09ba703fc34b4dcf8656372e0e8820a8d2f1a5c1564dc986ca15148084a3782d605b451b4dc5891e1d626e0c555022a37026b7c1391add1f0e3e181c69a070d8418c829313f343648b64769842e1da219ac32307810bee09682fa848305ac19a824103011bc61c586f083af3cf49d691bf03ae27e2119c36304660af41588d029b87010c1284dc1816606225f4cbe906322fd26ddc3610dc936ce7b88f7308123dba6aec60122e51d36292874c9a0f085c1b187488dcf0d9c3734bdb8d42415a370d0c70dc20ae63f687490572090a4e1c5130dc919de33b8d0717be18fc6ae4677938618ec33b49c393862f6a6d7c50902cd36ae12886291b4f17643244da38aa212fa6cfc387209d35d66658d75191d0aa6154830c85870a741614d9b83da0e6c87f4d9786621b2a155c6d905560d5a6c9c5af0b6a19926c6c021002602ea6c3c71b2629360e1c993968de3158c378484186ce1272159c841056630e2420c8411866306e32b8c1a908319644204d7f872e43ba6bec2a7061d35e61cb8371077d35d618c8c5a99270dfc1c28c929ae71a3c3644805873e20126afc5f70b750ace41a8d5e84830aec159930104810cd61b183349ae30c646494d6f854e07ca6b2c357010b09d40424d3986420f023b4c3870cb2158c8be43358ec61da43d98795066a0ac41204d25818205ec85a82d685f70e2c35d82fb038d340e3dd883d0dc133ee2eb9124989f087c8758253008230762ea81dc9823174c30d85ab0d512ed62ea8254858b042416245878bf2161a5d9c549021244025d7c59f0d512e2e09b82ac96970e2c9ae4b458ba61aa2587c39507752be612b825300824caa54dcc8f1ac61aec6a54a49870a4d72288c6610a21291e2e281c8848f0d741234a43850609fc02f91a48173009400b80b893f3154422f852b097d276e1b7919a9387190468149c1844a028c95c49bb8b6216a436649b18bae192a39ad3d10df615cc30186cc8d0f1cd434349a7a37a1b824d1c5730e01266e8de8248932f176432546f18d761bc227dc49109f6264e2a884b68c5f174430d814d8b52192a0a4c14d029200a22bec6d90af9145e28b8cca81c7003c0714085810a18ba311c68f0c461a9a4a5c2d90bb60b72493c36b048e46f437349238bb2440a401c11b1005243e10b824084e30e3c32c8270920f1b3428a4903872e066a480c6010d91230e30186c891830e5c86048bd8a5a147c25c48678be6219a45dc143273522c62d685b30cc922be2ff8666915717d492d86c8914b1494050808891431c6c1e0488f87164e82446c65d215d221e0cc805d0335220e418887f907e071a43ac6a705b521ce8b8861b10cf17d4380485f8bea1b2242dc4990a69215e2fa925c9083197469248358cb634a2165c2cb06ad20ae1fc860e9053158c1f245178a2e35823a3c577074a1d1a413c3610dc5201636287008c130fe4304480383a20b7a3fdc56724891fd602e81608fc7056c0cc44e7828a0fb427342f386860bca3efc51927091ebe09e87ae8fb318f410b82428fab04dc24947c989fa12448e247b182ea0a8c86d479d8a06059235ec4ed02c9037606e86bc8f1f06fc16c478b83360204297478780c607f23b0c5770ffd1d7e042852e8eaf1a9c16e47558aa2115a3a8c38107062bea3a6c43b0a5d1d1e411805f25ad1bb62cf924a844f0d2c19e8351044d1af606d80288d37043c01442a5854a1a6a33bc63d177119362a385491545191615180288c4b154424f84b68b3709fc2c38282844f43b411383568b2f0104992458780be07fa2bec2a506ad14ce2d1859f0d9914a61ba85288a5f06640cd805d01c508ae042822a8a53094c164c2c906ad145e3898d5a8a2b15dc1d287008a23198c2dd44d784464d3a266c7951765127e2958456893b18ec9d9448b844a05f2244c21f04a511c62f3888288871444221446588164f9213bc40504ed1186202928288bb179499a441588224aca1f4c04d24090f961c7938a82ff) (ReplayFast.packedGroup 6 0x24023fbc6d700b610249008825247a36d203cc1eb011a0ebc6c8860b100e19ac03c8db523c6056c6c047939b220d4c1a486d704fe36b41328c410d7630b20f3c1e7241a096c1328d9d0fae36b203cc07905ca0c148e68d8080f31b6436b8079103e36749898dac8c1702341d78d9103d6179c341860b0b821a146d847578c0213643634613849e265a139c5c30832488a046c3af0d0a023433588070f1a0c4c0f58613083e179c30682730d063a8a307c4410bb216661278650811b07ac20f83af0db216640f58757101a0c4c139804d075e07ac307880d0626453c046825b0f26478c71b815700de00bc70b47d78db61b5c75847939dda1b6c36b8ea51de91d5e30992408c1f179c0268ea30b86183c40683131c591a1636c85988c2b18343c98e688b330b446f14273806639a20f5c599075e08246d28e87009a3abc0f58f27229e1e34189806f00663b920f5c3af041236942cc8e870c2a07ac03085fd043a448421784d91dca136c797803303ca38f20f5c2091dfe1a1413981ea8d0b08242fd81eb9e5e3bfc2f88da5009a1b5c7728429006639a439d8cf10cd645a40f586bb104918567438eaf0db60d4c1a486d704fa37f433791850bfa3bfa2ccc3af041236942098ee4877719cc2cc43af842230341d783410a4e0d241a7852d036e17546af87d70bea1854186868511e6138449483bb0fee1b641a0834f09fa05643ab48f392521b5c63b8cef19e233ac67387050d763d6a3fbd0cd19411a160db85d51abe0d3c1a4830d06821a14479892907761fdc473c8f71e251f5e0db85d51abe38cc60683af0db61b641a4834f0b761f5c76e8e7f0066239c7658d95061a23e47874d958db21b5c73b48e78db21b5c6ca88e6875315ac1d448e79cfe013478791cf244d1f5e3eb84011c8a239c1a78349061a23e436b898b130a25dc38289291d35239e1a983490dae3afc74b8eb904fe239c7a64e458db21b5c6cac6c7028e1b223ebc6d90dae39ec2f88d951dea1b1c36484c309ba0b94765920d0fae206a6cacd951cf538ce7198c0d075e06dc6d285d51c8a36246c8835306920d3c2fa85f3061a36d413f8ebd1b5939166af8d9d1b121b6c36c86d70b7639146da82731d9639de26e86c684e717c402d86d90dae1b1c13986c89c8b36246cac349069e1acc177830d11f9357e36d86d9079a357a606cec5042236547228ec9080239dc1a983490dae06dc2ea8e9f1d8e18542f9827f1daa01ee132807b1813303432b8c089d8f3a7c73b86db06a61b641a486d70b763ae413f8ed511cf0994473807a9d731b5c45848e791ce195c4bb4e458db61b640db83cd1c663b3c2ea8d5e9c67181c1084e2d88324792498c4191db90ebe1a7834906160d4c293852d0422217c1d785f30bee09fc27589311dae3a5c75f8e451e9a0bb475c493186920d3c18589311c5a0d4c1a4827f1d4e39fc75e8f069c5b0d4c1a4827f0dae38cc7168e8f05e213445fc8c8d0cb2321a719c2ef1c66390c5fc82651c6138ce17784d1191124c61a9834904fe0d3c1858e9f1cee38cc7648ed505ee134476347f785de1fda47bcef9080236e23fbc6d718e232643848c9a875f06dc1a78349061608442ea885f0db61b642dd83cd069e0d2418583af11ee1a143fb88f39b6a3c3c2008ef48fef23f417782f71c651a166c48e7f080239ea1d7c3cd069e0d24185834107f21fdc49483bb0d0a3a6c7398e2d1d2e0ebc17888f28d0b1a1447cc2ef11f91a1675f8e451eb60bb434288f892530d041a486d707721c723fbce771c663b243fb8ed691ef149c29683cd09d60d3c1a4830b0dae23dc49489310d763b5c74b82ed1c893b2e7658da11df610047704ecb9d9636642058edc9d970ff420b8d9c90bf1b6436b885e896b12d43534ec784ca2fca253c4a713f53b0e26d82fe9d7b0bbc75cc26517f13ad62ed86a69d6317f43374ead8cea3ada754c59f0d8d3a962fd866e9d430f3436d86d9036e3a842dd85df0bfa4b548a58eec9d4317642ed8e9d0bce3a2c749867d24a53a7641692911e7501ee132807a9d333bfc77284011b49184e2e185c11de1123622685c70c26123274ac23922c93a467488a270c82282a748c63f0c7a283a1ffc5c307fe46da746c373030d1a9625085cb0d493a261fd844d0b8e0f9c00083da80ab179c02a4e85833206b2740c571072e066273ec0330bca468a73cc6790b3139d673a841d080e420a73acfa308063e6a738c0ad08b539ae018806e9cd3013403748258be220923c0c7810391399680186689bbb0dcc6ee4e618a56147425b4e5d815e09525a1c63f168509661ad828f0c7a096272dd0c107820e6438d4e5786e24c0a729c3a10aee4b640cc813701b9394614783b49c9b0c641da4e498bee0fba713c2930d424e7240ac05f102937ce1c8819288cb00c4232435f86be389a6b7c3891be5200e1928d6e8ff70cac40147d582221f52326c53d0c9908be1c787fa80af152c11740398072015a720c351001a18cc19f82568ee70d843b94e3f871645f25f6c38b17d90aae0ba82aa87eb136c1fa4bfd870a0e041bf8bfc9c773e042088f9c9c730dac3714e2786d2389a71ac019001e02fa151c10f05450fd603283f4985f18142dd4c29985213bc6174631845218c2717c7c10769387624b8f811c3a3e72715c34306720b6a710c1b71c41389e1b68baa9c33)) (q (ReplayFast.packedGroup 6 0xf6a101c5e70d06185202cc3d500020f4c0168f23025215ec75940018406016409480011dba0b3c21483eb1e06076c6e8844f16ad0fae02c8edd059e10a41018129000211345ab42cf87a6016476e8033040604a40db85d507aa3c0c2e3844d07b61f2c40982cf045a0b441f58f0685a319c491f42cf80b23b741ea8f03089a0f4c01981290b8e0f6c3e3866b0baa0f1400086db0db206dc2629325002e16ec2fa85f9059e3c3c73f8f0b244e0b4476443eb8db61b642f9893f0b750f5610183fe87a7080c1e983ff1b510f4e101800109523662167c5df0be617d42fc8f071e1e39fc313868b03621ca202ac04d00a90236255896280e31b6c2f986d70cc9016602c82030db601c46d38ee880e30164094800100e23b9433d8b5b0b3201c62ea805900021b6c36c81b7170219c477685f31d7216ea02cc203000212a403882cf00b2041403888bd07c204a4000808d0c0e10945ac84a309563c72046c059020a01c445e820307c204a400083eb0b8212ac2138b5880e30164101807107a602341f585c10b9612ac1ff83d51e450ffe36d8da687d700042278b6109563cec22e92f11e55023602c807107a604a423083ff011a17021e9c6d91d6901c6101800116c60004094807108ea2db2038cb5d0a0a2dea02cc203000201642278b6280b300041f583d3040612a4000935f0b82105424d80591b5201c47914059825200040ed8d7700b2375a2e0c0011e76076c6f044158002010c08f8c1c87ab04a400083d503b610546d444a9889a2d8a20ac04f006648b4911405980b24a1a1e9c203082a113422783d30002175409486db0db206dc1ea81db1b5200cc30e8f350be6231c2dd43d58baa1b6c3248dda87a7113c2268001025216645ac83d307aa12a46eb91fb1aed12a600081db1e4612a46d4459987c210a222ecf4908d22d7a1f5c3eb082b080c0008b6287d70004226844f1c3e076c6df43d7896e0eee9e98f2a875f1b6436b860306061b22167c5db059d0d560219360859f000436c935f059d0bae175865b0cba33b2175cce30cb2337a167c8bd0d4d04a60948277880e0fec6cc4129825236742098edc84cf36747838ea71e0601341dd4203800214c428f845903b6115a094c203025200b420f8ee484073664094c411005a01e62098da4805b06dc2ea8d5e800301e401683f923d200b40008079040a36744988efe811b441c133402d805a000403c8205036e02342ed81e71dfe15ec753408d805a01e410281b7011a04a410181e70b7a09dc167867b26710b3e7728e3d00661134025865e84ef019c30293210c0a019c2179136840704a4319808d005a000403c82051dfe080c75341eb80664baa094c129011a00b40f585d91d66080e91d8e9c83d704a4046802d000201e436d81b703ce3a9c7858edd0d064a44019841510123744889915d0882166478141e78db61b641e68c2e8253000403c82050db61b640db8eff1e460f3430281e6811b00b40008079040a1b6c36c81b70bbe02340948eff1e460f340f3c5d90b7504a603c8205005a02349b880010db614c41aa85270a3e06dc09486830bc63a9c75f8eb3079a17646ae4129800201e410286d91d5e3bfc7918679079a17643498f26811b023433f867b1d5d02360468127a6e23b92046c5930066113440c83da805b000403c82050db614c436c851f036e36946c88d9d079a18142dd8d990b7a17642ed81cf03a636a46d8867d0c222024408911308ae11341eb802d0c861a84629402d9a1a1a8431b8b90800300b46cc8079040a00b46d285c3025217946c8868308ba105440488071aee444c8b481e71b5a023474480010bb236a2046c5ff0db61b5c235866f04f635ea000c5e50db64a3474480011b52023409341e780f208140168da50b86364422e880722d2202488986830bca10546bb81290db611a413b8e89000236a43078126811b093c046412980f208140168da507c245e2016c40700f20814016804f1dca00cc035804f0e7645a40948f2f0bda0f9c0f384691e4d079e36d86d70bfe19bc13d846b1bf904a636d86d90dae180c09486c9098607b440d85e90cde3c9a046c4410ca100b60f38079040600b40468ebb081a013c73e868112523d62046c04f0db2176c716873d22261a9c24d827280e30ffc02cd10704e500b620685e50fa6206c26181e71de2176c03c8ea3081a179402780591c6e023477a92371dc200b46e681eb101a0c4c038802f02b2385a0f5c6db105a184c774402d881a1b6436b802d00e64f6c1898ee9101a452c77688b10d25023636c86d70c060c24368405989861b6436b8059011a3bd20f3c40d0bca48ec94841298db21b5c046c6030d8d01e603c81eb1b1239ec1d78e73011a04a473f408d8832023474186851d26033c74b82eb1012444c133815d1c1d033e36c86d70ead02361e684190db614c41aa85270a3e06dc0468e971aba17642ed8e8b1d2619f40678290811b10642e180330db2178c9f085951012383c88982cf04e647ac24d86af1d2501e60f585e7011a0ebc6c8860b100e19ac0f382e522d220243428db10b8201e46d087f71b3a106c6d882e5103e36d434583cd1b42444c0d886db0db2147c29681b707d616ec6cc84b70bb20f142508da91002351431a83d687d70b9440f8db51b220d4c1a485fd04fe36b43c9826507d6302a40fc6d90dae) (q (ReplayFast.packedGroup 6 0x15bc37c4025836a00141e6858501721c7200fc6ff0df20e7c6fd40179236001600f82f5003e023c1b88399077200144b88017065a1df200fc3b7000a25c400b85db0cbe1094472808f06e24c0c238801f004a03a4337877d065a18d2337c6590cb6256231ac5ad0b6e1b2405b8fbf1f9223e47e145db811e00142d9c71b1af1005e438808f0b66169400b4471818611c22e0c36d030111c60788870802f02ac9d38649011e169400b930b04aa0cb419481dc88c315741f24425811e0dc405b85ad084a0e5410f93c10c6e166a212c08f0b5a007c2e043d1872a43fa1dbc08f06e202dc2d6801f072a43fc1db930303fd0ede047839d86e24f021a3c0ab04a10bd605b85150aee0f42047c2f5079a21c421385030852023c00280b70b6616b42d2801f004a186c7ea832d01e2192c38d839d073211c428c83b90e0203a49d48dfa85eb24bc002897108f212144a7408f800a19ba013c71b077d002638d82f4800b02dc2d985a5079a06d401385850b06002432584610bb600148718f031e6a11a44a786791d6500261a38371036a009c2c18585001218cc00690e3069224a43f186850b5a16941e686190d5e06b2004c00908c2023c31a90e2868f0dc40da80270b0616142d985a5001202bc3248635084a05cc1a383b7077118d61a98728876f009c1db85b30b4a06d42c28583001202bc32480b7079a18d435290ff084a487404a8f528c6b007c0128634804f007c0128871004e4c546bc8634804f009c2d280b70a9e153466485b3002e009432880bf0bca176c7dc934720ed1f1e202841f1efd1b0605b83cd215e11a48474027816e33240da85ad0b4a16dc283850b0d4e18642f280270ae21b040d645e592ee17944c246038c0619223c9c6590cae237a3abc8fd13161aec4b54611a1ea1f12013c0270c211bd644d819f1171002600f800921c60d041a9800104a11a4e4a98473125d1a1628581b48c6f0c8c95344b5896a0b6230ac3711afd182e2e1803d25e911b606c846c87ff37ac96743cf81b203c214fc33d060209f205cc09507fd02de45886d7036a02dc2b780b902e6109431b40b9879e0ffc2a586d7084a02e4230856f0c1616dc28581ad053e0e649dd86fd0eae0dc430a889312fa235449d895d07e623aa30ac481127d0a7e30a8481053d18564498915033e22ca1e7c5ad0b4a0f342858619024f02540d640b98b66169431986490a9a00341ff40b7916225c436b80b70dea02e430a84148173049c4b883cf0cde02e4342921a8cdf10544b843cf92e210549948870824f16cc2d2864b0c9225c49b2866e816f25c42d985a5024e0f3c32580b70c91049e45889710b5a16941e68693024e1a1432f8fd5090a186c7a941278f26049a349c9710f261a4a1e7c3cf1c1610522edc5db12fa236c31f89448f4f0cb49ad40b5816a1dec2bd47938aee18da3c0c0c3172d1a1645885b30b5a1a123bec8770342228a3abc50105ea47e2394c00104a51b0658b87a68d5f45e474c46a580020d4c1a08252816f0f3c2aa80b708b102e62d985a50172192c22d4693909e068442946858cd21a0606c92d88cdf21b423e88628cbf22cc0d088928c87069444d463782f60f463ff83d08c6b03a4078461582e215548714305873e15dc0cc817b060a0f02238c5b30b5a15dc1d292d90ffe066406c866908e112ae1568d6488a30f3c2aa80ad08b10f462d685b70d9a1b241dec3a506610d362aa93c685bb0ca41e042c186c24dfa046c36721ce0a4a013c1b50582438c77b83cd1e220cfc0b8834702e6009c046815d1b6e0ef420081270a1606b2046cef7067e05c41a6817307a20b7471184bf065212ac445890b033e22b2013c2c121c63bdc1e880271c4612fc04640279dee0f347888171068e009c00b8159024236dc28484011d090b061a78341000211441708615000239bc77c83d11c4a12fc1604615800239bc0ae8ed9057a23c2170c2e102ba0b6a228cef907a212dc2288f1e8c230f3c1e88f571eb214d2307d0c70525182e0b8854f07fd180e85c864a836b0f3421381b48bff15b427045e58e0a262a2edc5db1276190446a45db8c7618f446741b5836a24ba2e4c39722ad170672b912a8b7f406c1d690448b33172474a457b847201a2262c3a1066111762f4845c895314648594497892e102c210841720b510261fe84091f0506d60da84a8858312ac16088e889530f342548f8107f63e3a254c3cd080e104c82c44718b5a16dc0a0890688db0e840cd44618a9a0e7222ec05b04ca20748a741b5883a0f3420784031efd06ce0d981b50e9110962c2858321c5105649f847512a50ffe36b856f21c50f7e25583de87d7173401e87810d4901f6027803100f90fa62e2860c87bb0dcc86443d586d618f429e86e487a749e46cb42cf88fe121423c8cf4852b292c0d08ae683d7152c2c441298d821ff2093c29508d901662f8840707d1015601e83dc805b1aec5c44001836e000402a81e70b7a019c3028059005a0f4c09481271dca00cc22683db0fa21d148f49121085e136c3be8e3c824f01641e98129024e07ac88988090cf61842093c0590cf6000401683d30252049a02ac059000200b41e98129059e19ec2df83d51d4639ec0268055105e096c3eb8eec87ab016409483d3000200b4167867b03d6444c40484711d4239ca167cee51d0e00cc2e3844d225e) (ReplayFast.packedGroup 6 0x1aa41eb407b80ce3c5c28f852d0bae053c1dd407180ce015403884110d061b6c36b807b016a054c94d8dac82a700046c285c30db61784944860b1012110489e8069045a19442eb80f71b6102d6033807100f61a0c0a9841100021b6c29386d7140606b423688af016a399a0a9c06700f6104434186db0dae45645018153115e09ec07841538dae47a466f8f0708de02d46fb80d9035901ee2088683000208345ad4071800239542e286831b32107c018820322b201ec73d405580ce00041a9834104a6015472a8ee904722ec4772841f1b31015628f853108ae019c02a8071089a104466e407180020d4c1a0825300e2397a02ac0011cc63c8c341803d0b9e10440a981e5252e2024889913d00aa072424d826883cb178c2f3800b075e3a2a0a9c0051e46000436d86d90bba3cec0a985df0bce16ec0dc8e8a82a7000473185cf252e202407bc0f719dd019e03382070c4101ee8f48edc80cf001c36d835306921b5c033807b0bee087413e866680f7054c293851f0dae01ea0f0c04d268a39aa0a9c00106a60d2406791d304fe054c7398e4f1d7e38c40f28d9082a70d3c1a491d3062a149c0f081531b123a142098e7a82a708ec0a98f4d03f236d211dd1d31c8636040fcc0312805054e0a98dad03cb00c40f241e1869e0d2418a80011cce392c7368e2902a7099433c82f717ed01c611c844d1775019e003862100ce1b6436b871d064e2d14038827706a60d2413f80010dae02d47338eb71b5a3a3c7a485cd2316302c1458cea819303240a98c2b0cae30c20a9c65d0cb6354a064cd231832196468e40b585d63024603407b8b121c6a033ce7f0db63674753804d00ce17448af864b1e0e08b473c40679d4e000472c86db0dae3c0c11c92d304cd001e003806711cd001e0648f31000e01ec74d820716b901ee00280671e26032479886db0db201ec7a785f31d8202d449585ba816b17cc0008e6f0db6174477c80b51e8901ee32a81e100ce3c4c1a983490dae3b0413f807a81ef00f4889913d00aa1a840e440c99b72019c07b8f1280df149c1a4815b1d09019e6dc8153000239bc77c80c91e3e3b040338f3123a6391c02580cb04723d142fb927e80cf36e47608153000239bc77c85cf007a032478f80671eb6178c1018683252e3a6c406823b0626136c037804b1c8d054e77c84131b7103260338f5b0a4e0d241a7852d09da3be40648e4709ca132c11d8e9b062a0bdc63a84171b7103260338f5b01924d6479840c99df2001c2f1859502ae3892033c527069249dc74280cf1e3e07e46dc40079b72019c0038f31019209cc07bc00101ee39ba064cf5b000e3cc40338db9000239bc07b8f130192084c26040c99db2000474d820f1c19001e76c80011cde032478f81531eb6001c7ac82bd0d160fac77c4007800a054c7ad8db901923c7c0008e6f00621b6c36c85d304da16ec6af85f91e26001c74d426d82a63d6c6dc8ed901923c7c03381b91d360bbc47a81f9882e3be20a9c06710bd032603380c910be3d6a064ced9096a019c0008341069e11c416d8c51188a0bbc1788e9b1c8e17e41fa88e680cf36e40338f310192054c7898ef9083208ec2938349028e3a12033c0c90372054c78981e70c0a019c76c80011cde36e40188349069e174c7ac8ef926a61e0c3e782911e3e451c1fa830e82a7001406481b91db2000473786db06a61b641a0834f02a63cc42fc85bb0ba6174470d8f5911ee3d147608253057a08e45c74153800239bc07b8db881930b9476c80011cde36e401883490dae0d3c74d830d061649dc789920d0f121e3489e831326a611947ac8f1f08a213740e492c30b8a3cc2033ced9000239bc6dc803106921b5c1a7826d05ca13440338e9b0616054c0328f13241a1e243c6913d06264d4c2328f591e3e4b0c2288a471e61019e1368db90db61b64293834900be07c403381f91e2603242758f31081a05a2275ced9000239bc1a0834f0ba6386c7ac88f7057a2d22268c349069e0c34031830e84db3b64293852d04da019c0318f131c8e13e47ad84eb05e2134447b8c7489f31b6436b88c284db13e47ad826d04e7207c789426d89f23d6c74d8ed90db61b5c2f882730f1a01fc997825b1c8e0174704826d1d4a3d3a139ce9b0be213e47ad8ed9000239bc6dc80310db21b5c18987cf08ca3c7c1398f5926a61dec335807f265e391c02e84dd1c121b4413685fb1e9d09ce36b862310be126c77c82731e6113e676c80011cde36e40188e9b008e49cc8ce447180021b641a0834f08e112d60008e6f0db20abc15e8b451eb111c62e984b5168911460008e6f055e0af415d8f590d1a3892212c49109f212da20ac00504ae094c040913286970d2c19e82d8803f007c9fa8a57033e2bc217ac005013e3812167c005014a490a0dac2cf276e336a05bc00505521442012c44108fe11d49db8cde803b229c58d801d1545007e00f81a10346293200fca33034a2bb200bc117271d001600b8685000a21c42288693127d005e4b88871000a114420a400590e211c421280170bca001200bc5ad0b4a186417a801f004a06b2002c425002e262c37a81b50a0216b42db86c7000a02dc93c90030eae1c7485787930d82253a212c425002d007e0da8501016e007a238c0170d0a10963218970879b0364838401f8ade007a1dbc3a11e8102e62ba846c811f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc0de86a90af2014c22b81b9036e3fe48058f79208600c4026806b09961cf408c913d0071125e1c7880e88cb245c14488e28667078446284e512da153c1998339216628d40ae92a8866715c40dc81b723521f8c10541e183c22314272833300a61c942a7853123750cce199818b0672169c2dc81bd0d521f2408c85530b5e06e40db820b064a1b3437e8523097d0cce2d385b9037a1aa402985b5036e132c24b864b0b4a42ac80386c120850786029871d118a06e40db820d0b5e169c30c83f90b4e16d427284970c96014c23281e1207a13441998511815a03ca199c5e70bc907862d385b509ca125c325805308ca16bc0dc85b9036e005428885270a5a0ccc19c839b02c61b24268800b200a404c7d785ef03c11b0611c80148d5f153c9e2469b8a0e07aa272c05309ca245a349c37702c509c610b82708d1b0dac3e2864124d9118e14e8748837b0ddc0de445788c6115c486468789fe4722342c065224112a6254819885d3166411c82e88963151408484b08cdf0c8c365423b832e065428c823a8ccf00cc20b922e8cbf05d40658e408ca30424038464996aa292c0cf8ae6804b00940da43df80760f7a1a9c28b06a51186385846087d3022c1f4464786e22c3a212c54b084919163868a4889af174c8d843458ad637ca0a7c345029d0f5632384d685731c441ea423f86c60ae2119c23f046509061b482408c870d8c3b4463587461cd2311c5631c7d0b161b682c486a70dac3ec42e18aee28c2164c0010591053e1a9814e837715cc17386fc802b06dc0dd88d710de0d1c00a82e10c45005646b886f036e06ec1a380150c47014c48b44b587460d5a0dec32b03790d1e1bc834688cb119425a45a58b4a245a306c50b2351182e14e82fa8a6316bc2d381b9036e142c2984605851a196c82045e78a16163a2f2c85110ca068c42c45dd8d0e4b3a2e2c707038d139600a82e1912e06944b640158b8a0054280856d0b5e16e4170927902821b2427285db8a3646a2170c2e1112d171644b8015077a0b8200ac897033e22d400a85af0b7249e436685c510dd175e10b865b10661ef22e2c5b50b5e399428a4333837206ec2938d9304fd005644b801524f20b860cf88b4837b06f40db85c4802b261c170801512ce071c47d401585c2225c0cf801511690b863848980802b210c8638981002a008e2a585072351005644b85a70b721a9c43790d3066606dc0dd87e10c6642f42b8801500460b8419c81990bae46a42a6894a8baf05643f182de85c3434c19981b7037a175c17085cc8baf005401187e10c6638844a545cd8a9a46a22e2c2d9023e21d22ddc4ff0b1d16de0f5854b20e911be0dc81bb074211ba2d6c55d0ddd16964c0871312e514c630c820c88af115c4b6403980723f42296c85910aa0a3c43445278a4e232446e828f11c1149e28888cb051a2342288c2890516244212fc831107e1ecc12f86ee89f31c141f244eb8cba031c9d844dd842e45ba26dc76b2075134626888d911a218ec46644d189a225e431f894089a3190431e893889972604199c33311d9014e02988c488df036413e43338d42257a029c1b9036e014a123c839107a1e5439c824706660ed2232c46508de263225ac91d12221c1448f44978b6a169c85c83790c923882238c29d06322eca237c70d12f11196384871312fd118e48b84578e2a2602228c1cd041510262fb928a880b0fd45008a0287eb121423c8a1487d73a444e489cf0c76274a1f4c00d0c6622a21ebc4971c3a103c2048f7e877711d450a43af8032003c05d43018032003c180434f8da6150c3ac43498ae207e21a0c3a101b2065218ac28922d90c062b8816901aa065a17bc5d3222d0bae9c087b484ef0dcc2a7833704ee42ca173c6c30d7e01f216dc6d508c611a43ac88430dd509de740826904b909ce2b7871907321bf2136c5730df109ae2e1804d262e38b2134c081007e0012133c19b04770ce40c64185843e061487f422780c20fc2110c6290bfa01f2101c3910e0a4d720fcc54d0b19079e09c814305e904c63668e030d8d0016002813083cb001472941af800a19120c8c0050d350526002814882d300143d74153800a144206ec00501b9053e0028226829700140d74135800a052a07bc005224d033e0028134819700149c440b5800a088203ec0050b7500a6002802880f709ac9a14079a00606b2038c48f00df150c7134067906220fc1174055a1ea0802003c0551252001a02ac00100aa01ec03385c51c9d019e03e805500e2019c037807900f639cc05a880d062601340008e6b1c9d02d62f38ead0c1901f602a8d9080f7019c02a8eae80f3019c02a8eaf00aa01ea037c52706920d3c7578e7300f201bc20d821d0bfa3aac6f780cf07ea066c75f83151c62064417b8b0c80f300041068b5c80e3015403380710a4e0d24757807902d201ee20f8d9080f3149c1a4821d075601bc1808e8480e3015403380711d5a3aba038c06700aa01c475b80791d4e11a467040799d6e3abc2f080710372079c75180011c9e0fa440485c5007a4bd42268eb30bae03dc75d4071a3d201be75784051d4d0156033800100e2397c77285cf00aa08b46d28413019601f40268eff23d23a1a02ac06700e23b9403c806700e23b940008e5f0b9e00f402a86db0db2147c296806f1e2e01ec328844105ce1f4439881c9055e) (ReplayFast.packedGroup 6 0x54400b832b0e3e27c4329855d0daa27ec4ef8a1f13ce28ac1ad829d1a061a841498f5504bd005e3f980170e3e27c432989fb143e279c515831917b5005e1bc80168efb08dc3bdc9fb0cd306944cf45058a0a109a0e1c0b1005107060e081c30cd11dae32d91b48ed3482413f475987364eaa06ec3a1043e0de439484a90aa603740b488a5033512a609b810d09511d5e4dd82d68e6b168c95746918d222be2398c50b27251cbe1178d1e8e570ce43c546e78dce3162394c3791ba507ae0f5923e8e1f1ef4385d1bd10411c1e87a82928b5f02842d746e78d4234da334c6e70b3916c62d585b10cd21452380c6d9228507ae40981ea8dfb1c246ab46f9958e08bc55646f59aa608bc68e41eb83d61eda2cec1eb0b391bae0f588008dcf07ac39746d183d61caa364d0bb045d0bf61ca8371043e0bf495345138a861a84373423fa18e1b4c6dd916b0a2608fa2bec0dd138104c62be81308ab7156c691402786e60e5401344578f7a436422b449587260c849ad41338c0204ca152c2a500f907ae0f5895108fa25d2099d12107ee018409942a5892a0a922d2cdc1014602cc0b485a48d870fb421340b3814602cc01446c19cc21162354c18b06720cc232fd175096516d60c5924f06760ce4052809b0b6914b61a680ad0aaa3704086852c8c1b045c15191fd03c217960a28160836f06dc7d48115021a169a2ddc379254506de0a083311f5206dc1a1833901aa42cc56c81e08b731f1414489f88b6b1f542d38169032908ee2d3823a8b5f05a4029452d831a0ce42d3819504ce04f429681688b4f035406880288b4b1fd40ca4553874203740ca453182d247fa125c0d5049514b629284be80a70e5c02992c883d707ac4b7450f8e32163a26ac56d27250f66433861885c34b6410e82e0879703dc25c41eb83d624b44ba847b12a10f26271860105c50f16350917683d707ac45b83c50a9a18321e2c60d07b225d426a83c507960f2429b854f0a5a158c2878933110a255431d816b0ee514b64a3847712ad13561ec8975078a0e9c2d7854d09a21352287c6d507960f242b3864510861d640b584771101135649b84771291134627f91b887b315bc28589752726254423b893c878f0a8418f83d8878b14b42a9850f078a15c429683c709da4e4c2c787030b4a0db435584d109a90f1e29683c50ae2246474081230a1e0f1c27f93930a6216964aa894308ee25ea298c50f12320f1474081230a5a0f1c29885538ace2542298c50f06da16ec38183c50ae213fc9c986ab09a214b426ac6d502f205ac1e583c90f6a1aa441885b889a315242a28964878f1b540b583cb078e260c4a889690a92159c26887e909a914b648c852d1311143e28789188a5b1c642f3450f83d622dc13b889888ab15c42a7858c878b22dc0f5c98303d6143c28583c50b1e4e4c29285570ade11542968531212604642d345318da605b41e583c912ea169429885490f6a20c42a945a58da605b442184d10a922132296c98303d60f1422a850b2726155c29285230a1e1b4c0b683cb07924e9c29687b50eb220c442189750a164e4c2b785250b1e14c42a9c7e10c661d542d34531913e080c442452d888215242a185e51112448c3aa9155023e02bc67d44558a16260c0f583c50a9a46ea1e2c50f0da605b41e583c90cbe169429885530a320f1447f8913124216d448243c58da605b41e583c9078a1b042a4836d0a590f168869349011624f436983c507960f242a387b50fb620c422a87c50c76234a360c6d302da0f2c1e488811122227c44285b58a8e16d22a9c50f0b4a14c4369850b02da0f2c1e485890d5614dc2a787b50eb21aa441888430aa616e41b3836d10f6224444f876d07ca21e22dcc5b9093a256a2a9c9130aa621f2298c50b0b1e05b4374856f0e32162435589090a9e16e41b685308b4b142c2d2858e8d5324d4440836d0b71197e430885d08ee21aa287c50b0e06163a0f5c50b0b1e260c1b0850b078a0f2438181eb0aae143c2b493931266253424e863b10721f7422a808b01e621822dcc6d307960f242a1852d8f6a20c42dc41eb8e06260c369850b02da0f2c1e4852d0f6a20c4413869d03d6258414988ef279e197a0f5c1eb0a46471432fc19f113117964408993111116e64ba849d127916d61c8884926b916be34389688b4f1c0c0b683cb0792258448c89510e3215a44ba8989069e210c9c845a58ad215ac482871912ad154e31d87e08a6321f438c889e8a5b260c29b85490a8622644b0823d2375149e38c858a87870f0c29387150e1e35b2293c3c309cb33543838cd689a30f241e587588997018486f44bf83c24b7c044446f821a0782232cc5b1a761a846b0445786ba394220ac39b06423eb2199c13f20e2057c06880d501ed0c061d190fe85eb02bc3ef4073883e01ca00ac0150cbd06ee00a81ba84d3005413442e7802a0c020f3c01503cd088600a8220859f00541734277802a09da0f2c0150829078600a82ce837b005417a40b7802a02da002c015000906e600a81e4832300540c84149802a05220b4c01502d1054e00a815281bb005406e4135802a04d207bc01501ed032e00a80ca829700540a5407d802a01f2014c015005106de0c381890672014e28c8198807315bc2a78588802b0784437803900a611bc232801480730ccc2bc80530e4a169c2dc88c509ca)) (q (ReplayFast.packedGroup 6 0x243a2c8c3a70af20f0c33481a503222b5c0c883a70af21c842c88ace8df3220437c48f3a46a34c2478c6f90c222a820c8d0d723fa029404d819091df236c08d88ed82820582334c9e70cd223ae8c1877c8fd70a244e6417f8d76071c3f5817e91d311f450c48e78e0212620f5c62703d523961b1838d0485037e0b986d7074a03040bd92d901be47fa408c4fd1021233e06980f0856f152436983630122233c3e2883110761ecc39b82b691c7053c13f43cb8aa20f2a470c1e7092606f2467c6410122266c3e2445fa37e117a3efd2210b3e440a370c3670da61b823c8c79510721ef2360c1391af90ac61589154887318cc3ef42b18872116c4d886c08487085c31e86d304860ac411988ce856b155413142438da61e4415a89a7048522fe20d8e3a82070cec08140df810a037a20dc40f083610747c14011802222fa456cb53115a2de2361c5030d85237e0a18139019523762cf90f90b35236e7d482a30b4d06460b4851b0a3206640cb834301aa169c0c8810291b302a407948c5a0e204fc125831f1189188e1b182170c45124e15381110925235e1e68c3491ab06f422d48d38f9e210a24bc2170516125a467c28b260920d64678835187123462848624919f196460d48cd81b20d0409e8137119706f4076445fa75a117a2b4c5650ad2346a464c3f900d90f261e48fa88de310cc32e86f08c47197431148c781ee0582462c0d11067136c0af4717864a0cca2abc361063208fc717423b8ffe41c42ab8832814302ac2d3823b027a0282087c32b021d070e1bc87290156061c076810d10c9062608a8188821f070c0878716909302740a281648de31b5424788490de11f0e1c287c28f030a7418c82fa8b23039c46144978b221e0424b48c38cb20a3482048bda76a451245cc34101b204dc09e80cb01d911460f6880302fa0c9422848b78e4a22ca1d9c46525490ec61d983b0916b22d481e43b18762405a45ac3ad20a122ce2bb83a51a49114606b80d308a200a20e1c21f038522c60cf8b2c8da31b446de44db821e046c01441c38386136a457cd7118bd22b61468b4691530d9c1ff46cd820a48622fdc54707fd0c168018cc904e61c642fd84a5060a1b322c4c4ed0b11133632084cd0f89031e10b82890ad6031a453c8830f8913362668838914b0db42b180b4914719641ff40c78cba031c24b489f913e0fba171c2e301e1227e11385fd23d20a0244dc42f0bee109a231c36708c522660b8837909690b562a382d4912f31ac1f18c668ecf20c49c1883688871d8c3b384430f69224e57e828f15d11d7e2bb83a50ebe4b62448c5a90b35222e0bd87578eae0302221c7e70885222641f8876910b38546384881838e21ec530487d88ea29a243dc22f156521e641f8c0519ae08bc65a4877838e2c3243ac22f18fd21c632e8ab28ab715642ad486f8c7e334a436c475196921ae57986411669083e0f6820e8bb30de410f80ab0bb121a610f834690cb034c06b802890c7318c3e28b9490ab087c42a411386e6377408981e090c302ac164485f81860d1223fc47f0359217624189dc90b318fc8d5485586e602ac1a38df11d19214e10b904e8f9f0e3c36a8de88b3b1f3c2ce4851963a11f458c484f945e1f144ea484d966a1f14579481fa4a21c6a3fec63b0c7e2bda05ac7051bd9028605a80a088af1c4c22b46c18aa21b0201dc03b24b10b56389881e80030b54000471786ea4e52138c28b04e1145e38b85168b970d6c3fe417d843e05f21efc5cb07bd0b26953821f072a39041b882c88baf0a2c2eb42db8ace0b6a119c6d30465091e1ae824684b31c4c12c45298d4a14a203dc41700f51876203861c9067030c24b482f87020e0c57f482d814e03ca413c47516450a161428ca308f23272142c47f0509209623a8caa9043208465484751965208623e84831945207e31d8dba86d3085c1b4431586ba0c522dcc3610b71136e06590e486d30da40b5829d09b518c632c8cb2826b04d44f9443d887a18c2135c41904d520762fb84e08d531a5c354481b9a5630ec32e8d6890330cb4108481181ee059a164c2c904a1203e2e88bb4901314648fa48058ae62012300c6011ae51fa6108886704221fa41054807843e0dc49a091089003167c97c478582ea1e123a5c74b04a9176612b85d904a1028601480a101111ff61b38365152d1c5e3fe87170e2a359a3feccd10e22335224fc51b093d0b3e30085f5085909b6167826c8fef0dfc1c08bf88feb11f44f247f385262b523c6c78d166d0f260a085750792471a3f4c5d50c3112d636b821f096916862cf85a30b420ab48ad47dd86f242ca316c62d010e10fa16bc2d70dfd1f6e6268cd50d4232f23ecca0908ea284a3ebc9f713fa0a4c4f047d393ce0a4c50f47d1943e28ac35089e685973074215400180020b2a3e5c65d18091f261c2838f17d91e0e8f4821d21fd070e19581cb193d05160a28782814302840e144e78a06139a3dbc9b50342267a3d7c3890325005e00b81a1133e1e4e85c877c8f1b2c9c3c4c6a1160d005e00b89b48f0704ec014477da5ca2832033c06705250df6281837c8d5302d41ab437da7ae00a20cdc1a3136904d623a89f4816308bc4fa40178aea1df41bc80170742087c0cd819901b604d40588dc3030d097e23e8a06802f08dc4e283bd145a1df41de85790fe60cc41be83430d52) (ReplayFast.packedGroup 6 0x118623e8b68871b210c3b293d91b9210c4045845884e323ec4668c27119a1394084823704e20e34191813f0d7a14fc2308c188a7f1394247806f187d0e3613e838d09de30a45f980c911b60a4a1c6c109071a30840388c18871b0e34230c47d18550e36084848f066201bc5fd4271987a11f4611418382de0e5c0c182710aee47fc443813711ed09c6466823704e10ae656b86f91086431c3f942719216118442190c704e22aec52982b9157d09c64858461108e1e6c42190c709ca0e3483880c3052629741388ad0871b1be442190c705262ad423e8ad083072334537416f91f62334272816f034a30140608183071a2e8c6568cc1197e08bc42190c70fb638e21c6c151034a04241c6853f196e0a84657453f845e210c3b2831e871b336466382a189de01c20c1c1a502d613940c18cad19820a84489418389ca172c0d2816b0a7e0e340c1806717410e361c684e48a7f33646398bad0da60a4c1c3829d09b905be46684e502de2a3c54b8a8d14c60a4c41888fb107e08bc54c416f919a13940b7876114de14fc5558a531582197410b8289047514fe3b08ad7094a060c0338a50894b085c1448871047505be46684e511f605bc53784a5045e2aac55a8a5114fa12ae1448d02894b212c252873914a610dc53f44a59086212c86387390526060c543843786320c521efc4a509550e3665a816b045e210c3e78c70866314fc0e3431fa42e3722150cba30f9e31b2137c7bf107e21ea0f1ca3f051228f20b7c4e506b62ff455b8a5f113a2a245388217053a0c6414483b50f7e1f043cb87ed01e203cc06180d515b6022c0de826f11ea03d40f180310da210dc0b74131834626f2060c2af026213941e780c0830729740d28baa826304c48c18183163e060c4134249966a120c5904131830609244de40db8236059a060c183055e213c12481830af2036c1d180c106ee1c944da833102624b62060c579131e26443b081b907460cc43fd872507be03043478de481b723ac124898f071a0a84838831f117604fc06d8832871b09241c689908b2326840d289fe871b09244c783a106620e347038404871b0e343314249918209221c6ca2113a20e34514899d0ab228544f78a1d0a7e17121c6ca21057220c441f838d08fa071c4f6424983062ccc0c1860d04922bd4157876d0b22485c38548db87164c3a331c8e9144d18364608183166d09264da81838346060c124818f12222082124cadd0307475c0c18249031e24440d1882084932b740c1c8e3031e15e433188db055e15e4331860d0b22460c194818306de09249df89f102fe13ac5094249834209245084909818635ba471c36f0342063c15785790652198c2c8860d133e4c0c4718909122a29fa484c2af0c1a130c08f8908922b068456084eb1555238e157860d03422b5c0bf8a848cc70ca433183c082ff04b40bf448b86560a840f688031176373c01480d309151d7626081ff0bf210b2331c9db0e3d01de027917f00ed054e0a988e287bf1c940bd403b87be1d7401d4235846a1f822fec89b085e186c2e985d10c49157611280d30876027c044455b81e203cc06b81bc850314cc325427d8aba156a13ad135251504c61d08173026203020a7d293029e0a02098c17b04ea198c098414f84fa43ec87c85fd029d0dd610f8375279904ce0328132871b28a423e8a1a84930e340b689a113aa045c8fe821701160922427c4e513690926517884f0da60dac320824892172b4c23e8ab690cf15e4450460d8c1a0ca42bc8e5a8f1f140c43380f301e21c5613481648e17085c145870b0571092641888390f661e5414d878f0491183630684e50e2a068c5954715998a183638a81a30e2a245427281a1152a32ac4fd860d0a0611fa38ac4e50e2a246448a890b09ca069459b8a3b06ee045c0c38b1f123602ac00b491b86ee045c0c3808b099a2bd248cc4e51629245648a84e512222b7248bc08100511c5658a8715166d24562728b15034a244451d4913908608ba488c6932306263a451c63d06d6228a487cb1503422a52486c90d051a0a24579490d96260a2c576490b8b222faa42ec85d13b11646272859115fe068453789df11b74544194811711b624260af923101e1236e19481171d1a057c04d80a50289219e28181668b23139457f81a3180914fe42286bb0e6614fa272c59109ca2fac4608c0489cb1394630847d18a91dae145876a8b5716ac5d7486390c6314a308c611045d1a6606a80f0855b1a6415644e58b2213941d288672182236a099c13325ba1452483ccb508fa334246dc8c50e8e236a115d2d90aee0e941158085216a145246dd1ff25b203440b48dcf16a9219e272886711b30e9486048678b2227ea42bc577074a215c28a8867249913962c8890711821392391cd2308fa354a272ccd70af21c8c27288c501ce23643658885215e18c632e863091b3236c46c88208a7f14fc0b5848f09de134a483c591118227ea269c2db09a5118611784608cd3196c65c45bb8d7627c2230c461156116463348591034a16ec47fc47518a916ee629852d14f102862dd82630e52043428e80a08b231644334819111fd216e252862d10b523fe0d28a6e8b2319a447f8590920b2b3c23e8ab2920304dc06580f291ff064447d81a511fb2acc23a8aa691f747fc09b88f9874a15dc44388f7837a03ca47ac35d0512))) (q (q (ReplayFast.packedGroup 6 0xcca0c4c18919ad08ce11980371aaa0ae67d480d501a203dc0a084fd02c108ce0598d6d04660f3c0e3884305722eec198c47517910ae6272816b0f9e30fa119c0370b6a2b520c4c1a5030700dc2da8ad6816700dc060852d119a13940c480b3030630b46ab8c89158a347c5eb816b07c9060e01b80c10312060c46684e50a5a08cc15c838f06622a1443a8b9d02d600dc46684e506ce14f43698843218e341c372829b0c661f5434c88d486630d9c29e81c71086431c37286e30c661a7446883310f9e2f2423c8bb0866305ac559847915390ae601b852d018223342728189030608cc64d83670a7a1b4c14e838715ae2f9c698816b042e1eec41e86e50dc618cc34e88d108f233c2119cc4117f20d9c29e81c7183e210c86386e50dc618cc34e88d108f2302a0c4c5510ffe41c4125813f0e2e149406888e10926117c01480f70089060e01b81831aaa02ce2ba814109fa124427191c70166180427d4183919a30fc272852d1ada2b5464c816b071e1b5414e81c71086341c5f240fd834a2a02077c33b0fa902ce24883c881630d6c0774037806e02c411980b30fb200dc05880b30ec2060c115823323fe0e942bb86d702e603043c5818906e63a341ab80fd060e16c2119c03701620e942bb888723fe04dc0dbc1e101e50626272813510ba062423a8a19139612ac4f64189941e27ac6ff8d02830700dc05880b30d021df2059d1ff026e0e942bb88870a5a1554081874d01661162058c1830162287a0c1c18301621df20c1c037020613940c180b100cf285c4ef80671455040e6e08103026e15f40b441038742154c0cc810d0952148c0814183945a02c601b852d0162060c0c48c2719fa2f446a286111a29060e0c4803703060d9405884e50a5a06dc23a8cb506e635fc5b641b799ee08bc42190c7052634320c4c0370a5a0e320c1c037016213940db852d0306309c0c48233178211d45db42339a6e085c14483311a2a10d464241899a3211d467f4183806e02c4272852d06d2060c15c8bc883070da401b80b109ca06dc29680c10512085c329818303120e3468f865d047632220c1c3a70af21c7c10b82890702060c1c6843708ea34bc35085b9099a1a347aa8232886f31ec67b84358cba08ea1c6cd0f08ea34c21b4c03706cb02c4296835f982611d460f433185120d6c18c80ef1a9216e467f42b9857208bc4218475218e0a4c5de42b988ea2efa0c4c2890632340c18a8d590d9234820c1c28906b603bc6818330816311b41a080d90a32149409e813703c212fc0c4802880e30c645424037806e02c403887d8816302c41de8037071a0ae2058c037143e00dc15c8071030602c406084608307069409a403780e200dc67e84751a2900de01b868109ca0ef403882b903060d7c68041838d02139408484ef091e01bc0c184e5021213bc247806f1a190ae603888fc806f0ae401b80711a8e33f40b583cf09ca11d45e08c17071e085c15b8d16857300dc0388a9f04df11d455541b3851203be18c87c2806f01c470980ef034a09bc11b803703660ae41afcd5507e611d45e142b9846e340213ec88f106106ce060823718b100de11b827d09de123c15c810900de0f3c1af8037030711d4697403799ee1b54084848f09de01bc1b2816b08f230541c7822f108621143b287e527b206cc3998dc9096212bc21a84d30d3e1a8c01b818286bf0ae4084848f09de01bc198cd1108ea34ca15cc3cf09c909be1378cd706be0ae40a8c15106610ae606082b902d610dc1b4847517410da63e486d520761d8c41f85ad0f9631ac1b48c00886f328c6348b9f17fe0f96469822e86bf1314198cca508ea32ba15cc4e5098a3122137ccd7018209bc08486d5091e13bc2ac816b104a328c5d08443207509be2ac84e5079a311c1988c4281df01c4060826f057204fc191930301e603bc0af42b9818201c41af826f079e08dc15c83e484df01c41e7826f15ae14fc1f28ab3042e197423a823b05122a2a1f2c87d14cd09be03883cf01820d7c56b8a6f0a7e09bc53d847514f909be13783e508ea10dc546453f94a211d452743e586c6299c5458a7b05120c648b6435f94e605be23a8a7480e329040388a1f00e205bc1af83bd071b288424784ef07ca03041c6435f82de01c41af8a1f016306940b580c109de28840a88237098a27a42c889c713c2275c3e7884301610d7e0388a1f02de01c4060835f08c308dc510848f13ce0f96084806f14550d7e0d2816b018216443eb89c713c20d7c4fe86d510620424037848f1442054426289e90f92214c4eb438d8fea278a0c1c3db0d6e16720b7c99f00e323ec0b78071030509c66aa8293106220fc39740c99c22355c084848f00de35b2038c27102d62334038857901920c8c45040c9819208dc27285790a7e118438d8fd48193346423e8d4280e309c446684e5046e04242e587ff064604fc28c80710d7a0e3c13e838d091e03243778843218e0a4c6a8847d1a410e36084806f071a08bc1f28d2c80e308dc03845cb821209f40b58071071e172c27780c90dde210c863829319161f3c5ec45cb84fa05ac2e5860d190e2f5446986f48c1b0424247806f1a5a0cc464b45cb87ca210c863829308fa34845e58643190101c603884ef0e4501c62e58d6b00e2354a2e5c5cb00de123c23e8d228b9711f4699453f979e344c64186231a69) (ReplayFast.packedGroup 6 0x214214ac16900690a1614a8009050a06b41b88d7f16b90a561428003034a3282142c48508f234aa137c1a50005083e28488c683474b648ff80d51201000e00492d10012000c0d18399223e292a0d1c0030af21c6c7ea8a4a8007000c410820f0006068c59981a3163e11dc591424b86c24df210cc2d5107a1ce41468477024a29f2107c0030012028447e40038006002485c8a948007000c0d18009217228ea001c441001242e42bc88b9116e000a0d3c7051145067638688c282df130c442412586b60672080c7110e59030643088548167029c1ba40998abe15a204bc1010559000e00488b9031e02bc11685790e42039c0598a93034e2a3453187770cb61d3c7dd80990006025a059cacf0af21c8400488b901ce29bc3028ab2804b22e427240098182068409280b3001200940b7823d11f905be28485fd05620cb410c41258166002411e899e804b03040d08025035a02cc004823d090a2b3a060c0251666009423e8b22814721940784009814600244e840a380122f8c05180b3274e00242418bba8147028c0d0800914b5028e0128af50013002450f824b041e0304059800902de09bc0b6855f024a140c3be8dc1221e028c0a29333138904961b98a2113ce04941508483020a4b24746855501161c2c42e93c1137d092e0048a2a824b14e4277848f05420414125812484df009400489b484934efc4f8420f8012281400483f4836b06844da416f801200943db4125a5da282a004c0b3001213b409280b3036a002427684ef049203c410780f302de0cb45bb4249801213cc01281ac824b03c4079812502dd086e079821982de03c20dac0b3001213b401280f101e605bc196829482df1c540b34125865a2dca004c0b3024a0e6400493a70f4e2e042418b62801302cc004802502de0cb41b28b330f1e12140d641258166002409293a7041e009423f81b4841f140c07880f3010202940a2820f02c1070602f875c8257209c58f412581660024520816f065a0c7c09281470726360c19d8359061e1acc1378284824b0c7c0d0831f050a0ccc52080f101860d8c35886e3106e1eac418876f0da605b45428249112a2b5c1c4829d0d721ad41a287b3025604941788219043607041614285850a0c7e01280c1160e009451d8b37164e0a4c41d8737063d09be19981a104931ac456b80550dc505be0128294804f2ce443b8b2a80130cc429d80b302de0924137816d0abe00241cc87a70716359c69f824b091e2dd2004c26f0abe09240b783310a7602cc2bc80270716002469f87c510621b4c0b683630496123c6a98c2b0722085c3d9829d190e12545ba4009871615e4059816f04de0dcc6b58d511a8205fc0048c948717120c198426f866200941378559165509be06086530882193c29d8483109a2cd45948831106e19043f38b250da61e242478f3705d5092619880c111fd05be1988025018205bc124816d0abe068413784830a762b44125848f1585092e3e288310da64bdc12542498492120c51c4249888209241f98483164905be1c581a102dd0e2e2418b0486630cc405993a72162342a1b4c659092d0a16060828486630094060833106cb0684482433383422b52198cb07164e2cac51d8b37056f04241504285834229e20dcc90901e102ce0dc886d037202cc65542818c8221ba12fc14721a9092e1e287c4841f1b0c23741b9834600940598b1f004a209a0cec37f1c99066e192820e8313071c34e9194816702cc4fd80b3004a066a059c511016505460b2815f0a120482098c8030ab5040e09c849281fb243444940b38166009448740b3804a04c201bc6cf0a290096012877d016605442bb83a5110e4b643b08237006e009408186d702e603040c480fd0a5606740dc91b322821f7c28a90b505010676295811d097a33ec3aa4189806e142401284048207493c081878a82a302cc0128037018205442bc84050a1210bc0ce84d71bce18920c1c72501bd04fe09f8b8a82a302cc0bd85790e4903f62a8853508760f2a059c0b3004a03f41dd8a0a81fb0094241825e8167009401b80b30316493c08c833b06721f542d28509080902ce01280b3034a27ec433832d138902ce4cf8025816600dc2da815101fa060c01240fd81fa241a0c1d1ff25b203441d28577110e03dc15c81330d021d842848daf08560cb442b415191f602ca07ec1a5120902ce01b82b90b6a02cc0c482b7030603f412584e502a231e46468b99150230b40b5838f06d1092e1e68c8881fb060c15b8189016600dc15c85b501fa0f340d2833083070adc0c480b3006e0e2c0c182850666092c5ce87c5106220fc43a847517e10cce01b80b3056e060c63d871706662d42142cc9b0666335a0c1c1a503120e2c15b80b3006e16d40c18365050a16d454a833311010e2e15b80b3079a31ec23a8c7e866329544788a6a856f0adc05980370572340423a8d1e856f062436980b3006e16d41e784e5053a0d9c15b838b038e210c863823302d61d241c687c506610e36609821717750ade0c483cf09ca02cc62081831a1e2f9c1c3821702d60ada1b4c217056d0a1642190c704672a9c3e28a5a82a30ccc0a84189846602cc01b81891932092e838824b027e0ccc06880f702c214241424189831208cc0d28365806e16d41b28a5b14de12945424365879a2a120c4c233006e062464d83338646)) (q (ReplayFast.packedGroup 6 0x49e418f91a90a6e0cc40588bf918f6321463f822f0212123c1378842816305ac1ad83850daa0c6414e86bb0162071c5d98843108a309c3a487ad05f10cc62b18d0d193230fc69786f11a890c7e2858311063e31ec63b847318fd0c7e18c829d1766339468a847319f90c466868d2f08e633ba17ec6e90e3a037456782fd0617067c59942fd8dd249e445c86cb192a30ec0738d2b1a9e2232179c19f160d0bc60cf8b3885db2a14038860a85ab11ec55942c3964a067c55d42b78cae0f8c84486bb08e631ea154c19f15e90a1e0018b9317be0a4c5e64215917e106c20f841320cd07d6001865308ca415a0c5c00319d1052e38382008233006451086af02fd020e00183b28073000c647401980324f3c0bf401993ce006401c870307ba00e40418a2b13f61c2451640dd81ba046438987091ad10466668870519ad03766b38d6d0e1a3352041c0390e0605fc2a7926a807305fc00c803906e608f49e08fb701062e1c5c48367169e0ac45b94083a77e00e60bf803901061c744fd8455136a27c43c08a2c810705fc2a793cb02fe15bc01c854f003228ac4fd8119143e1a844f889b506fe03740414119943e0e0c2b2816d0da61b5c0b8848f0d42150c14988310f6a10c429a80971132020e4f88a2513a20c6412c403982fe49e401c8083145627ec08c8b3316722c9c1498831107e19145914119943e28b41c18565052620c441f84e90ddd020e2a781190a0e1c742c58523097100e60bf9279136a05fc2b7854f0b1a05fc04189fb0aca28ac00c84c313a228940c5833b067a052c283803882970e0c3e988310ede052c4e2418b8c7a0a3c2b2816d0ade1b5c00c839b0a9e130c0b88337031642cc0458a1f021a123c35085430ee6249c218821511ce14d20a5c39b03da0c94154830b061a048c92f82870325020e0bf856f0dae00641cd854f098605c41bc821f029642dc85c912921661c0400d81f5093203e404190fe85631a842a1808684ef000c5bd41b580062f720cbc003165900660bf93cf0032279a043c8830dc5019e0018c5a8033019c00c817f036a065c08c8c2680cf28ac00c817f036a49e42618087056e0a4c4188c4110fe2fe200cc06704ee006426181b5145605fc04392790562065c08c87eb05a90ac6381805705d9019e13b84c3036a28ac0bf808700cd09de26181b502fe021c93c827700320abc365816f0562065c08c86530fb633046368ba3195a3d4431142b1836a05fc13b84c31456021c15b829310f220c20cbc54f0ae2475439590b28033130c0da8a2b02fe021c2a7827724f215c41578379029644a439490b3003204f40cb805f00c20ac416142ed8e12351a16acc850162351a033ca2d0e12019a161c4c30d96194c3ed816f202a3f9484684c92136142c0ae889705da415203bc40100ed021e8ff8137074a4b6436b854f0ae205c43c5852f249e021c29a86950b62126215bc70308a90ac6516870900ce287a0dac9b502fe153c0da83a7279606d40bf854f074e28ac158850b23750ac61c1816d144a287c4ef8a050e260a3424784f1011a01bc47281050fba2742156c00318690a860018a9a852b150c35084470892197c289426f8a861a843f290c7069e12cc2228512849318f431d8b9e836b05fc51581b5135226944d9823d1f6e26bc4db856309f21c1438341b593be05fc51589fb1f6e08f42b281b5217228945168a1f13a2150c0d341b586ce289451680b5141906960018d3a82ff000c51141358006332a071c0031a51005e0018cb080133584001c003034a24142c082b10011000e00b890701c6160400486150b02000c4e240e38b02000c0da4017920a04d42c08003055a002400b8a2122521ca485c80e3052a13940bf810505421f620bfc5af1d19038e2c08009217204d400180171442038c9df826f049228444d5817f13d509be2c08009217244a400187d8849304d42c08009055a4efc2bf8003002e28842ac853d091e09bc15b824910861f9486382c30d3a279c19482f321810b0e256844d0dbd0ade2478293056e20c40b68888849316040048003002e288407182490b8a28b209aca950b02002485c800302690ade36982930d421d9a14ac58101ba0022142c0af221109be2c08003145a038e142858100061e4c2c080e300061dea071c26f01c61db44f380e307321b5c157829502e615dc8ff828506e2005c95384b505fa04cc18380ff0a2a168430a815b10e610b41eb8a04852b1df414290b90f6d04fe19093a91b05038e14a84e5055e0a141b883990b02000c3b091ff026e15dc44392d902e61b5c3af80e306ae1aa42d8813e852b0a1414a82b18b02000c3c942ad8b02000c51542958b02000c3db42858b020022137c5810005083e2fc8310837716ec51641a18daa1b4c6b6416f82de335a0cac3f105fe01840ca419782d2065a095d0c70eca0db43f081810c66022c98540258c6219a2001c0030012009445c82ac8193375433081ba804b0094001c1a10005009600493650192009409540c980120a1413780c907320ac488f8ae681930b0c004826f26ca03c407980a7013a0a540958009050a4d94001823701aa083c06482d51a5e345415b8d1e85ab08bc23a88431a1a183c67e40c98192351a161c00926ca0d7a137c26f120d0ac61b883990772447c72b91ff077a215c099815b08550ab641380f3015e) (ReplayFast.packedGroup 6 0xe160018d748707000c5f4437f80062e321bac00315f50d9e0018c3686cb000c243436380062b2a1afc00319e50d760018d0486b7000c27b434f80062fd219bc00315050cce0018c6e8663000c64843198006309218ac0031a790c460018bd28617000c68d42fd8006330a17cc0031a950bd60018d4c8353000c0d442f380062c0a178c00316210bb60018ccc85d7000c65342d58006312a162c00318b90b060018b9a8563000c57842a980062f12153c00317710a560018ba48513000c5a3426f80062cfa12cc00315c509360018b52848f000c5be424580062a42121c003159909060018a76847f000c55c423b80062dfa119c00316f108ae0018aae8433000c63e420d80062daa0f2c003181d073e0018a6c839b000c61941b38006300a0d1c0031ab506860018d268337000c59741898006333a0c0c003166105f60018d0881fb000c61c40df80062f8205bcd8f0cd9005600a8d9b0162037c407823104aa08241cd81ed067602da06fc19b039e00546cd80b1067607b41cd8325016f02dc8d7830d21f6051c93240c78e3a424c38d4015802a02ac08c401583da00541268325041500566cd817d03da087c1cd80c701ae005406582a7096a0d5c87c92810d49031e1d78d8d234e07940e692810ba20832058c21f1b5643aa048c4ff09a901f636c86db00f902362ea8dde80e3000c564406f804e04d201bc6c10ab5009e0018027045a00dc564837b0006352c0378d61045a067c59686810ec2037c47d8c351aea1c0c2dc8d0480df000c6b183c318b6067c596806f1a0a349c03888cd186901c6001835d0512085c32e81b30476323a037c0031ac2024445384cd11ae323a01bc06f004e08b41bd803700e20bcc058819f166e2ccc2a48713051e18f43de883d0e720494586808d10761cdc41c8795051e0d74048824503020aec12340b182d60d74116882f033e2bfc59b80fd16661c4c0d14037a4f2400c8ff822b026e00da038c56f14f22b5456780b114de400c51d8383018e01c412c869b0d61031e53c8ad5159e02c453780c7154e11dc55940b18c7a1c4c1c08289042e155c11f8a850f8249e418a8a3b02da2392037c02700de355c5628c5902d6067c59592792006322461687cf05121f0409286fd1aa901be037900324f2009c1ae81a1004606240b580b118ca35b46208c9b1a8e085c18c829d1b3e0aa2058c02700de49e480181890046086480180b10e060d2415840b1a00615c493c835d04664e4c2768241036602c461f4241993219446424233a0060ac210cc57124f2114c6318c4518ae229c0e38c53108a1cc43998c55213e31420c4c35d15ae29e456a8a8514de1c240d9408d963e04c4573406f804e01bc04682f303420d740cf8b37167215242b1870903121e3414a80870ab62c344018ae683131524283854b0d36148c10c8b1f0ab6040c0888b0d031212ea10cc54901221f1441d8737235a06020d1c24308ad023641782f3034202340cf8b3716722bfc3c685490e120a2410b82c1242e0902046c5070a961a6c2c785230e06067c59b8311167101be0d0802715ae28ec53c8ad50e120bb40378a6f15660234063c55b1006292a046c16d0ac608b455382330866151c418876f107e1ed410084cf10be03c2037c709018e2aca01bd2d9074a1b5c0b9803680af018496e40278006009c02b8d5717ae2b146a5819f04322caa02bc003004e015c5648bdd1ac6000c0cf81a31659015e1378027058a01bc2b880571a5e11dc23d8d0d0e6233ba02bd00324f205cc02b86d7074a47fc96c813704320dec115803787be00da02bc71324f21fdc38e8c9b1882015c18c828d011a351a037c02704de0b1416a82f9004e09bc16282d505e215bc34d87130da6067c5918b270ac20424247829500de15342c442d594b62b5c56a856f0e260b5451d927920062a14537828d1a061a6c55e42d58ade0b545378ad50e261a6c55e8293149620c422880f10ede242454242d595aa1c4c1468565070605b456a86d30d361ac455e8543091e0234149831700e220c441b87e726ca03cc55388df0d7a0baa162c26f004e2b3c18582c517ca068c6b642c59ad2400c2b892790d3622cc64a8d3f0e0611c2154c7a9058909c634088b684df000c0138a79172a319462d819f160e0866173890123fd009e00186e905521c3438e8331004e2b146a5819f1656400c02b8c2d04e234da013c00305520cc4374871d0e1a08640138d6105f2400c1a4805704dd009e00186e90e3a009c16a8bdd11720bf461a42d58ac60d6c386927920060d2402b80b117f202d463d402780061ba438e88b10ac60d6c38686e905aa0ccc0cf8af505ea20c441f802708a22b9a17ac29310821f845938b1f0c660bd47f04333833e2bfa16ac70d09f202d4421819f218e2bd458f87e103f202bc21c421980061c3456a8ac905aa49e4801834914de086455342d580062b242f382d503590cc600186e905521c7453c8c5b033e2c1c1a48c53063f11dc62a42fd81ce0672154c0031ab6318417e8bd714b62f94154870924f215c48018b9d0d3602c2188c54906b62c8c57f822f10861d9486390d30d3a12ec36680f2852b15240b58b27163e04242478293106220ec3da8737052a372217cc19f166d0ac62b8869b05f209be93c835b04de2af454282b115a90be638187090bce0c42137c16b0ac6)))) (q (q (q (ReplayFast.packedGroup 6 0x9dc0b48013000a0e5c88f81b480274b6406891ff002605220b4c1a108ee0d72009c01311f1001634082ad00124b6406182b702d2068431e836b000a08bc1c383370f7a20e43ca9217274908be31e836b042e0a2c2eb876b04821e6486389c30dc108ae38d80051af208bc121822b14b6073c2b3836b0c7a0da2117cd7901ce0acc16582a901be0dfc1178843218e1f8433f90408597039c15981a10f7a20c441f82cb05164102165c34f169603f2042c7030202021444542b7872e430c13b42b58ad613e2152c61b11361882150c2a1209a19ec82542a18ce219d4824429f880e0a9214dc51b263906de0db84110f8d0a56032929e83af307c32b8c40836f06dc20983fb1f2106de7c1840720b5067615990a2831b145c39288c504e21b2c15980e7054242ba0c5c51d257d05ee1d888b482e715bc2934025804a0a54146837e82d31c0c0bd80850d021d5a042c6d30aee0e9438186ff0caa1b5c0c7817322a6145c0c680390d0235e42e4816b06da0ab40da80c3010a0a2c10b838708960a6c14e835706de019a0acc71b11420a7c1df411b829a49fa077c2ed051a0d9a022d041004a0dfc06f819d05290096145828f0365008e022802500460f3c0734023808a008c07783cf078903be02280230e420f0c0928fb3082641ea012c023024a062c0118045004a03cc054809f02d24b1c2d38237072e1c6c28680ef077d01160128125004615dc1d2868125b247fc3b083bd0e8e221c3f180d1026e0564298811b036e01bc1dc850d06e2062c0de80450fd2075a08dc6810046236445b40258046049401282e125b2034429886810ec21d1c1de811b02ce010c1eb820b10ad046e1708271077a1d84340832d10ae0f5a08ad2d901a214c41de811b022a01ba012c1250046009411b84c50a2e1c841e280e721323ecc20b907a804b008c012827d8e3606567ea8276804b0494011802500de14b40c5402580460f0c3908025024a39d417f8164831711ec240835e804b0cac13b40238316140493c8125016a00940cc828d00461b2c173900301ce0fc40b7819508f6347c97782b4832b11ec698418b824a02d40128199051a008c0b780232006039c81782e7004606541f8900301ce40a42058f7682df1964479402382de4b6406883bd05c20b9c80185711166008c13e854f0b0a009c26d8167065618846d9818b20461084812418b88161034816416fa3fe04dc17388f6804b0b9c01291ff026e23dc0c54025832a0b9c93c80b50332400c092802501ce0fc4365816f056b422483c84011f6109f68ff813725b20e9436b817304fa216c28a427d82e642d434a87f88317049405a818a82df22140b78cc6832b140413e418b88f612046514125831602d4650818b024a15c41d2888723fe0ad409b819503c2475215ac18b056e0ad4092819925b2030c6708cef07022a742eb936517610ade1658ce0856b1c4c6774125831633c45ae812519c109f62ed83c884cf09f43de419585ce15c42a7846f022a169c13341258ace1b5493c80b50332328463b828d0e1a1914421884510961ccc39c812518a24f3c1958a9d02d606542e688ef21a233746738ce5086615046e2419582d631dc2b384ed0a0e14046728ce7091e151435d84d281ab19fc81f40b5846e0c1412e80c3033215c405a82b50e6200141cb81951af21c0c06a82b71a61035616d80d5105211dc4218d0d19fa431c14990c118a50b6e68f84771a01065619f81951a3d02d612e80c3000a066405a83491af20b6c19fc0d5032b065415bc4771a1d06561c784771a1a2a9c5dd87050bad03566978d311566229467b40b5800a066438182db01aa34bc6988ab30ac620a41b68843016a431c67b87bd0fc22f24319932881ab0e5c7409279026e0f4c06a847b19e1035612e82db072e065480180e701aa23dc15b42db99ce11ec68f42b7856e0b2e23b8cdc856b15c4355419985960ad4165900301ce0cfc17392790ae206642a6852d06921cc49e2870307e2307c3658657185a123c23d8bef14ca1aec0b5854505b642220ccc199200611dc60f433fa006008c61342cb85ce0ef419f90030596302a19fc50b253d0b2e801847b183d0ad68018c408333400c609418d832e0014038414d8b3e05320bbcb33166e18ec58f41758092013c7e24171949e18f455441278ffa2bbc31e8b20812b21ac58e405394b221645524029865a09da006c00d06a205cc1ca81ad00a600a410e827e805300a4196800d0c4205cc093405380520cb400686210646130404a4029872a0cfc1dc400d867e0e541dc832d001a035c0148053253d00a6290868704ed0036196800d0c6605d40bb8351067e05c4263802900c2063412991b313724f741f48dc6831b0cb419482cb00a7142c13b4005846e001400cc01914410016002818d258e014c06a846e831b001404d80a502d100161cb8373030e063428c89030332034408a80048453372c114802884df0e8c10f82b501560de4058859a84670934137828f04650a96235836483a7074c152436383360bb40cf836283eb145c392838503e90f9609a807107bf067c0cb43dd8cfe19e4341909c839b073431d81e4879b000c1b0937a875f104c1d7400380061d421e5c003115d0ace00182b2878b000c41a43bb800622b21d9c00308c90ebe001848c8743000c51b438d800619da1c5c0031925) (ReplayFast.packedGroup 6 0x1f6c011878d0fa205b46308c6318ae150c2a693c5004e02b413186e7172a123c2b2863d0ee610c422c405598aa02cc53c89e70766318c06080550dce15b4280939318a611dc63040c18ade143c38c850b03f231442398c5280ab008c3c68c630766015463240b393ce4e9c0678c5280ab02cc5f580c1000e01546228b950e06099c63040b398c6315c2a184eb188a395c5ca81a70165033e23b80b280470ecc2b88c61019e314c398802313cd033e18f8c608173067c53c40b398c2359c3508d3e814702cc36b83a30f62028a052c12d05e9026e08b837723fa0b641a5815f013602941a18063035d025e1d18152800f4a9c1968007072a00dc10f80550e3223741b8876d0a1603cc05380f110ca07740e084270556094c110827e800f015438180070eda0e5401b821f0e322374953837100f2400c078800d01ae1e0c1ab80970172033c0b080ff060e17fc0aa40cf8f0a0d5406782508173034c10f85830b0a03cc29a80af0c5a224421f40798a0e02e4953821f06e2152c03c856d09224e4c25c84b705a60cb4348407980aa02e410f8719072a03ac03c83f9072a02e488f862107ad01e605c821f06e2015438c8395223e1db428380ed01d6109c03c40ed8a0e15b49c98691084903ae13a814e817302e42a58507263d035633880d4817302e407880d70aba03da06cc213271a082a05cc0b902220474068c86501d902e601f80b90226233c05f40b9847a38d2050c0b9170d01561e0832d2006163c280850b113e188402a4037806e1c0c19a405b8d622b5202ac1b7035900de06880370e320cd201bc05500b64c0c01b8d6680db168c754405b80aa016c98180378142454401b839501d6030419e83710ed207dc18186c70b461cd430d81d924120f74150806d057a40d433d9038814300dc1ca81ed1b060cf43b4406da5fe3fba02dc0c1006e034480186b30202034480180370d66016c418883f1ad20804599405b8c6e040c0508be280ab015406080d1006e1acc036805b15aa2b5c1008843218e0a4c8e58abc80b7045402d81331a1a03645c3413388ee34ba02dc06d022a00dc359805b108608041919303028e0cec0f98b8880b7034486387bd0fc218cc8e580c10526016c1428bd080db045402a80d1200600dc3598a3b167201b40689003166e1ef43f08af50c660a140bb406da00620c441f806c822b03440609003006e1acc8e581019ace35a4599814b1a7d03ae2d5926081b303442a68037072a07b41908d83067a4eac90490f904221a1c8af406da1e62c8a02ac4951702125406893a70182400c01b86b3170e2b9c5c4805500d903060689003006e1acc8a880d901d629e458393a7092a03047db886300aa2e22075c0d9072a4544381911914f1036619180d1200600dc3599151254e0f04381871918c203645ca8c6518c21acc10091f718c5038e285821a81b32c245758b0b0f7a20c441f90f31601034613b8d39027e1c6a066d0310ce240ca05ccb730d422d32036c84116c5016e420829319f900de191839b26b6016c1e0919b06760cf418783b72152048c061803700e21c0c38c8acf15ae28ec0368ab2806f00dc6b38037078202e40d187191ad102e601b805b23360cf485480c307360cec1878123076e0f0438192a707362f8c59983450ee2431c36080a18f8a156c685403780b6466c19e90a901860e6c19d830f02460edc1e08703254e10540508ae7006e01b41a28771218e1ef45e44037878200dc0d087191a6100de02d841507360f0405c871908ee00dc5b340b980b6105413b40a18e0634bc050806d166d028600487191ad901b61d4939080b70f041cd919b06760c34187827b00b6079c075405ba3360cec1b883590e06195402d871907360c340f6806d010b02140508b4316c9028631e863b167902166858b410c822e0a036d00307360c340f6806d1a162e145c185fb15c901b6801839b061a07b49ad806d010a2b7c23b8ae0810b4b3c42190c7010a1f8424e8a44810b2d9423b8b6e80db2d9c23b8b7080b7466c1cd833b061a004e0f68276800b001400980d90171004e06c8013000a0214036851100b5004e0028013010a0112036c37b0305016e042864f071a00140098025031e008c03783f91eea05e40d487790e7e01141d285770ec204548ff8133110e208c7e79027201200bc02d806c808b1c841e182b301ce0112042c013001200149b280850142033406c802701a103660668005010a004c1e1872105720acc07383b30ca642b2066c0cd0046140c47740d183660bac0c482fd114a0912066c0050173004c0c64085800a09c2009c013117206d2009c0050d020f0c06c800901720d04009818905fa41c409e81370666229c46582ea802711b42928681001218f41b58005078603641478013010a090c06686e5107a1ce4838819107160f2c1da40cd8a86151c18a817d015a4552042c013051e0d04004863d06d6001434083c30e42036412d818f027a04dc0d487750ea602143228843218e03b437281bd03c21932042c0cd1f81004e05c80050d020f0c06c80090f7a20c441f80130c8a0c2c83881c70431004e340834101b2038c23b813d026e232c0be40058012001406880e70566021408080130e362284820832105160a22068c085000a0e5c0684085800a0f3c042822a81a303640ac8340802700142d981b4800b)) (q (ReplayFast.packedGroup 6 0x2ac85c82430162414a125c547034604741254083a0320cac04142119f5e06bc843400582fe00140d140438416084402193d484d70eec0a3c0e7028d04ce0998a24841f0bcc0848b26835b1884192803d035906ee87b85c0835b099c107861882df06ec0d6816f1efd099e310803d21f9094e5068477142d09261ec803d0c4108ae051822a848b06cc0cf8374848702ac1bc88690bb20d540c3422b83c20cba10cc0f301e205842378061084d07e61f5864f001507ce2f981d98c4200f430c4185809a476c853418380622322049c03101264d4a0b9c39502e60ee490190e882fb00c40498598828f04741599040822b051c81140798656009a01ec0790c2e00f468581d91a5500f603c8a2500f211042ea86170b3e05f41718115032a060c2de8f6f1eca08e401e857b05d21dfc12d88130dda0b447ca41158c2e175403c84410ba239740be859f05c616f408a81af20363ff411c803105d2166412d877f0dda204c168905e822b068c2a68f6d1ec63dfc11c8bc7022a4f145ea417d8ba2185c2cf82e3047d01e630b81f90baa17442e98243048a07cc24f845b1ce23974045807900e215240be87e110761cdc2e081051b46061419582de830b0ecc10c907282fb077431e82a880f307e430b81dd048609142e881f31ce2175472e845b01162acc5e487bd030a20ec0be8c1f0e6e08ac03c8395218634546e48c5483e7185c0f942458c2e077450b42438c2e07746974241847e19fc338901f03ae3dda0fcc5d10ba6185c2cf8703023a090409981dd048607e467c424383ba090c50b42418ba2174c30b859f04822894121c2e300ae1b7411f4241823a1c0c69681d91a1607e640481f8847f08fc0ca81af1f0908fe82e81d71f2508be2858409084d08ae5598b23033e32d2110c221032a06bc7c642219f36075c832421983ae3eaa10bc1d71f490856835905f036e3e1a0f9c13303ba33da0f3c1e71f263e7c0cc8f8483cf079c83481b720b9079e07681a920fd05c60eb81bb20d1015e02b9061035e3e2202bc1d700ad00b60168b7680a7014c52d863f02e1079666a8249174e18f41408d0a832304740c881a283c31d841f24191871a193c012903c831b11dc00b410f821e009a075c67f01d5061610b828b0e1d051e7b881a92039047e0db81991ed902de860836f068638ac16c811f016d03167c581951f3101ce10382090309015e0ca8f96809314cc87e400180020482016c02d169d00ce019805700920592019cf6100ae3fb40dd80491fb200cc7e58f61005e012c02b8fed1fd2128c039403380ae04f402b8fed1ec206ec7b080491fb2012c02b8fed1fd200cc0628ff50ba6051c24d8072828f0b4c7b080491fb2012c02b8fed0d5a1a3c96681f30fe21d1446440499ec2012402b8fed1fd2109c076404980ae3fa40248fb5089e03cc0bf818b222a2832024cfe9028e3fbc0c68f610066015c7f680ed119201240268fbd1fce09a48a68166831b015c7f68f611fd203b403287410fde07cc261929e828f3d8402b8fed0322181c7f4842b031a16547e5814704d63f9a0a3c60702ae084c26081472525063630380571ec23fb40c8842b0bc60fdc7fb415982b226b2039c8c900e61d02062c4a105221f34039c7ef03cd015e0c6850b1ec203147f78057101a0c4c0394057829607847f580c51fde3fa42e1818d03ca3fdc26c805725fe3fcc2f0860883cb03147f78fe90b8606342f1882a83c303141f08100831b3fa40628fef03c23d82062cf61042a3fac0d7850b018901de019804f00ee23242c9873d222607b2062c11d1ff2068c10a8feb035e031430b8fe90066013c464861d0e7a1cec7f9820d222645a40c68ff70bda079423b81ed0b8e3fc40609102818b08547f581af0a1608547f581af1fd200cc02781a302fe03c406288c90e7a1cec889916903ca11dc23481ed25c63fca062c5e90be23fcc0628fe6842b108c7b081d71fd1083608e87251ff1080611380f083ef05bc7cf41f387f213d20f6c3f907b5079e1fc835a83cb0fe41f340ed882e03b20f0c41901d9077623d80ec83b311cc07641d7882603b20e7c41101d906ee20e80ec836f102c07641af880e03b20d6c40301d906a620080ec83330ff4076419587f603b20c8c42101d9063e20f80ec831b1bcc38d418380660eba013c3a7004d02362fc808c816b02d4002417d83320012053c0a7109105e6007929e80ef00cc03b41779c9204f20b7c40f01d905b62a18549047d05a61b686d309ba1ef20acc9f5033e26620a9c21f06e20e541ab4127841a195c11d4095824e02520a5c0f102fd03361ee814b0199053e3c88352829719d433d903681a3032c0684149903605bc0eb413f854a04f2010c021003603a209ec215085e03b209bc0ed0c420852099c48101d9047608e8516824b04b417e411d8e06065208ac3e301d9044e0dd8a208207165c080c429036e03b207fc3d701d903de2b7871903f103b60d68a05024a33aa069d14d01a610bc0a08215035902261d5808881d71a0c85040d7894e26d2069d29301ae453421680d3035a049450240d7a29a10b467580d3a29a0f5a067c549039e150c2a3831903560792059c0b32181027607980f1013a205a060c029017343c4059c39904f901561098276804701541d987db00461e3405980b90a9e314c63091bb0a16120462840b38766) (ReplayFast.packedGroup 6 0x18f43538735200900ce00a8027002e012c022805f0746000c037803d023a4a4c0198f5f1fbe013c0be80631fc5012e0d1800500960a3c17881250665012e00282b1058204b41884033802e04740d18033009619fc7d7404b808a017c1d1802700de00f400a80628067000c013804500be4a4c00b83a300de081c01e8015023a00cc823804f02fa018c8284033800a000c037805f03de009c0aa80fb008a005c1d1803d002a0474025804f006605f47eb80639bce051c325404b8006009c022805f2526005c00a811d0346012c0ba827b0cf2422a025c003023a05f403b908680670aec01881a310161cf43a0913d227e0714147831c802f000c037805f03de01140138205040e005436b811d000a05fc019801702aa03ec39290191fa24a4c15d902b1ef2012c162809b0051012e08e8003040a00cc0d1803110161cf4025913d00c640f2025c0770005005e001806f040a00cc022805f004e005408e81a30e4a3de47ee804b006201ac00b873d227a018c81e80779bce1cd431a40638c7218f48b2405f800601bc10280150bf2068c88d912b004a011c02f80330e4a068c012811d03223de48158fc1088200c4035873f0f720a7a013c00300de0814103803d002a01142fc811d034615cc01386190e4a446c89580250a06139c7bc9019008e018c019930705ee024c821406f8006161c0a540598e4a40f2014c00506c5005602280030bf205fc00a820703f609bc115401582fe00a40e1801501bd009e392807e802b05fc9b28059000600a40f7804502fe028c0bf81c3034620b4068813b004e005202cc00302be00a40f7804502fe028c41680d1022207d2014c17f0006007e002809c803b0e4c8624017800a066c05283308007016401480028017068c14581b48007002c02c8317023a068c0028725000606440128017003a01c400f85490c7a0f3409a401d8a2205fa00bc317023a00140bf824706c606ac041400380b21c940058317023a068c002817f0006091c07783631bf2020a001c0590e4a002c18b811d034600140018633002e01c43f08831107e037c00e81b305e20ad40c485d1034605fc6c5806f031a041c13683d505d500762a4811d034600141e6828d0489005e2e8817f06f202ac00b80b8800705fc00183790156095400bc279030d000e18b800502fe000c72e82090251000e03881a3000a005c001801d048a0a341254015831a0baa005c059034600140bf807704ee00f4104800b1cba21a4244801506e20114392807f003a043c0c6400b8012002c0da407f87460322005c05904ee082401e8077023a068c31e80ad200a04747d7901304b6002c30c85f70421002e018804d023a060c39e873b227a19ac03f81e9210e164c2f784230392002c83b9095055e46c433390aa815b09dc02c832d0e4901de18b8607023a068c002817f0c66174403b824704b202b411d81270bba4b3c42190c70fc201c412186030162379c31593c2824f049c0d140ad8ba201dc05692f1060101de2e8817f00ee02b41809365250102b60a68735012d01de2e880771bce192c31593c302c501de03b8d87008901de8ef8d9a80b301642e88077041604bc0568131029a05aa098c17f00ee082c098805882d7248c4cb87350c56025c0b1c759008902b60bf8077041601640568131849e03ca056c12f03460164327817f00ee082c0df811d000a03cc056807106c6007c0a78244825f05fc03b820b00b2073409780f280ef01640bf807703b603ca03bc0590ba200140bf80770262193c28881288263001409480b982fe180c111834680ef02e4317805980b2082c13b405982fe05ac9b2819d00b201dc0e6862080ef1c94002817f02d60674349812900b206fc1338071023a068c002817f06c6007c0a7863d048a4144809817b0016122c177833280b306ec0bf816b033a1a4c0388441037e04740d1800502c603c421180c3039a1c941b1801f0f7a053c31e8831048a41448098faf20ee05ec843876f026201dc178833300b2119c3d741cd903e0f020ddc21b02fd06762ea81bb02fd05ae2ea817f02d606741e0871b07320ee41b781bb8e86077a0cec16b071a1c940bd801785d6005c23b81a282d704740d180b90e4a0d740b5824d048e18ec45a416b81720d740bf8725023a068c0029387033a06ec0fa83851bf205ac82841bb82fe07841cf801506f202ac13182570a32470411182d6833b0d74392811d034600140228009002a151c31d82ad202640f4146826505e20b5445481888303045408f80ed1edd05ae31d836282c703cc0578596828f26ec37d410d8a9205ac3698765218e118c11a85c0810f0a742a4836d010e0afc17d40fd80e200141ef40df800a04a2067c1bb21a50116004813506c200140bf81a3023a1c8406f804501ce051c1e2826b051a03f41ba80cf07fe18cc33e81cd1cba06740e582090706414a06fc721001204d40028181032e04740bf81a3033e01c40e180df0c7a40f4327814d1b82058c1a6913106720cf408688650505037e06f8203055106060d18135000a05fc147827104ea0602138c005032e04d40d1828f023a00240bf820304e20aa2101c36102fe080c42190c7093a067c03881c304fa47f49278286821f070c087427d82fe070c05682a684eb037c138c19f038601c2135c72104d508ce39380f0816305fc390823306f2))) (q (q (ReplayFast.packedGroup 6 0x2ea2067c0cf005e00e4059820101a2033433f8d0a81a300bc03440cf805e02cc2268068816700bc01c8201016500ee7ae80f101e611040af8f7d00ba00ec07a81bc816700bc08080b301e602bc08d40b3805e02ca064c039005e00c405d408d811a06540eb8f7c811b3dec0d79044806300bc078934d005e07cc03480c9019a00c40ca81af1f0e189c23481f31f0e11747b485f903b100c606680f103e601a4067905f1efe00c47fe874304c24f54806822d011900c601882390b320ba43cf877f04b640343d188150532081c2df40cf83e601a42e381d7089a3e54079806904ce076468580c50bbe17e49da932901523dac02b93d503621a2c06081ea819b03340ca81d71edd03367b681af2035032601780c9019a03c410e8100819300bc0f981d90bee0902034c23f00d203240e7821680d303242fb806902e207da064c0c920da17dc7c2806902e103260c78f84810707cc133808301ba0882062c0c503ae06bc8314079805200e4310807919a1030e2ea810081833dbc7c982391ec9023633c879e805300a409e400b8f1a067c0054017802e02cc0f386730119024e2fb81d8811b023410a8199012502f6078810100c200e41f8404f8032013c08940bb84020402059c0b3020202ec40083ee817700e405d802983b217dc01440bb81fe01d40bb40b390020762014c16f00523e040ca8f8e8133132c078409383523e82046d081042a03b47ca4089a1a2363a014c1af03ae416200dc0290035019e08c80d680b708dc1de807e809f016c06b4001817602cc1f685f70546015403a80a50072019c01185210126013c700808d0baa137c30d832b273e07440e5837d26e6074c21e82290dee0002027c04f0072024c1e380b300ee008c04c80bb07da17dc1518075014a030488d81ff21960cac3ce80a301b60df426f90bf017a089404489a2818300e404983bd014a075432440b3817617dc01c80b30c3e0cac06040b3807200f4052809b016503069ac8164817700e405d803d084e04da05dc04f0072026c27085f501764e7c213861e8177029401c804f0136138c0a081570436035a053c1dd1449025e02781d904ce207203ac03900ce008c00f80c3018e20040ec80750182025a03ac03900ce007c0638055018620040ec84270ba204fc12f80750c9e08c428f809b013202940b280c9027600e40278269014e00fc07c824f0176082c71593c9223503260798012818f00e409e40c38072059c0b0814102761794033801f014a04f42e882310c9e200430d86190186109c196820909be268c19c874b01962894506847702b1025e027803900ee055c04e82cf027a030c04b864e81874b9c196807e812f00e40ab809d059e44ec02a80a5004a20148ff86bf012e20b406b4097865e048409e85d1040e025c01080f101ad03060ae809b0656055c02784e307da136c11989c481730b0c65d40b181620b32059c3c90c9102c60cf81e2800705cc00140ad845e000a048c091000502ae07b8002800f001c00140a58d5e000a051c0e3000502769de800281370a6c00140998316000a049d1b90005023e28780028117179c0014083811e000a03fc4d1000501de9c9800280e316dc001406f84e6000a035c25d000501a6492800280cf4f140014063a75e000a02fd1bb0005016e93c800280b34af40014055a396000a027c56d0005012e2c18002808b141c00140398a02000a019c54b000500be2858002805315bc00140278ae2000a012c7190005008e2c78002803f1534001401b8746092200ac01503ae073c7d34015a0de063c7c5401384a62892007c11303f1002e02d8022801304cc50640058a0a000e002817f0a2200140bf92d10c9e0e34004811d00b2193c0048003023a068c39280ea8013001400490c1022e0e6406382dc801300140bf93a70182193c1c6823d023a194c1d990ab0e360e643d38276800b01c400283a1001e0304001811d034605fc00481b500160c8c01b82ad029e06fc02a400b816600140cb80390712047406081b503460024033829d02d20ab401c8005032e047406081b5034600243de88310ede05fc0d0847706ba002c0dc82f8801700e4033829d023a03040da81a300121ef441b87ab06da05fc001855d04ee0cb4005821303de06fc40881a507660424163400f81fa04d2005c8190007005400185f903b2004c00a80030bf2007c8a893bf0646002c0fe87870036003c0a8400b802a007c001832303e2002c06083a705ca00941c6864f202e3dd459d831b0e810096002817f01e603c401081bc80170ab4060800a803f000c0d18027004a007c0bf402780061c94046811d041a3de40188b3b0e7a444c89e90210b9e07b40348441045a064200bc1150302047c80d401582fe03cc01480030bf201bc01e861902fe005400b871b0732430410387a7004e36bc13480f0804f05fc3c783b30116048c038811d000a05fc07880c30012434c0138831041e1dbc04c8193071200e2014c0030bf201bc01e8619002a05fc00b871b07321e9c10390c102be0594082850901e60ecc0458009004f01c408e816d019d005e0bf801500063f542c380f0802b000c08e81a3000a05fc02286d7002a01bc01e8207040a009c02f81ef002e012c392803325263d9c7ed8ffb1ffe055407a80fb1f9a00bc405873d0eb60e14157809b05be042c01481b50936) (ReplayFast.packedGroup 5 0x22002c007144200640108998800704f40038011004a000c1c983230d82086c0b3801922a200742fc81d9000a05e4090400380220094003802d065a086c0b28003002e003c1ce800c802f086c0f980171449000e003832d04360094037801f006a07640f985f90006052408990891f6206dc84b4035865a059c0b280fb000e086c00c800502f200349918120805b00442138620804b001c01686cb0a6600947ea9248805b17d400383232606059c0b283c106e20c24012803500da186a008c093005a004201ad151008500b60038019005702b407840118bee001c008868502c900460498007052a0cb400880710bee0ca400381611bea4482003c0c7000e00e404d8096800f01540638091007208dc01680a3046603c4047807506520cb419181c125e622ac45e809d000e051401580a1010a429481c900f030a3eaa016c0910025008650b84c30042022c7ea802c804334c43818d2b1a5e02d42a4836d1646008462a803518fe395c01b8bc9034e307a01ac3910a92071c043860b1086043418b812b1791008669580b5164634c426191510652276c3658c7f01ce052435d80d507fd003601780a3001a0144013839700ee0ee41b8800f80de003a006c02f00d6059c07d815500ca0032008cc11228a0ca4044400781e200ec040800701ca00440108035102e4b4401e8041008e057c090804502c9011e196803c80830c9c9c3403d800e00ec04080e900c21884006c02f084d001e01d8371000e0e54006821f148600f402092f1189d010610f839513b64bc4294403da646003400383950076087c52185f3007a01f40a9917b254e0c846ec869700de43ea01dc3710f4a001c884821f01c20944164880704c208241e886470be618a4012866480633b0c0804015805e00e402b80990062005401d8621009207cc0ec803d0b5217e4079808d018a036402082ef192a184c12040419ed206bc8064031802a00bc02b8621035a00f40a1813901b203cc0788041122d00560178039002a00b631080ba802b00bc01c832b01760114017801503b220040184015808e0cb401c80ab0cde0c8c0178621005a0052023c0f3015e00bc01c8047023602ea02bc02f0179011e017806902ba0d3401c82010202033433f80788077011401c802f032a075c0598201019e39c422d9329093e02a401d815b01e20334064899506520cac2ad85a7020602c4060403b8166033c22d80a9013e4ca40178039008a08040eb819500d2040406680c91efa07cc33f83ad1f2a00ec05b80c08077189c7be83ad0b8e04040619325040a3dac0d885eb04ca386414b80470f42136c375803b0d121a9c02b40c18182)) (q (ReplayFast.packedGroup 3 0x40048489073201e3f4c02685cf00f5002e329800b000e000c006819f00a6296c84890731fa6128c05c828f207100360038b27012a424483984a31fa50026003802b005100160138004800f001c01780390006002438e800f001a03c401881f304ce006c28a9230801b00bc00480030e3a046400681f304ce145406b400f8006001c01780090e3a012c1cf824900610026004802f0006020c006c1010013001c0178ec2800f000c0048039002a013c01780070126099c0624009a3fe00540024007820200bc01c822700b20804002c0670007001c00f80630012000c01780a70009002600a8002800f000c00a8003005e) (q (ReplayFast.packedGroup 2 0xe0028001800e04f40038003000200cc02f40018012001c01480f30016058401f82190466008c078821b0006016c0488075013a01fc2138001017e1b14379806101d201cc197400b800e00a411980f1043603cc001826901a6017400488ed012201d409d80a50002051406587430ca6002c3ed81e51f56) (ReplayFast.packedGroup 0 0x2004c001800700ed)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29880 : (runProg 6 (evenMask 217) (s29880,get4 s29880 0) p29880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h40 h60 h68 h76 h80 h88 h98 h103 h104 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,Z7558,(R u1 Z3 1)⟩,⟨Z988,(R (R Z4860 u8 8) u103 103),Z988,Z988⟩,⟨Z1822,(R Z5534 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6154,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4155,Z7778,(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),Z5132,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2042 40),(R (R Z5685 u103 103) u126 126),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2858,Z6422,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z452 65),Z4520,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R Z5239 u103 103),Z1394,Z1394⟩,⟨(R u76 Z2275 76),(R (R Z5804 u60 60) u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3263,Z6582,Z3263,Z3263⟩⟩,⟨⟨Z696,(R (R (R Z4722 u60 60) u124 124) u126 126),Z696,Z696⟩,⟨(R u29 Z1555 29),(R (R (R (R Z5412 u20 20) u60 60) u120 120) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u40 (R u16 Z2455 16) 40),(R Z5968 u68 68),(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,⟨Z3493,(R (R Z6841 u68 68) u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R (R Z7651 u88 88) u98 98),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,(R (R Z5564 u103 103) u126 126),Z1838,Z1838⟩,⟨(R (R Z2679 u120 120) u124 124),Z6218,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z281,(R Z4190 u20 20),Z7836,Z281⟩,⟨(R u93 Z1281 93),Z5159,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,(R (R Z5714 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2965,(R (R Z6454 u88 88) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z510,Z4551,Z510,Z510⟩,⟨Z1444,(R Z5283 u126 126),Z1444,Z1444⟩,⟨(R u109 Z2317 109),(R (R Z5826 u103 103) u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3314 u120 120) u126 126),Z6654,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4767 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1593 93),(R Z5456 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),(R Z6004 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3546,(R Z6865 u68 68),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R Z7684 u88 88),(R u65 Z67 65)⟩,⟨Z1116,(R Z5077 u20 20),Z1116,Z1116⟩,⟨Z1924,(R (R Z5585 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2754,Z6278,Z2754,Z2754⟩⟩,⟨⟨Z299,(R (R Z4284 u20 20) u103 103),Z299,Z299⟩,⟨Z1327,Z5177,Z1327,Z1327⟩,⟨(R Z2188 u98 98),Z5737,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3038,(R Z6492 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z545 76),(R Z4614 u126 126),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1488 93),(R (R Z5323 u20 20) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),(R (R Z5848 u120 120) u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3355,Z6683,Z3355,Z3355⟩⟩,⟨⟨Z900,(R (R (R Z4791 u8 8) u20 20) u103 103),Z900,Z900⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5481 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6038,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3615,(R Z7117 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4019 u8 8) u103 103),(R Z7738 u98 98),(R u65 Z127 65)⟩,⟨Z1153,Z5103,Z1153,Z1153⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R (R Z5647 u60 60) u120 120) u124 124),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2828,Z6382,Z2828,Z2828⟩⟩,⟨⟨(R Z348 u103 103),(R Z4406 u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1358,(R (R Z5200 u20 20) u103 103),Z1358,Z1358⟩,⟨Z2236,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2236,Z2236⟩,⟨Z3180,(R Z6544 u98 98),Z3180,Z3180⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R Z4663 u60 60) u124 124),(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R u29 Z1504 29),(R Z5383 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2393 45),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3427,(R (R Z6794 u68 68) u88 88),Z3427,Z3427⟩⟩,⟨⟨Z936,(R Z4827 u8 8),Z936,Z936⟩,⟨Z1765,Z5502,Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6092,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3690,Z7390,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3794,(R Z7573 u88 88),(R u1 Z11 1)⟩,⟨Z1030,(R Z4869 u8 8),Z1030,Z1030⟩,⟨Z1826,(R Z5547 u120 120),Z1826,Z1826⟩,⟨(R Z2649 u60 60),Z6168,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z244,Z4163,Z7792,Z244⟩,⟨Z1203,Z5137,Z1203,Z1203⟩,⟨(R u40 (R Z2053 u8 8) 40),(R (R Z5695 u60 60) u124 124),(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨Z2893,Z6430,Z2893,Z2893⟩⟩,⟨⟨Z478,Z4527,Z478,Z478⟩,⟨Z1406,(R Z5245 u126 126),Z1406,Z1406⟩,⟨(R u76 Z2283 76),Z5810,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3268,Z6590,Z3268,Z3268⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4727 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z5416 u20 20) u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z5980 u68 68),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3500,(R (R Z6845 u68 68) u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R Z7656 u88 88),(R u65 Z34 65)⟩,⟨(R u93 Z1088 93),(R (R Z4900 u8 8) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R Z5570 u126 126),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R u113 Z2708 113),Z6240,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z286,(R Z4222 u103 103),Z7846,Z286⟩,⟨(R u93 Z1293 93),(R Z5163 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2155,(R Z5721 u120 120),Z2155,Z2155⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6466 u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z528,Z4568,Z528,Z528⟩,⟨(R u76 Z1451 76),(R Z5299 u120 120),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2321 109),(R Z5831 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,Z6662,Z3318,Z3318⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R Z4773 u8 8),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u16 Z1618 16),(R (R Z5461 u60 60) u124 124),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2511 113),(R Z6012 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3563,(R Z6873 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,Z7718,(R u1 Z89 1)⟩,⟨Z1120,(R Z5083 u20 20),Z1120,Z1120⟩,⟨Z1934,Z5602,Z1934,Z1934⟩,⟨(R (R Z2781 u120 120) u126 126),Z6350,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z321 u8 8),Z4314,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1335,(R (R Z5184 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2198,(R Z5743 u120 120),Z2198,Z2198⟩,⟨(R Z3047 u124 124),Z6500,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z550,(R Z4627 u103 103),Z550,Z550⟩,⟨(R u93 Z1492 93),(R Z5342 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),(R Z5852 u126 126),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3365,Z6692,Z3365,Z3365⟩⟩,⟨⟨(R Z907 u20 20),(R Z4804 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6058,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,Z7168,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4034 u8 8) u120 120),(R Z7749 u98 98),(R Z139 u68 68)⟩,⟨Z1160,(R Z5107 u103 103),Z1160,Z1160⟩,⟨(R u40 Z1983 40),Z5654,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6390,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4444,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1363,Z5208,Z1363,Z1363⟩,⟨Z2240,(R (R Z5780 u60 60) u124 124),Z2240,Z2240⟩,⟨Z3211,(R Z6552 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z618,(R (R Z4683 u60 60) u124 124),Z618,Z618⟩,⟨(R u29 Z1508 29),(R (R Z5390 u20 20) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2397 45),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3455,(R (R Z6808 u68 68) u98 98),Z3455,Z3455⟩⟩,⟨⟨(R Z959 u20 20),(R Z4838 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1789,Z5516,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6114,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3718,(R (R Z7502 u88 88) u98 98),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,Z7625,(R u65 Z20 65)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z4875 u8 8),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u40 Z1830 40),(R Z5555 u120 120),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6186 u88 88),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z267,(R Z4175 u120 120),Z7824,Z267⟩,⟨(R (R Z1222 u8 8) u20 20),Z5143,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2110 109),(R Z5700 u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),Z6438,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4538 u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1410,Z5263,Z1410,Z1410⟩,⟨(R u45 Z2299 45),(R Z5816 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3278,Z6598,Z3278,Z3278⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4752 u8 8) u20 20),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1569 29),Z5434,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z5984 u68 68) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3527,(R Z6850 u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R Z7673 u88 88),(R u1 Z38 1)⟩,⟨Z1098,(R Z5057 u20 20),Z1098,Z1098⟩,⟨Z1871,Z5576,Z1871,Z1871⟩,⟨Z2731,(R Z6248 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z290,Z4236,Z290,Z290⟩,⟨Z1309,(R (R Z5168 u103 103) u120 120),Z1309,Z1309⟩,⟨Z2159,(R Z5727 u103 103),Z2159,Z2159⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z6474 u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z534 u12 12),Z4588,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1470 29),Z5306,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,Z6672,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4779 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1625 16),(R (R Z5470 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2515 113),(R Z6020 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3586,(R Z6879 u68 68),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3982 u8 8),Z7726,(R u1 Z99 1)⟩,⟨(R Z1142 u88 88),(R Z5094 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1940 40),(R (R Z5614 u60 60) u124 124),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2785 u126 126),Z6358,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z328,(R Z4354 u120 120),Z328,Z328⟩,⟨Z1348,(R (R Z5188 u120 120) u126 126),Z1348,Z1348⟩,⟨Z2209,(R (R (R Z5747 u60 60) u120 120) u124 124),Z2209,Z2209⟩,⟨Z3051,Z6514,Z3051,Z3051⟩⟩,⟨⟨Z557,(R (R (R Z4639 u60 60) u103 103) u124 124),Z557,Z557⟩,⟨(R u93 Z1496 93),(R Z5364 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R (R Z5858 u120 120) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3375,Z6701,Z3375,Z3375⟩⟩,⟨⟨Z923,(R (R (R Z4810 u8 8) u60 60) u124 124),Z923,Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5491 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6068,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,(R Z7237 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4040 u8 8) u60 60) u124 124),(R Z7758 u98 98),(R (R Z165 u12 12) u20 20)⟩,⟨Z1172,Z5114,Z1172,Z1172⟩,⟨Z1996,(R (R Z5660 u60 60) u124 124),Z1996,Z1996⟩,⟨(R u40 Z2843 40),(R Z6402 u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R Z4460 u60 60) u124 124),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1370,Z5217,Z1370,Z1370⟩,⟨Z2244,(R (R Z5787 u60 60) u124 124),Z2244,Z2244⟩,⟨Z3237,(R Z6560 u98 98),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4700 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5396 u20 20) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),Z5931,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3462,(R (R Z6822 u68 68) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z970,(R (R (R Z4846 u8 8) u60 60) u124 124),Z970,Z970⟩,⟨(R Z1813 u103 103),(R Z5524 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z6126,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3732,(R Z7507 u88 88),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3821,(R Z7642 u88 88),(R u65 Z24 65)⟩,⟨(R u29 Z1050 29),(R (R (R Z4881 u8 8) u103 103) u126 126),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1834,(R Z5560 u103 103),Z1834,Z1834⟩,⟨(R (R Z2675 u120 120) u124 124),Z6198,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4179 u60 60) u124 124),Z7829,(R Z273 u8 8)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5147,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2133,(R (R (R Z5705 u60 60) u124 124) u126 126),Z2133,Z2133⟩,⟨(R u113 Z2939 113),Z6446,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4543 u60 60) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1414,(R Z5277 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R Z5822 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3300,Z6634,Z3300,Z3300⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4760 u8 8) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1583 93),Z5448,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2494 49),(R (R Z5992 u68 68) u98 98),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3538,(R Z6854 u68 68),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R Z7679 u88 88),(R u1 Z43 1)⟩,⟨Z1108,(R Z5069 u120 120),Z1108,Z1108⟩,⟨(R u109 Z1905 109),Z5580,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2745,Z6258,Z2745,Z2745⟩⟩,⟨⟨Z294,(R (R Z4244 u60 60) u124 124),Z294,Z294⟩,⟨Z1316,Z5173,Z1316,Z1316⟩,⟨(R Z2184 u98 98),(R Z5731 u103 103),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3017,(R Z6482 u88 88),Z3017,Z3017⟩⟩,⟨⟨(R u76 Z541 76),(R Z4606 u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1484 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),(R Z5843 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,Z6678,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4784 u8 8) u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5476,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R Z6028 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,Z7030,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4006 u8 8),(R Z7734 u98 98),(R u1 Z103 1)⟩,⟨(R Z1147 u88 88),(R Z5098 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5640 u60 60) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2796,Z6368,Z2796,Z2796⟩⟩,⟨⟨Z334,(R Z4362 u126 126),Z334,Z334⟩,⟨Z1354,(R Z5193 u20 20),Z1354,Z1354⟩,⟨Z2223,(R Z5752 u126 126),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6532,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4648 u103 103),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1500,(R Z5375 u20 20),Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R Z5862 u126 126),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3408,Z6708,Z3408,Z3408⟩⟩,⟨⟨Z931,(R Z4817 u8 8),Z931,Z931⟩,⟨Z1734,(R Z5497 u126 126),Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z6082,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3651,(R Z7308 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4135,(R Z7764 u98 98),(R u1 Z195 1)⟩,⟨Z1192,(R (R Z5124 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u40 Z2035 40),Z5674,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u40 Z2850 40),(R Z6410 u98 98),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z429,(R Z4500 u120 120),Z429,Z429⟩,⟨Z1382,(R Z5227 u103 103),Z1382,Z1382⟩,⟨Z2269,(R (R Z5794 u103 103) u126 126),Z2269,Z2269⟩,⟨Z3258,(R Z6568 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z671,(R (R Z4714 u120 120) u126 126),Z671,Z671⟩,⟨(R u93 Z1534 93),(R (R Z5408 u20 20) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R Z5958 u68 68),Z2435,Z2435⟩,⟨Z3471,(R (R Z6828 u68 68) u88 88),Z3471,Z3471⟩⟩,⟨⟨Z982,(R Z4854 u8 8),Z982,Z982⟩,⟨Z1818,(R (R Z5529 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6142,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3741,(R Z7511 u88 88),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,Z7559,(R u1 Z4 1)⟩,⟨Z1017,(R (R Z4864 u8 8) u120 120),Z1017,Z1017⟩,⟨(R u40 Z1823 40),Z5537,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2616 113),Z6156,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4156,Z7781,(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),Z5133,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2044 40),(R Z5689 u120 120),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u40 Z2859 40),Z6424,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z455,(R Z4522 u103 103),Z455,Z455⟩,⟨Z1395,Z5242,Z1395,Z1395⟩,⟨(R u76 Z2277 76),(R Z5807 u120 120),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3264,Z6584,Z3264,Z3264⟩⟩,⟨⟨Z714,(R (R (R Z4723 u60 60) u124 124) u126 126),Z714,Z714⟩,⟨(R u29 Z1556 29),(R (R (R Z5413 u20 20) u120 120) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2467,(R Z5974 u68 68),Z2467,Z2467⟩,⟨Z3495,(R (R Z6842 u68 68) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R Z7653 u88 88),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R Z5565 u103 103),Z1852,Z1852⟩,⟨(R (R Z2680 u120 120) u124 124),Z6230,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z282,(R Z4192 u20 20),Z7839,Z282⟩,⟨(R u93 Z1286 93),Z5160,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,(R Z5717 u103 103),Z2151,Z2151⟩,⟨Z2966,(R (R Z6456 u88 88) u98 98),Z2966,Z2966⟩⟩,⟨⟨Z512,Z4553,Z512,Z512⟩,⟨(R u76 Z1445 76),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2318 109),(R Z5827 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3315 u120 120) u124 124),Z6656,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4768 u8 8) u20 20),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1594 93),Z5457,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),(R Z6006 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3547,(R Z6868 u68 68),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R Z7686 u88 88),(R u65 Z69 65)⟩,⟨Z1117,(R Z5078 u20 20),Z1117,Z1117⟩,⟨(R u40 Z1925 40),Z5587,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2755,Z6280,Z2755,Z2755⟩⟩,⟨⟨Z300,(R Z4294 u20 20),Z300,Z300⟩,⟨Z1329,(R Z5179 u120 120),Z1329,Z1329⟩,⟨Z2189,Z5738,Z2189,Z2189⟩,⟨Z3042,(R Z6494 u98 98),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z546 76),(R Z4615 u126 126),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1489 93),(R (R Z5325 u20 20) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R Z5849 u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3357,Z6684,Z3357,Z3357⟩⟩,⟨⟨Z901,(R (R (R Z4795 u8 8) u20 20) u120 120),Z901,Z901⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5482 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6046,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3619,Z7124,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4020 u8 8) u103 103),(R Z7739 u98 98),(R u65 Z128 65)⟩,⟨Z1154,Z5104,Z1154,Z1154⟩,⟨(R u40 Z1978 40),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2831,Z6384,Z2831,Z2831⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4410 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1359,(R Z5203 u20 20),Z1359,Z1359⟩,⟨Z2237,(R Z5767 u103 103),Z2237,Z2237⟩,⟨Z3181,(R Z6546 u98 98),Z3181,Z3181⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R (R Z4664 u60 60) u124 124),(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨(R u29 Z1505 29),(R (R (R Z5387 u20 20) u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),(R (R Z5867 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3451,(R (R Z6796 u68 68) u98 98),Z3451,Z3451⟩⟩,⟨⟨Z953,(R (R Z4830 u8 8) u103 103),Z953,Z953⟩,⟨Z1770,(R (R (R Z5503 u60 60) u120 120) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2577 49),Z6094,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3691,Z7391,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R Z7577 u88 88),(R u1 Z12 1)⟩,⟨(R (R Z1036 u68 68) u88 88),(R (R Z4872 u8 8) u120 120),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1827,(R (R Z5548 u60 60) u124 124),Z1827,Z1827⟩,⟨(R (R Z2650 u20 20) u60 60),Z6178,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z247,Z4164,Z7793,Z247⟩,⟨Z1205,Z5139,Z1205,Z1205⟩,⟨(R u40 (R Z2055 u8 8) 40),(R Z5696 u126 126),(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨(R u49 Z2895 49),Z6432,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z483 u12 12),Z4528,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1407,Z5246,Z1407,Z1407⟩,⟨(R u76 Z2286 76),(R (R (R Z5811 u60 60) u120 120) u124 124),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3272,Z6592,Z3272,Z3272⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4728 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1566 29),Z5422,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2484 u80 80),(R (R Z5981 u68 68) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3501,(R (R Z6846 u68 68) u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7659 u88 88),Z35⟩,⟨Z1091,(R (R (R (R Z4901 u8 8) u60 60) u124 124) u126 126),Z1091,Z1091⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z5573 u120 120),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u113 Z2714 113),Z6242,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z287,(R Z4224 u103 103),Z7847,Z287⟩,⟨(R u93 Z1299 93),(R Z5165 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,(R (R Z5722 u60 60) u124 124),Z2156,Z2156⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6468 u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z529,(R (R Z4578 u60 60) u124 124),Z529,Z529⟩,⟨(R u76 Z1453 76),(R (R Z5300 u60 60) u124 124),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2322 109),(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,Z6664,Z3319,Z3319⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R Z4775 u8 8),(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u16 Z1620 16),(R Z5462 u126 126),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2512 113),(R Z6014 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3566,(R Z6875 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,Z7719,(R u1 Z90 1)⟩,⟨Z1121,(R (R (R Z5085 u20 20) u60 60) u124 124),Z1121,Z1121⟩,⟨(R u40 Z1935 40),Z5603,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6352,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z323 u8 8),Z4326,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1341,(R Z5185 u126 126),Z1341,Z1341⟩,⟨Z2199,(R (R Z5744 u60 60) u124 124),Z2199,Z2199⟩,⟨(R Z3048 u124 124),Z6506,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z551,(R Z4630 u103 103),Z551,Z551⟩,⟨(R u93 Z1493 93),(R Z5343 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3368,Z6694,Z3368,Z3368⟩⟩,⟨⟨Z920,(R (R Z4805 u8 8) u103 103),Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5486 u103 103) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6062 u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,(R Z7203 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4035 u8 8) u120 120),(R Z7750 u98 98),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1165,Z5109,Z1165,Z1165⟩,⟨(R u40 Z1984 40),(R Z5655 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6394,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R Z4456 u120 120),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1366,Z5209,Z1366,Z1366⟩,⟨Z2241,(R (R (R Z5783 u60 60) u120 120) u124 124),Z2241,Z2241⟩,⟨Z3232,(R Z6554 u98 98),Z3232,Z3232⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4684 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1509 29),(R (R Z5392 u20 20) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2398 45),(R (R Z5871 u120 120) u126 126),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3456,(R Z6809 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R Z960 u20 20),(R Z4840 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1799,(R (R Z5518 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2588 49),Z6118,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3719,(R Z7503 u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,Z7626,(R u65 Z21 65)⟩,⟨(R (R Z1041 u68 68) u88 88),(R (R Z4876 u8 8) u103 103),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u40 Z1831 40),(R (R Z5556 u60 60) u124 124),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6190,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4176 u120 120),Z7825,(R Z269 u8 8)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5144 u120 120),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2116 109),Z5701,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2928 113),Z6440,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z492,(R Z4539 u120 120),Z492,Z492⟩,⟨Z1411,(R Z5264 u120 120),Z1411,Z1411⟩,⟨(R u45 Z2301 45),(R (R Z5819 u103 103) u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3279,Z6600,Z3279,Z3279⟩⟩,⟨⟨Z750,(R Z4756 u8 8),Z750,Z750⟩,⟨(R u93 Z1580 93),Z5438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),(R Z5986 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3528,(R Z6851 u68 68),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R Z7674 u88 88),(R u1 Z39 1)⟩,⟨Z1101,Z5058,Z1101,Z1101⟩,⟨(R u45 Z1873 45),(R Z5577 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,Z6252,Z2734,Z2734⟩⟩,⟨⟨Z291,(R Z4240 u120 120),Z291,Z291⟩,⟨Z1310,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1310,Z1310⟩,⟨Z2161,(R (R Z5728 u103 103) u120 120),Z2161,Z2161⟩,⟨Z2999,(R Z6476 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z536 u12 12),(R Z4591 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1474 29),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),(R (R Z5837 u103 103) u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,Z6674,Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4780 u8 8) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1626 16),(R Z5471 u126 126),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2516 113),(R Z6022 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3589,(R Z6880 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3984 u8 8),Z7729,(R u1 Z100 1)⟩,⟨(R Z1143 u88 88),Z5095,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,(R (R Z5622 u60 60) u124 124),Z1943,Z1943⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6362 u98 98),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z329,(R Z4355 u120 120),Z329,Z329⟩,⟨Z1349,(R Z5189 u120 120),Z1349,Z1349⟩,⟨Z2210,(R (R Z5748 u120 120) u126 126),Z2210,Z2210⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6518,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z558,(R (R (R Z4640 u60 60) u103 103) u124 124),Z558,Z558⟩,⟨(R u93 Z1497 93),(R Z5368 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),(R Z5859 u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3382,Z6702,Z3382,Z3382⟩⟩,⟨⟨Z924,(R (R Z4811 u8 8) u126 126),Z924,Z924⟩,⟨Z1729,Z5494,Z1729,Z1729⟩,⟨(R u113 Z2550 113),Z6074,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3642,Z7284,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4124,(R Z7760 u98 98),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1187,Z5118,Z1187,Z1187⟩,⟨(R u40 Z2031 40),Z5662,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2844,(R Z6404 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),Z4472,(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1374,(R Z5218 u120 120),Z1374,Z1374⟩,⟨Z2253,(R Z5791 u103 103),Z2253,Z2253⟩,⟨Z3242,(R Z6562 u98 98),Z3242,Z3242⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4710 u60 60) u120 120) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),(R (R (R Z5400 u20 20) u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),Z5939,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3465,(R (R Z6823 u68 68) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z972,(R Z4850 u8 8),Z972,Z972⟩,⟨(R Z1814 u103 103),Z5526,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6130 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3733,(R Z7508 u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R (R Z7643 u88 88) u98 98),(R u65 Z25 65)⟩,⟨(R u29 Z1051 29),(R (R Z4882 u8 8) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u40 Z1835 40),(R Z5561 u103 103),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6210,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z275,(R (R Z4180 u60 60) u124 124),Z7830,Z275⟩,⟨Z1254,Z5148,Z1254,Z1254⟩,⟨Z2136,(R (R Z5706 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2942,Z6448,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4544 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5280,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2314 109),(R Z5823 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z6638,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4763 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),Z5449,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),(R Z5994 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3540,(R Z6855 u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R Z7680 u88 88),(R u1 Z44 1)⟩,⟨Z1109,(R (R Z5070 u60 60) u124 124),Z1109,Z1109⟩,⟨(R u109 Z1906 109),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,Z6270,Z2748,Z2748⟩⟩,⟨⟨Z295,(R Z4265 u20 20),Z295,Z295⟩,⟨Z1321,(R Z5174 u120 120),Z1321,Z1321⟩,⟨Z2185,(R Z5734 u120 120),Z2185,Z2185⟩,⟨Z3018,(R Z6484 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z542 76),(R Z4608 u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1485 93),(R Z5313 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,Z6680,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4785 u8 8) u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),(R (R Z5478 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2521 113),Z6030,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3596,Z7033,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4013 u8 8),(R Z7735 u98 98),(R u1 Z104 1)⟩,⟨Z1148,(R (R Z5099 u60 60) u124 124),Z1148,Z1148⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5644 u60 60) u124 124),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2797,Z6374,Z2797,Z2797⟩⟩,⟨⟨Z340,(R Z4364 u126 126),Z340,Z340⟩,⟨Z1355,(R Z5194 u20 20),Z1355,Z1355⟩,⟨Z2224,(R Z5757 u120 120),Z2224,Z2224⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6534 u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4659 u120 120),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1501 29),(R (R Z5378 u20 20) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2384 45),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3413,Z6712,Z3413,Z3413⟩⟩,⟨⟨Z932,(R (R Z4818 u8 8) u103 103),Z932,Z932⟩,⟨Z1735,(R Z5499 u120 120),Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z6084,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3671,Z7319,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4139,(R Z7765 u98 98),(R u1 Z200 1)⟩,⟨Z1193,Z5129,Z1193,Z1193⟩,⟨(R u40 Z2036 40),(R (R Z5677 u60 60) u124 124),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u40 Z2852 40),(R Z6412 u98 98),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4502 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z5230,Z1383,Z1383⟩,⟨Z2270,(R Z5798 u120 120),Z2270,Z2270⟩,⟨Z3259,Z6576,Z3259,Z3259⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4715 u120 120) u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1552 u126 126),(R (R (R Z5409 u20 20) u60 60) u124 124),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u40 (R u16 Z2450 16) 40),(R Z5960 u68 68),(R u40 (R u16 Z2450 16) 40),(R u40 (R u16 Z2450 16) 40)⟩,⟨Z3488,(R (R Z6829 u68 68) u98 98),Z3488,Z3488⟩⟩,⟨⟨Z984,(R (R (R Z4856 u8 8) u60 60) u124 124),Z984,Z984⟩,⟨(R u40 Z1819 40),(R Z5530 u126 126),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2612 113),Z6146,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3756,Z7521,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,Z7560,(R u1 Z8 1)⟩,⟨Z1019,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1019,Z1019⟩,⟨(R u40 Z1824 40),(R (R Z5539 u60 60) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2617 113),Z6158,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4159 u103 103),Z7789,(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R (R Z5135 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2047 40),(R (R Z5690 u60 60) u124 124),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u40 Z2860 40),Z6426,(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨Z459,(R Z4523 u103 103),Z459,Z459⟩,⟨Z1396,(R Z5243 u120 120),Z1396,Z1396⟩,⟨Z2279,(R (R Z5808 u60 60) u124 124),Z2279,Z2279⟩,⟨Z3266,Z6586,Z3266,Z3266⟩⟩,⟨⟨Z715,(R (R (R Z4724 u60 60) u124 124) u126 126),Z715,Z715⟩,⟨(R u29 Z1557 29),(R (R Z5414 u20 20) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2473,(R Z5976 u68 68),Z2473,Z2473⟩,⟨Z3496,(R (R Z6843 u68 68) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3847,(R Z7654 u88 88),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),(R (R (R (R Z4898 u8 8) u60 60) u120 120) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5567,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2681,Z6232,Z2681,Z2681⟩⟩,⟨⟨Z284,Z4212,Z7843,Z284⟩,⟨(R u93 Z1287 93),(R Z5161 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z5719,Z2152,Z2152⟩,⟨(R Z2970 u60 60),(R Z6458 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z524,Z4556,Z524,Z524⟩,⟨(R u76 Z1447 76),(R Z5294 u120 120),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2319 109),(R (R Z5828 u103 103) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z6658,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4770 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1595 93),Z5459,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),(R Z6008 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3550,(R Z6869 u68 68),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3883,(R Z7688 u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1118,(R Z5079 u20 20),Z1118,Z1118⟩,⟨Z1930,(R (R Z5595 u60 60) u124 124),Z1930,Z1930⟩,⟨Z2757,Z6288,Z2757,Z2757⟩⟩,⟨⟨Z314,(R (R (R Z4302 u20 20) u60 60) u124 124),Z314,Z314⟩,⟨Z1330,(R (R Z5180 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2191,(R (R Z5740 u60 60) u124 124),Z2191,Z2191⟩,⟨Z3044,(R Z6496 u98 98),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z547 76),(R Z4616 u126 126),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1490 93),(R (R Z5332 u20 20) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),(R (R (R Z5850 u60 60) u124 124) u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3359,Z6688,Z3359,Z3359⟩⟩,⟨⟨(R Z904 u20 20),(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5483 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6050,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,Z7144,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4030 u8 8),(R Z7740 u98 98),(R u65 Z129 65)⟩,⟨Z1155,Z5105,Z1155,Z1155⟩,⟨(R u40 Z1980 40),(R (R Z5651 u60 60) u124 124),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6386,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4412 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1360,(R (R Z5204 u20 20) u120 120),Z1360,Z1360⟩,⟨Z2238,(R (R Z5771 u60 60) u124 124),Z2238,Z2238⟩,⟨Z3182,(R Z6548 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),(R Z4667 u126 126),(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5388 u20 20) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),(R Z5868 u126 126),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3452,(R Z6797 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4834 u8 8) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1787,(R (R (R Z5506 u60 60) u124 124) u126 126),Z1787,Z1787⟩,⟨(R u49 Z2578 49),Z6102,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3708,Z7395,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R Z7588 u98 98),(R u1 Z18 1)⟩,⟨(R (R Z1038 u68 68) u88 88),(R (R (R Z4873 u8 8) u60 60) u124 124),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1828,Z5550,Z1828,Z1828⟩,⟨(R Z2651 u20 20),Z6182,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z255,Z4170,Z7794,Z255⟩,⟨Z1210,(R Z5140 u103 103),Z1210,Z1210⟩,⟨(R u40 (R Z2056 u8 8) 40),Z5697,(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨Z2916,Z6434,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z486 76),Z4534,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1408,(R (R Z5255 u60 60) u124 124),Z1408,Z1408⟩,⟨(R Z2289 u124 124),(R (R (R Z5814 u60 60) u124 124) u126 126),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3273,Z6594,Z3273,Z3273⟩⟩,⟨⟨(R Z721 u80 80),(R Z4730 u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),Z5426,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z5982 u68 68) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3505,(R (R Z6847 u68 68) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R Z7667 u88 88),(R u1 Z36 1)⟩,⟨Z1095,(R (R (R Z4902 u8 8) u60 60) u124 124),Z1095,Z1095⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5574 u60 60) u124 124),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2719 113),Z6244,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z288,Z4228,Z7850,Z288⟩,⟨Z1304,(R Z5166 u103 103),Z1304,Z1304⟩,⟨Z2157,(R Z5725 u103 103),Z2157,Z2157⟩,⟨(R Z2996 u124 124),(R Z6470 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z531,(R (R Z4579 u60 60) u124 124),Z531,Z531⟩,⟨(R u76 Z1456 76),(R (R Z5304 u60 60) u124 124),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2323 109),(R (R (R Z5833 u103 103) u120 120) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,Z6666,Z3320,Z3320⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R (R Z4776 u8 8) u103 103),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u16 Z1623 16),Z5463,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2513 113),(R Z6016 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,(R Z6876 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3979 u8 8),Z7723,(R u1 Z91 1)⟩,⟨Z1138,Z5091,Z1138,Z1138⟩,⟨(R u40 Z1936 40),(R (R Z5605 u60 60) u124 124),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2783 u120 120),(R Z6354 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z324 u8 8),Z4334,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1344,Z5186,Z1344,Z1344⟩,⟨Z2204,(R Z5745 u126 126),Z2204,Z2204⟩,⟨(R Z3049 u124 124),Z6510,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z555,(R (R Z4635 u103 103) u120 120),Z555,Z555⟩,⟨(R u93 Z1494 93),(R (R (R Z5349 u20 20) u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),(R Z5855 u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3370,Z6696,Z3370,Z3370⟩⟩,⟨⟨Z921,(R Z4806 u8 8),Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5489,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6064 u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3637,Z7214,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4036 u8 8) u120 120),(R Z7754 u98 98),(R (R Z163 u8 8) u12 12)⟩,⟨Z1167,Z5110,Z1167,Z1167⟩,⟨(R u40 Z1985 40),Z5656,(R u40 Z1985 40),(R u40 Z1985 40)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6396,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z4458 u60 60) u124 124),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1368,Z5211,Z1368,Z1368⟩,⟨Z2242,(R Z5785 u120 120),Z2242,Z2242⟩,⟨Z3234,(R Z6556 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4698 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1510 29),(R (R (R (R Z5394 u20 20) u60 60) u103 103) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3458,(R (R (R Z6819 u68 68) u88 88) u98 98),Z3458,Z3458⟩⟩,⟨⟨Z967,(R (R Z4841 u8 8) u103 103),Z967,Z967⟩,⟨Z1800,Z5521,Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R Z6122 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3722,(R Z7505 u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,Z7630,(R u65 Z22 65)⟩,⟨Z1042,(R (R (R Z4879 u8 8) u103 103) u120 120),Z1042,Z1042⟩,⟨Z1832,(R Z5557 u126 126),Z1832,Z1832⟩,⟨Z2664,(R Z6194 u98 98),Z2664,Z2664⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4177 u60 60) u124 124),Z7826,(R Z270 u8 8)⟩,⟨(R Z1225 u8 8),(R (R Z5145 u60 60) u124 124),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u109 Z2121 109),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),Z6442,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4540 u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1412,(R (R Z5265 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3280,Z6630,Z3280,Z3280⟩⟩,⟨⟨(R Z771 u80 80),(R Z4757 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),(R Z5988 u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3531,(R Z6852 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R Z7675 u88 88),(R u1 Z41 1)⟩,⟨Z1105,Z5064,Z1105,Z1105⟩,⟨(R u45 Z1885 45),(R (R Z5578 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2742,(R Z6254 u98 98),Z2742,Z2742⟩⟩,⟨⟨Z292,(R (R Z4242 u60 60) u124 124),Z292,Z292⟩,⟨Z1311,(R (R Z5170 u103 103) u126 126),Z1311,Z1311⟩,⟨Z2178,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2178,Z2178⟩,⟨Z3012,(R Z6478 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R Z537 u12 12),Z4595,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1477 29),(R (R Z5308 u120 120) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R Z5839 u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,Z6676,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1628,(R Z5473 u103 103),Z1628,Z1628⟩,⟨(R u113 Z2517 113),(R Z6024 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3591,(R Z6947 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3990 u8 8),Z7730,(R u1 Z101 1)⟩,⟨(R Z1144 u88 88),Z5096,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1949,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1949,Z1949⟩,⟨Z2787,(R Z6364 u98 98),Z2787,Z2787⟩⟩,⟨⟨Z331,(R Z4356 u120 120),Z331,Z331⟩,⟨Z1350,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1350,Z1350⟩,⟨Z2211,(R (R (R Z5750 u60 60) u124 124) u126 126),Z2211,Z2211⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6520,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z564,(R (R Z4643 u103 103) u126 126),Z564,Z564⟩,⟨(R u93 Z1498 93),(R (R (R Z5370 u20 20) u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3385,Z6705,Z3385,Z3385⟩⟩,⟨⟨Z926,(R Z4812 u8 8),Z926,Z926⟩,⟨Z1730,(R Z5495 u120 120),Z1730,Z1730⟩,⟨(R u113 Z2552 113),Z6078,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3645,Z7285,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z4126 u20 20),(R Z7761 u98 98),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1190,(R Z5119 u103 103),Z1190,Z1190⟩,⟨(R u40 Z2032 40),Z5666,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u40 Z2846 40),Z6406,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z406,Z4474,Z406,Z406⟩,⟨Z1377,(R (R Z5219 u60 60) u124 124),Z1377,Z1377⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5792 u103 103) u120 120),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3245,(R Z6564 u98 98),Z3245,Z3245⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4711 u60 60) u120 120) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5404 u20 20) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),(R Z5954 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3469,(R (R Z6824 u68 68) u88 88),Z3469,Z3469⟩⟩,⟨⟨Z979,(R (R Z4851 u8 8) u103 103),Z979,Z979⟩,⟨Z1815,Z5527,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6134,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3735,(R Z7509 u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R (R Z7645 u88 88) u98 98),(R u65 Z26 65)⟩,⟨(R u29 Z1056 29),(R (R Z4885 u8 8) u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u40 Z1836 40),(R (R Z5562 u103 103) u120 120),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2677 u120 120),Z6214,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z276,Z4185,Z7833,Z276⟩,⟨(R u29 Z1255 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,Z5708,Z2145,Z2145⟩,⟨Z2946,(R Z6450 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z500 76),(R Z4546 u126 126),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z5281 u120 120),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2315 109),(R (R Z5824 u103 103) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z6644,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z776,(R (R Z4764 u8 8) u120 120),Z776,Z776⟩,⟨(R u93 Z1591 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),(R Z5996 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3543,(R Z6863 u68 68),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R Z7681 u88 88),(R u1 Z45 1)⟩,⟨Z1111,(R Z5073 u20 20),Z1111,Z1111⟩,⟨(R u109 Z1917 109),(R Z5583 u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2749,Z6272,Z2749,Z2749⟩⟩,⟨⟨Z297,(R Z4272 u20 20),Z297,Z297⟩,⟨Z1322,(R (R Z5175 u60 60) u124 124),Z1322,Z1322⟩,⟨(R Z2186 u98 98),(R (R Z5735 u60 60) u124 124),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z3020 u60 60),(R Z6486 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4611 u60 60) u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1486 93),(R Z5318 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z5846,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3352,Z6681,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4788 u8 8) u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),(R Z5479 u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2522,Z6034,Z2522,Z2522⟩,⟨Z3613,(R Z7083 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4015 u8 8),(R Z7736 u98 98),(R u65 Z125 65)⟩,⟨Z1149,(R Z5100 u126 126),Z1149,Z1149⟩,⟨(R Z1974 u104 104),(R Z5645 u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2807,Z6378,Z2807,Z2807⟩⟩,⟨⟨Z343,Z4378,Z343,Z343⟩,⟨Z1356,(R Z5197 u20 20),Z1356,Z1356⟩,⟨Z2225,(R (R Z5758 u60 60) u124 124),Z2225,Z2225⟩,⟨Z3169,(R Z6536 u98 98),Z3169,Z3169⟩⟩,⟨⟨(R u76 Z607 76),(R Z4660 u120 120),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1502 29),(R (R (R Z5379 u20 20) u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),(R (R Z5864 u120 120) u126 126),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3417,(R Z6755 u68 68),Z3417,Z3417⟩⟩,⟨⟨Z933,(R (R Z4822 u8 8) u120 120),Z933,Z933⟩,⟨Z1736,(R (R Z5500 u60 60) u124 124),Z1736,Z1736⟩,⟨(R Z2574 u98 98),Z6086,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3675,(R Z7342 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4147,Z7776,(R u1 Z201 1)⟩,⟨(R Z1195 u88 88),(R Z5130 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2038 40),(R Z5682 u103 103),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2853,Z6414,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4504 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R Z5231 u120 120),Z1389,Z1389⟩,⟨(R u76 Z2272 76),(R (R Z5799 u60 60) u124 124),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3260,Z6578,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4716 u120 120) u126 126),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1553,(R (R Z5410 u20 20) u126 126),Z1553,Z1553⟩,⟨(R u40 Z2452 40),(R Z5962 u68 68),(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3489,(R Z6830 u68 68),Z3489,Z3489⟩⟩,⟨⟨Z985,(R (R Z4857 u8 8) u126 126),Z985,Z985⟩,⟨Z1820,Z5531,Z1820,Z1820⟩,⟨(R u113 Z2613 113),Z6148,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3763,(R Z7522 u98 98),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3793,Z7565,(R u1 Z9 1)⟩,⟨Z1024,(R (R Z4868 u8 8) u103 103),Z1024,Z1024⟩,⟨(R u40 Z1825 40),(R Z5543 u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2628,Z6162,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),(R Z4160 u103 103),Z7790,(R u65 Z233 65)⟩,⟨Z1200,(R Z5136 u126 126),Z1200,Z1200⟩,⟨(R u40 (R Z2052 u8 8) 40),(R Z5694 u120 120),(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨Z2862,Z6428,Z2862,Z2862⟩⟩,⟨⟨Z466,(R Z4524 u103 103),Z466,Z466⟩,⟨Z1402,(R (R Z5244 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u76 Z2281 76),(R Z5809 u126 126),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3267,Z6588,Z3267,Z3267⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4726 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),(R (R (R (R Z5415 u20 20) u60 60) u124 124) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u104 104),(R Z5978 u68 68),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3498,(R (R Z6844 u68 68) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3850,(R Z7655 u88 88),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4899 u8 8) u120 120) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R Z5569 u60 60) u124 124),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨(R u49 Z2682 49),Z6238,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z285,Z4220,Z7844,Z285⟩,⟨(R u93 Z1292 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2154,Z5720,Z2154,Z2154⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6460 u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z525,(R Z4560 u103 103),Z525,Z525⟩,⟨Z1450,(R (R Z5295 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u109 Z2320 109),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,Z6660,Z3317,Z3317⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R Z4772 u8 8),(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨Z1606,(R Z5460 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z6010 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3553,(R Z6872 u68 68),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3884,Z7704,Z88⟩,⟨Z1119,(R (R Z5080 u20 20) u103 103),Z1119,Z1119⟩,⟨Z1931,(R Z5600 u103 103),Z1931,Z1931⟩,⟨Z2770,Z6292,Z2770,Z2770⟩⟩,⟨⟨Z320,(R (R (R Z4304 u20 20) u60 60) u124 124),Z320,Z320⟩,⟨Z1332,Z5182,Z1332,Z1332⟩,⟨Z2197,Z5742,Z2197,Z2197⟩,⟨(R Z3046 u124 124),Z6498,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4619,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1491 93),(R Z5335 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),(R (R Z5851 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3363,Z6690,Z3363,Z3363⟩⟩,⟨⟨(R Z906 u20 20),(R Z4802 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5484 u103 103) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6054 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,Z7165,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4033 u8 8) u120 120),(R Z7748 u98 98),(R u65 Z130 65)⟩,⟨Z1158,Z5106,Z1158,Z1158⟩,⟨(R u40 Z1982 40),Z5653,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R Z2835 u120 120),Z6388,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z351 u103 103),Z4420,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1362,(R (R (R Z5205 u20 20) u60 60) u124 124),Z1362,Z1362⟩,⟨Z2239,(R (R Z5776 u60 60) u124 124),Z2239,Z2239⟩,⟨Z3183,(R Z6550 u98 98),Z3183,Z3183⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R Z4682 u60 60) u124 124),(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨(R u29 Z1507 29),(R Z5389 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2396 45),(R (R (R (R Z5869 u60 60) u120 120) u124 124) u126 126),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3454,(R Z6805 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4835 u8 8) u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1788,(R (R Z5507 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2579 49),Z6106,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3710,(R Z7489 u88 88),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,Z7624,(R u65 Z19 65)⟩,⟨(R Z1039 u68 68),(R (R Z4874 u8 8) u126 126),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u40 Z1829 40),Z5554,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6184,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z256,Z4172,Z7796,Z256⟩,⟨Z1216,Z5141,Z1216,Z1216⟩,⟨(R u45 Z2084 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z6436,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z488 76),Z4536,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1409,Z5259,Z1409,Z1409⟩,⟨(R u45 Z2297 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3274,Z6596,Z3274,Z3274⟩⟩,⟨⟨Z724,(R Z4751 u8 8),Z724,Z724⟩,⟨(R u29 Z1568 29),Z5433,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z5983 u68 68) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3506,(R Z6849 u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R Z7669 u88 88),(R u1 Z37 1)⟩,⟨Z1096,(R (R Z4903 u8 8) u126 126),Z1096,Z1096⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),(R Z5575 u126 126),(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104)⟩,⟨(R u113 Z2720 113),(R Z6246 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z289,Z4234,Z7851,Z289⟩,⟨Z1307,(R Z5167 u103 103),Z1307,Z1307⟩,⟨Z2158,(R Z5726 u103 103),Z2158,Z2158⟩,⟨(R Z2997 u126 126),(R Z6472 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4580 u60 60) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1461 u124 124),(R Z5305 u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2324 109),(R (R (R (R Z5835 u60 60) u103 103) u124 124) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,Z6668,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4777 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1624,Z5464,Z1624,Z1624⟩,⟨(R u113 Z2514 113),(R Z6018 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3585,(R Z6877 u68 68),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3980 u8 8),Z7725,(R u1 Z92 1)⟩,⟨Z1140,Z5093,Z1140,Z1140⟩,⟨(R u40 Z1937 40),Z5608,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6356 u88 88),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z325 u8 8),Z4336,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1347,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1347,Z1347⟩,⟨Z2205,Z5746,Z2205,Z2205⟩,⟨(R Z3050 u124 124),Z6512,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z556,(R (R Z4636 u103 103) u120 120),Z556,Z556⟩,⟨(R u93 Z1495 93),(R (R (R Z5360 u20 20) u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3373,Z6700,Z3373,Z3373⟩⟩,⟨⟨Z922,(R (R Z4809 u8 8) u120 120),Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5490 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6066,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,(R Z7233 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z4038 u8 8) u60 60) u124 124),(R Z7757 u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨Z1169,(R (R Z5112 u60 60) u124 124),Z1169,Z1169⟩,⟨(R u40 Z1987 40),Z5658,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R Z2839 u103 103),Z6400,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z4459 u60 60) u124 124),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1369,Z5213,Z1369,Z1369⟩,⟨Z2243,(R (R (R Z5786 u60 60) u124 124) u126 126),Z2243,Z2243⟩,⟨Z3235,(R Z6558 u98 98),Z3235,Z3235⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4699 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1527 93),(R (R (R Z5395 u20 20) u103 103) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),(R Z5907 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3460,(R (R Z6820 u68 68) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z968,(R (R Z4845 u8 8) u120 120),Z968,Z968⟩,⟨(R Z1812 u103 103),Z5522,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),(R Z6124 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3729,(R Z7506 u88 88),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R Z7638 u88 88),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,(R Z5559 u103 103),Z1833,Z1833⟩,⟨Z2670,(R Z6196 u98 98),Z2670,Z2670⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4178 u60 60) u124 124),Z7828,(R Z271 u8 8)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5146 u126 126),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u109 Z2122 109),(R (R Z5703 u120 120) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),Z6444,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4542 u60 60) u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1413,(R (R Z5274 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2312 45),(R (R Z5821 u103 103) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3284,Z6632,Z3284,Z3284⟩⟩,⟨⟨(R Z772 u80 80),(R Z4759 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5441 u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),(R (R Z5990 u68 68) u98 98),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3536,(R Z6853 u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R Z7678 u88 88),(R u1 Z42 1)⟩,⟨Z1107,Z5068,Z1107,Z1107⟩,⟨(R u45 Z1886 45),(R Z5579 u126 126),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2743,(R Z6256 u98 98),Z2743,Z2743⟩⟩,⟨⟨Z293,(R (R Z4243 u60 60) u124 124),Z293,Z293⟩,⟨Z1315,(R Z5171 u103 103),Z1315,Z1315⟩,⟨(R Z2183 u98 98),(R (R Z5730 u103 103) u126 126),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3016,(R Z6480 u88 88),Z3016,Z3016⟩⟩,⟨⟨(R u76 Z539 76),Z4599,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1483 29),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,(R (R Z5840 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3337,Z6677,Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4783 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,Z5474,Z1639,Z1639⟩,⟨(R u113 Z2518 113),(R Z6026 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3594,Z7029,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3994 u8 8),Z7731,(R u1 Z102 1)⟩,⟨(R Z1145 u88 88),Z5097,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5635 u60 60) u124 124),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2795,Z6366,Z2795,Z2795⟩⟩,⟨⟨Z332,(R (R Z4358 u60 60) u124 124),Z332,Z332⟩,⟨Z1353,(R (R Z5191 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2212,(R (R Z5751 u60 60) u124 124),Z2212,Z2212⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6528,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4647 u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1499 93),(R Z5373 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,(R (R Z5861 u60 60) u124 124),Z2382,Z2382⟩,⟨Z3388,Z6706,Z3388,Z3388⟩⟩,⟨⟨Z930,(R Z4815 u8 8),Z930,Z930⟩,⟨Z1733,(R (R Z5496 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2553 113),Z6080,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3649,Z7286,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z194,(R Z4128 u20 20),(R Z7762 u98 98),Z194⟩,⟨Z1191,Z5122,Z1191,Z1191⟩,⟨(R u40 Z2033 40),(R (R Z5669 u60 60) u124 124),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2847,Z6408,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z408 1),Z4476,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R Z5220 u126 126),Z1380,Z1380⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R (R Z5793 u60 60) u103 103) u124 124),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3246,(R Z6566 u98 98),Z3246,Z3246⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4712 u60 60) u120 120) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R (R (R Z5405 u20 20) u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2424 109),(R Z5956 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3470,(R (R Z6825 u68 68) u88 88),Z3470,Z3470⟩⟩,⟨⟨Z980,(R Z4852 u8 8),Z980,Z980⟩,⟨(R Z1817 u103 103),(R Z5528 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z6136,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3739,(R Z7510 u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R (R Z7648 u88 88) u98 98),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4886 u8 8) u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1837 40),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2678 u124 124),Z6216,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z277,Z4187,Z7835,Z277⟩,⟨Z1278,Z5158,Z1278,Z1278⟩,⟨Z2146,(R Z5709 u103 103),Z2146,Z2146⟩,⟨Z2956,(R Z6452 u88 88),Z2956,Z2956⟩⟩,⟨⟨(R u76 Z501 76),Z4550,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1442 76),(R (R Z5282 u60 60) u124 124),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2316 109),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z6652,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4765 u8 8) u60 60) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1592 93),Z5455,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),(R Z6002 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3545,(R Z6864 u68 68),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z7683 u88 88),(R u65 Z66 65)⟩,⟨Z1114,(R Z5074 u20 20),Z1114,Z1114⟩,⟨(R Z1920 u103 103),(R (R (R Z5584 u60 60) u124 124) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2750,Z6274,Z2750,Z2750⟩⟩,⟨⟨Z298,(R Z4280 u20 20),Z298,Z298⟩,⟨Z1323,(R Z5176 u126 126),Z1323,Z1323⟩,⟨(R Z2187 u98 98),(R Z5736 u126 126),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3037,(R Z6488 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4612 u60 60) u124 124),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1487 93),(R Z5322 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3353,Z6682,Z3353,Z3353⟩⟩,⟨⟨Z883,(R (R Z4790 u8 8) u20 20),Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),Z5480,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6036,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3614,Z7103,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4016 u8 8),(R Z7737 u98 98),(R u65 Z126 65)⟩,⟨Z1152,Z5101,Z1152,Z1152⟩,⟨(R Z1975 u98 98),Z5646,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2810,Z6380,Z2810,Z2810⟩⟩,⟨⟨Z347,(R Z4392 u103 103),Z347,Z347⟩,⟨Z1357,(R Z5199 u20 20),Z1357,Z1357⟩,⟨Z2235,(R (R Z5764 u103 103) u120 120),Z2235,Z2235⟩,⟨Z3179,(R Z6542 u98 98),Z3179,Z3179⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R Z4662 u60 60) u124 124),(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5382 u20 20) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),(R Z5865 u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3422,(R Z6778 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z934,(R (R (R Z4823 u8 8) u60 60) u124 124),Z934,Z934⟩,⟨Z1737,(R Z5501 u126 126),Z1737,Z1737⟩,⟨Z2575,Z6090,Z2575,Z2575⟩,⟨Z3689,Z7369,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z218,Z4148,Z7777,Z218⟩,⟨(R Z1196 u88 88),Z5131,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2041 40),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u40 Z2856 40),Z6416,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u65 Z446 65),Z4519,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,(R (R Z5232 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2273,Z5801,Z2273,Z2273⟩,⟨Z3261,Z6580,Z3261,Z3261⟩⟩,⟨⟨Z688,(R Z4718 u120 120),Z688,Z688⟩,⟨(R u29 Z1554 29),(R Z5411 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u40 (R u16 Z2453 16) 40),(R Z5966 u68 68),(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3491,(R (R Z6839 u68 68) u98 98),Z3491,Z3491⟩⟩,⟨⟨Z986,(R Z4858 u8 8),Z986,Z986⟩,⟨Z1821,Z5533,Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6150,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3765,Z7538,Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29880 ok29880)
