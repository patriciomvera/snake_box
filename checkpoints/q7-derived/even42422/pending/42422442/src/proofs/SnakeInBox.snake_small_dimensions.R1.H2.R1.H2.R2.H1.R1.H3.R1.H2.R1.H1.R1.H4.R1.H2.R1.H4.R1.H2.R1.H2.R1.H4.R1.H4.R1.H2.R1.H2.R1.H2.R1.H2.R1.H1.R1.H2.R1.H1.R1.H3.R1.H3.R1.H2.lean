import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s37260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 140753864818792) (lf 57349)) (node (lf 101715094462601) (lf 684626310882066448) (lf 101715094462601) (lf 101715094462601)) (node (lf 499739) (lf 1008918473160097832) (lf 499739) (lf 499739)) (node (lf 1008925627905540248) (lf 129751902421006) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13745036271623) (lf 3539297) (lf 13745036271623) (lf 13745036271623)) (node (lf 1026915284114751620) (lf 900799097828081680) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118210990497927) (lf 7896125297933001785398) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 108862791794726) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603766799) (lf 702645109250031640) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304007577741) (lf 963853890657894424) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 828753601303609382) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233612) (lf 17181818990) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 3557007381) (lf 123151745089571) (lf 3557007381) (lf 3557007381)) (node (lf 134702322573477) (lf 86868935114782) (lf 134702322573477) (lf 134702322573477)) (node (lf 712787) (lf 140749300629512) (lf 712787) (lf 712787)) (node (lf 25502253116) (lf 936849889374634040) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 1302683) (lf 7379400270195359711248) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 7379517379178834346028) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 16375775252) (lf 14832738461) (lf 14832738461))) (node (node (lf 84122371432581) (lf 3441009) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035927981531652258) (lf 702645112269930520) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874309) (lf 738675560167014408) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 15973351534) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222795) (lf 711654507528044572) (lf 11745222795) (lf 11745222795)) (node (lf 11142328850567594852390) (lf 900805692213231644) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886822541) (lf 140751448268880) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958063) (lf 1044931881579905060) (lf 1958063) (lf 1958063))) (node (node (lf 17044108140563) (lf 1008913530458210348) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772796967) (lf 7379508364282998194206) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254295) (lf 8560262102494514708488) (lf 65426915254295) (lf 65426915254295)) (node (lf 3416479) (lf 8707800052675719594040) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 10551960965571011592206) (lf 900799095143464976) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12617973936) (lf 7896017207143898185774) (lf 12617973936) (lf 12617973936)) (node (lf 123709823844560) (lf 107762206408726) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 963853888912687128) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 747682760227078164) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584161865) (lf 118760409858116) (lf 7584161865) (lf 7584161865))) (node (node (lf 97316511015053) (lf 918841536836894748) (lf 97316511015053) (lf 97316511015053)) (node (lf 1071953480082833550) (lf 7527055294175667142684) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040681615) (lf 90169080578056) (lf 16040681615) (lf 16040681615)) (node (lf 16577880243) (lf 8560181053094384680996) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834823) (lf 1008905279020490804) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669491) (lf 8265105202209998159902) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 114358605185036) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375377) (lf 8560226106682844512324) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3539285) (lf 4764852231) (lf 4764852231)) (node (lf 29140078370853) (lf 8264925050528321617936) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 7527091336166825705524) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 1153049058022850582) (lf 1892515) (lf 1892515))) (node (node (lf 86321394720901) (lf 107212047712272) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532865973856059428) (lf 7379508360984463310872) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7969930299079227113608) (lf 14496235547) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1071986469458493610) (lf 135253889826896) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1543675923) (lf 900827138461597726) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 7896107269240841109532) (lf 12282388627) (lf 12282388627)) (node (lf 62127843385361) (lf 7969732104954111623176) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577781943) (lf 8560118003799113007142) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 1008918477656555596) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 95665028186152) (lf 3825655861) (lf 3825655861)) (node (lf 794713) (lf 8707610877302113878028) (lf 794713) (lf 794713)) (node (lf 3359007) (lf 1153051260267364422) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 1106053) (lf 1106053)) (node (lf 119307280490633) (lf 6715299469142098378768) (lf 119307280490633) (lf 119307280490633)) (node (lf 11584834534455200006170) (lf 123152819290152) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778267) (lf 8560117990604973473806) (lf 778267) (lf 778267))) (node (node (lf 22541666230281) (lf 3342691) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239724216359) (lf 8265105194513416765456) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 963870383332311094) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 129753513033766) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448974183116652550) (lf 774708756306296856) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936768500368374268044) (lf 6420178592157042720796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124496039062568972) (lf 1071947981182058534) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307430383788) (lf 792724804888477732) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 99516339626131) (lf 10939662376) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025317) (lf 7379472335485979164702) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 7305793433487435923464) (lf 16309182611) (lf 16309182611)) (node (lf 2097398) (lf 134152768061496) (lf 2097398) (lf 2097398)))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 10478020865789331144716) (lf 702640714223419408) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548461) (lf 7527172396562072010796) (lf 1548461) (lf 1548461)) (node (lf 6376054815) (lf 7969732111551181389844) (lf 6376054815) (lf 6376054815))) (node (node (lf 684626317392527492) (lf 3359091) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31338833174565) (lf 6641539518842936737816) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 134150821576712) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 107764488110136) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745353871) (lf 774708756574732316) (lf 11745353871) (lf 11745353871)) (node (lf 97318524510375) (lf 85769423487004) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 1108013062084804712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722695761) (lf 140749300858916) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47832447000599) (lf 107213927350316) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508503) (lf 810734801861902366) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 1153049057083326472) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3547567) (lf 8707908139066776682552) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 87421510402190) (lf 79172353720336) (lf 87421510402190) (lf 87421510402190)) (node (lf 17181376688) (lf 7527091332868290822190) (lf 17181376688) (lf 17181376688)) (node (lf 843877) (lf 16375791638) (lf 843877) (lf 843877))) (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 7181033515) (lf 6641602569237720039448) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147913) (lf 10403102742) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 135253084520516) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 114910844559503) (lf 1008892084880957468) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879702673) (lf 6715425576528734748700) (lf 11879702673) (lf 11879702673)) (node (lf 130855844003982) (lf 107761266884616) (lf 130855844003982) (lf 130855844003982)) (node (lf 134706416615604) (lf 1153040262869221412) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171532435) (lf 1008913531129298998) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 810742494416699432) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270018969750) (lf 16375709708) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3490067) (lf 8560262135479863541828) (lf 3490067) (lf 3490067)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 55528894308389) (lf 7527082309176361648144) (lf 55528894308389) (lf 55528894308389)) (node (lf 918844288368394372) (lf 8265042163909842763828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990851) (lf 107763145932836) (lf 1990851) (lf 1990851))) (node (node (lf 112710479126669) (lf 900827137522073616) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068532865973856010252) (lf 810731503327019032) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262142083443753096) (lf 15838961772) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 59930564993069) (lf 130856380121176) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 12013707411) (lf 963877533244899358) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 8265060165114212745244) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078722576) (lf 1153011673687425032) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7986815033) (lf 8707745999584586399782) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759301641) (lf 112157702848579) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339638497305) (lf 1008905279020367912) (lf 31339638497305) (lf 31339638497305)) (node (lf 729113) (lf 1153040261258608652) (lf 729113) (lf 729113)) (node (lf 3522847) (lf 1153049061915164752) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 972861642219094152) (lf 8264825971336519286800) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466539) (lf 7895990184446622285868) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 1099008060980822030) (lf 1810635) (lf 1810635))) (node (node (lf 79791760533807327459983364) (lf 3342697) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724199943) (lf 702645107438092312) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 8265105225299742343240) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 17181229094) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365063) (lf 918823944382414872) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709974640019669132) (lf 7526983236581629083676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 972878684984377400) (lf 121510062301381) (lf 121510062301381)) (node (lf 1648379043718709350) (lf 7969741127546529169444) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 99516339626117) (lf 819749701120606252) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 774706004842872862) (lf 134702322458773) (lf 134702322458773)) (node (lf 1531272257321074708) (lf 1153029265873731592) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3162371) (lf 134154915545176) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 103914386137229) (lf 6641539514444890226704) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 7896125292435443646508) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818520) (lf 1098997066267033620) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 900803498022609030) (lf 3408249) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57728185999399) (lf 7895918115857467949080) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745161) (lf 1044920335097200652) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 127555697705016) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 878297595318222876) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403519221903) (lf 7379472334386467536924) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027415751) (lf 5460866824533992112136) (lf 14027415751) (lf 14027415751)) (node (lf 1657386792662138960) (lf 1098979475154468900) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 84023517546404981246148614) (lf 900827139535339566) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 819742001116659742) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 6051198665889813790732) (lf 135804250415315) (lf 135804250415315)) (node (lf 3293449) (lf 1153051259327840312) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 319523) (lf 7527046280379342618640) (lf 319523) (lf 319523)) (node (lf 680003) (lf 8265042160611307880494) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 6789140491931134230550) (lf 1892581) (lf 1892581))) (node (node (lf 81000833945388945089052676) (lf 684626310546522128) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452171) (lf 7895981166252251250712) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 11141341222) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108541542600) (lf 127556637229126) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114910844559497) (lf 107212853608476) (lf 114910844559497) (lf 114910844559497)) (node (lf 3691421747) (lf 8264952078723155656732) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 127552476479496) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443539636) (lf 1099008062457217060) (lf 16443539636) (lf 16443539636))) (node (node (lf 118209782210711) (lf 963880277192015939) (lf 118209782210711) (lf 118209782210711)) (node (lf 828762948696850582) (lf 1008900880973791272) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 5973401673) (lf 7231862344203410636812) (lf 5973401673) (lf 5973401673)) (node (lf 3408153) (lf 1153051260133146692) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 10134610055) (lf 10134610055)) (node (lf 88255274378863047984037892) (lf 7379517363785671557136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 918833287546896436) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 127554355527716) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835717) (lf 963849490866397200) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 7527172385566955733016) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 16510050422) (lf 1925323) (lf 1925323)) (node (lf 62129722466349) (lf 129757942218856) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161436819) (lf 107212987826206) (lf 14161436819) (lf 14161436819)) (node (lf 31339638464533) (lf 1008892085954936860) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206729) (lf 8560036922513145774088) (lf 15101206729) (lf 15101206729)) (node (lf 206716105719864) (lf 1098997067474993190) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 48932092846101) (lf 117655261069379) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416639157) (lf 963870381587218472) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 90169483231246) (lf 5973286937) (lf 5973286937)) (node (lf 3309861) (lf 1153049062452035672) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 1597575) (lf 1597575)) (node (lf 237595) (lf 6346382602065745772560) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 7527082324569524437036) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 101165002326036) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605869320014209028) (lf 3244399) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88859811120682653817520134) (lf 6715317487938654404632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 963882477960216652) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 13960085584) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671497359) (lf 1008889885857701912) (lf 10671497359) (lf 10671497359)) (node (lf 61026049810471) (lf 774704900767809564) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510062301325) (lf 936856480001851419) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958123) (lf 1153012775078117412) (lf 1958123) (lf 1958123))) (node (node (lf 810731505810817156) (lf 918841537910636588) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 7895990176750040891422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1153030365385375752) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 134155989287016) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 990895282651873420) (lf 7895918111459421437968) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685090993) (lf 963864885774172204) (lf 12685090993) (lf 12685090993)) (node (lf 141302345474265) (lf 140753864130580) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 57727112224777) (lf 810731499300388888) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125765) (lf 828747553117241358) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 135252279214136) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250851340) (lf 900805692213452828) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 131403384938639) (lf 774704905331245084) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027382927) (lf 792714907404632072) (lf 14027382927) (lf 14027382927)) (node (lf 16577896691) (lf 7969876235535350530084) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 95668451278894) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 900806794409476126) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 90169349013516) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244301) (lf 7969885260326791331908) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 6641611572038928285712) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 918829989012013102) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 972874286602321942) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787531) (lf 878287698908119056) (lf 112709673787531) (lf 112709673787531)) (node (lf 24741897609229) (lf 7527055291976643887128) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013001) (lf 13154607172) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 118761215164496) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248256140) (lf 878296495940796446) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 7717969971) (lf 7896026204447548293148) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395921) (lf 17180983304) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986667575) (lf 1044931881714122790) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900690) (lf 109958679560259) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1107986125593821334) (lf 900815587817930792) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348761) (lf 8707601870102859120652) (lf 53332287348761) (lf 53332287348761)) (node (lf 3440925) (lf 8560262136579375169606) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 13355901063) (lf 13355901063)) (node (lf 125906229502117) (lf 819734304535265296) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 7527172402059630149686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 135250937036836) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 89619862257680) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 7896125281440327368728) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 882795697320525860) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315497005) (lf 16376496236) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004497941) (lf 107214061027368) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 900806791724859422) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724066449) (lf 828759097586679816) (lf 114912724066449) (lf 114912724066449)) (node (lf 3113068) (lf 1153049059096592422) (lf 3113068) (lf 3113068))) (node (node (lf 10330573028832560971784) (lf 123152819290179) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717040857240) (lf 963880277192015912) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622395033) (lf 108861181181966) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260711) (lf 140753864687704) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90117) (lf 3457325) (lf 140753864851564) (lf 90117)) (node (lf 119307280507017) (lf 6346364587667236257808) (lf 119307280507017) (lf 119307280507017)) (node (lf 516147) (lf 112157702848552) (lf 516147) (lf 516147)) (node (lf 123159866572952) (lf 135249460641806) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 22541129293831) (lf 3162467) (lf 22541129293831) (lf 22541129293831)) (node (lf 1026919682161262724) (lf 7896125277042280857616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503909063) (lf 8265060179407863906358) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 114360350015526) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750411) (lf 878287699444989976) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304812884133) (lf 1008889886931681304) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124497688531386436) (lf 882796796832153638) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130307833233580) (lf 16510779510) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3556941829) (lf 123156241842216) (lf 3556941829) (lf 3556941829)) (node (lf 103916265447589) (lf 6420241643651337650206) (lf 103916265447589) (lf 103916265447589)) (node (lf 942163) (lf 8560117987306438590472) (lf 942163) (lf 942163)) (node (lf 17249001711) (lf 972878686393663544) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1597587) (lf 3473723) (lf 1597587) (lf 1597587)) (node (lf 1269907) (lf 7526974222785304559632) (lf 1269907) (lf 1269907)) (node (lf 499757) (lf 7527091331768779194412) (lf 499757) (lf 499757)) (node (lf 123160135041180) (lf 135249863294996) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 110510650499205) (lf 3457393) (lf 110510650499205) (lf 110510650499205)) (node (lf 1035923583015338118) (lf 711652306692849688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 747682759421771784) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 1999024) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911367) (lf 878288799225069596) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142328842320922066958) (lf 918820090991149084) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306960629901) (lf 1044953871208480856) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946281) (lf 1062946280089419812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47830433718291) (lf 94565516541987) (lf 47830433718291) (lf 47830433718291)) (node (lf 34638441930791) (lf 7527082316872943042590) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426781003847) (lf 1153040260990173192) (lf 65426781003847) (lf 65426781003847)) (node (lf 3449251) (lf 8707836081472738623544) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3408201) (lf 13221568645) (lf 13221568645)) (node (lf 10551960982613777399830) (lf 918813493921382416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750106329264) (lf 8264952088618760306734) (lf 140750106329264) (lf 140750106329264)) (node (lf 140752589652184) (lf 108861718052886) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 3154485291) (lf 1008889885857480728) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 96767426330644) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584161833) (lf 127556503011396) (lf 7584161833) (lf 7584161833))) (node (node (lf 114908697059469) (lf 963856087936163868) (lf 114908697059469) (lf 114908697059469)) (node (lf 1071952929991475342) (lf 7895990175650529263644) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040648847) (lf 91268592222216) (lf 16040648847) (lf 16040648847)) (node (lf 16309182643) (lf 8560262117887677497380) (lf 16309182643) (lf 16309182643))) (node (node (lf 118207768879239) (lf 1008913530995081268) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107859607) (lf 963857189192777758) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270019068102) (lf 118756651761676) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3408145) (lf 8707800059272789360708) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 2617434119) (lf 2617434119)) (node (lf 24741763391493) (lf 783705507516235792) (lf 24741763391493) (lf 24741763391493)) (node (lf 112713432342661) (lf 8264961099116549947444) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 91270471270436) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743109) (lf 774698305241579536) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 7527082313574408159256) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8560226109437932765320) (lf 14496784472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 17181573200) (lf 1941613) (lf 1941613))) (node (node (lf 3422740499) (lf 918821190502998046) (lf 3422740499) (lf 3422740499)) (node (lf 16308953267) (lf 8265042150715703230492) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192721) (lf 8560027915313891016712) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577650871) (lf 8707691956389057855526) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 1008918473160097859) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772715033) (lf 819754091852234792) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288921) (lf 8707691942095406694412) (lf 6510288921) (lf 6510288921)) (node (lf 3408159) (lf 8560262142076933308496) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1138821) (lf 1138821)) (node (lf 119309428007061) (lf 7379382255796850196496) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548467) (lf 6641611587432091074604) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 8781478919489890746382) (lf 680011) (lf 680011))) (node (node (lf 40133852274697) (lf 3178857) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628003282983) (lf 963849492611383312) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 1008906379606097974) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 130853024677926) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448981879765196806) (lf 810731499300347928) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8707709976289488486564) (lf 6641539521041959993372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 108863463579718) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 6789149506826970382372) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 13087146024) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025301) (lf 7527046288075924013086) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089988771729391762) (lf 7674728314962298044424) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2097390) (lf 1044949474571255888) (lf 2097390) (lf 2097390)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 1279038238836817932) (lf 711647908646338576) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1548445) (lf 7896107278036934131756) (lf 1548445) (lf 1548445)) (node (lf 1843297) (lf 8560027921910960783380) (lf 1843297) (lf 1843297))) (node (node (lf 7379382255801213173892) (lf 3539315) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 22542605918217) (lf 6715326495137909162008) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333810761) (lf 140747891343368) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 108863999754296) (lf 15638257831) (lf 15638257831))) (node (node (lf 6420178585566483398790) (lf 878296495806578716) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 6420241642551826022428) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 140753058881640) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992464) (lf 7969822192339821985828) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47830836371463) (lf 810743593928343587) (lf 47830836371463) (lf 47830836371463)) (node (lf 30239992635415) (lf 7527091324072197799966) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 1153051256106614792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 1099005864776106040) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 3440973) (lf 11074183301) (lf 11074183301)) (node (lf 10671571094) (lf 6420241635954756255760) (lf 10671571094) (lf 10671571094)) (node (lf 565315) (lf 8264961095818015064110) (lf 565315) (lf 565315)) (node (lf 827427) (lf 135249997512726) (lf 827427) (lf 827427))) (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745468587) (lf 6715389545532692463640) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013061) (lf 738675561106538518) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108541542600) (lf 17181474884) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97316510998665) (lf 1008913529384468508) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686289) (lf 7379508363183486566428) (lf 11879686289) (lf 11879686289)) (node (lf 130855843971214) (lf 108860778528776) (lf 130855843971214) (lf 130855843971214)) (node (lf 16443654324) (lf 8707908128071660404772) (lf 16443654324) (lf 16443654324))) (node (node (lf 118209782145171) (lf 100066497790006) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418983) (lf 819749693805658152) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108003719927611542) (lf 135249326424076) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162391) (lf 1098997069488259140) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 29140078338053) (lf 7896017190651223769104) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412634141899923931268) (lf 900818889037381684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 108862657576996) (lf 1990819) (lf 1990819))) (node (node (lf 112711552868493) (lf 918813493921603600) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 7527091320773662916632) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679563) (lf 15973179502) (lf 1679563) (lf 1679563)) (node (lf 62129722662989) (lf 16376332376) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14161191059) (lf 1008893184392585246) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 918820093407363100) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432137) (lf 792724803009429512) (lf 14027432137) (lf 14027432137)) (node (lf 7986683961) (lf 8707800042780114944038) (lf 7986683961) (lf 7986683961))) (node (node (lf 48929945346057) (lf 112163273179212) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825639465) (lf 98963563118632) (lf 3825639465) (lf 3825639465)) (node (lf 6510288969) (lf 1153049057351761932) (lf 6510288969) (lf 6510288969)) (node (lf 3178789) (lf 1099008065410007120) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 1138823) (lf 1138823)) (node (lf 972878684850667668) (lf 684626315713904656) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466523) (lf 8264925065921484406828) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 82473304375316) (lf 1810587) (lf 1810587))) (node (node (lf 79791760605864921497911300) (lf 3244397) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540203047) (lf 6346382606463792283672) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 963880278936961096) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944167) (lf 12349472824) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387271) (lf 918817891968114712) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709976289488437388) (lf 7895918118056491204636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 1044936279022436408) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503521126143666995246) (lf 8560036937906308562980) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6641530511650192507012) (lf 900814488306475052) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 6641611579735509680158) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 186922882973716) (lf 7674737322161552801800) (lf 186922882973716) (lf 186922882973716)) (node (lf 3187075) (lf 140751985311832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 846763051944411276) (lf 6715326490739862650896) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 8265060173910305767468) (lf 4228309039) (lf 4228309039)) (node (lf 193520556818512) (lf 1099005862360186900) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 900803498022609028) (lf 3424633) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 57727112241161) (lf 8264852997332330070040) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 10403037198) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781959) (lf 129754720993336) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898505) (lf 810733699330375708) (lf 44531361898505) (lf 44531361898505)) (node (lf 96218744414351) (lf 7527046286976412385308) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730827) (lf 76974940848136) (lf 16040730827) (lf 16040730827)) (node (lf 1657386792527921232) (lf 9076626836764408348708) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 84023517546408279781031942) (lf 918841538044854318) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93694038668630720082395158) (lf 7527172388865490616350) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 6789068428839538032652) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326217) (lf 1108019661100728376) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 352291) (lf 7895981161854204739600) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 900815590502498350) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 8560027923010472411158) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017446539126980612) (lf 684626312694005776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15772016811) (lf 8264916047727113371672) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 1441947) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638249672) (lf 16376184902) (lf 15638249672) (lf 15638249672))) (node (node (lf 792713258540826760) (lf 89620801191966) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3557187603) (lf 810733702350274588) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418185) (lf 129751499767816) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 1153051257985663012) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145159) (lf 963880284506996808) (lf 118209782145159) (lf 118209782145159)) (node (lf 1107986675685277862) (lf 94565516541992) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 729175) (lf 7305649320498383061004) (lf 729175) (lf 729175)) (node (lf 3424537) (lf 7969930297422576746566) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414891845003001860) (lf 7527091316375616405520) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504451858498) (lf 8265105214304626065460) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258181) (lf 129753378816036) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552966797) (lf 963877532305375248) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125925) (lf 7896107267041817853976) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 2097307) (lf 1663115) (lf 1663115)) (node (lf 7315693645) (lf 16376463464) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 94568939094056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363464596172608782372) (lf 774706000279437342) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027399313) (lf 8707610875103090622472) (lf 14027399313) (lf 14027399313)) (node (lf 206716105588792) (lf 1153040263003439142) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 48932092846089) (lf 117660831318102) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107974297) (lf 1008906378532012072) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509769) (lf 91268994875406) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326245) (lf 1099008065946878040) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 1204363) (lf 1204363)) (node (lf 253979) (lf 6420169578360718196752) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 7896017206044386557996) (lf 4094074925) (lf 4094074925)) (node (lf 120960373571738) (lf 114359142055956) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 84122371432583) (lf 3285391) (lf 84122371432583) (lf 84122371432583)) (node (lf 88859811120685952352403462) (lf 7379400274593406222360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1008918474234003532) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 14496956504) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745239183) (lf 1008913529116033048) (lf 11745239183) (lf 11745239183)) (node (lf 34637770711055) (lf 783712100156768284) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 1044942876092203076) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958119) (lf 828759099465728036) (lf 1958119) (lf 1958119))) (node (node (lf 810733704834072708) (lf 963864884028997667) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857884217955877012) (lf 8264925058224903012382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 7969930263337716285448) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293443) (lf 140753059053672) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 8117414155484147122316) (lf 8264852992934283558928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248526521) (lf 1008900882047959084) (lf 17248526521) (lf 17248526521)) (node (lf 141302345474257) (lf 90170020102166) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11476770955) (lf 3539321) (lf 11476770955) (lf 11476770955)) (node (lf 57728185999369) (lf 819738698689347608) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 1044920335231418382) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161895) (lf 17181376568) (lf 7584161895) (lf 7584161895))) (node (node (lf 1225023080250851336) (lf 900827138327379996) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 792729753094504590) (lf 6641611578635998052380) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16040730767) (lf 8559955857719852957704) (lf 16040730767) (lf 16040730767)) (node (lf 16443662547) (lf 8560172045895129923620) (lf 16443662547) (lf 16443662547))) (node (node (lf 87421443301511) (lf 107214061568046) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407757334) (lf 7896125284738862252062) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 11812306956) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162383) (lf 8560181070686570725444) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 4764803079) (lf 4764803079)) (node (lf 1400995) (lf 6715398548333900709904) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 8707691947592964833302) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 711647910458277904) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403964965) (lf 7895990173451506008088) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 13288128539) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 127557308317776) (lf 16040960235) (lf 16040960235))) (node (node (lf 936845489248256136) (lf 810734798842003486) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12282405043) (lf 8264961085922410414108) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 6125057697579801018376) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880279) (lf 1062946280223637542) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026202252887867526) (lf 109964249923656) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 918829986595848232) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 8781388846397831544844) (lf 5973401673) (lf 5973401673)) (node (lf 3473693) (lf 1098997069622476870) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 125905692565637) (lf 7527172381168909221904) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504384708614) (lf 7896107283534492270646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 17181212708) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582794) (lf 79172353941520) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577765) (lf 8265060162915189489688) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 972867689868099620) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 135255768875116) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1946361877) (lf 109955995164712) (lf 1946361877) (lf 1946361877)) (node (lf 101716973740181) (lf 918821190502776862) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556881) (lf 972874285662797832) (lf 123709085556881) (lf 123709085556881)) (node (lf 25502253116) (lf 1099008062591434790) (lf 25502253116) (lf 25502253116))) (node (node (lf 84122774184073) (lf 123158389456992) (lf 84122774184073) (lf 84122774184073)) (node (lf 516157) (lf 1008916274136809512) (lf 516157) (lf 516157)) (node (lf 123159866687688) (lf 114358739402766) (lf 123159866687688) (lf 123159866687688)) (node (lf 3309863) (lf 1099008067020619880) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155659) (lf 3359023) (lf 140753999134838) (lf 155659)) (node (lf 119309428007063) (lf 6420151563962208682000) (lf 119309428007063) (lf 119309428007063)) (node (lf 516139) (lf 1008923970718318632) (lf 516139) (lf 516139)) (node (lf 778323) (lf 17181032462) (lf 778323) (lf 778323))) (node (node (lf 40133315338247) (lf 3195235) (lf 40133315338247) (lf 40133315338247)) (node (lf 8412526040113556504708) (lf 8265060158517142978576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 918834387058524214) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 118758396592166) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750407) (lf 711652308504789016) (lf 25840603750407) (lf 25840603750407)) (node (lf 130303739076749) (lf 711654505716105244) (lf 130303739076749) (lf 130303739076749)) (node (lf 12248998395249496195084) (lf 972868789379727398) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1067481769849749676) (lf 2097396) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 86321931657363) (lf 123151745310760) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 6641602572536254922782) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 8707691939896383438856) (lf 16309215443) (lf 16309215443)) (node (lf 17181884654) (lf 1044936280431722552) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269899) (lf 7895909104260166680592) (lf 1269899) (lf 1269899)) (node (lf 499741) (lf 8264961094718503436332) (lf 499741) (lf 499741)) (node (lf 6510338135) (lf 17181081620) (lf 6510338135) (lf 6510338135))) (node (node (lf 110511187370117) (lf 3482023) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981061849222) (lf 6346391613663047041048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745221) (lf 828747552714588168) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 16510222454) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480967) (lf 89620666974236) (lf 10671480967) (lf 10671480967)) (node (lf 11142328850567594852366) (lf 963856087935942684) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898132676) (lf 1071984265065775208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856946257) (lf 134152231092260) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 30238650343447) (lf 94568939651116) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 7896017198347805163550) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 8707908112678497615880) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 1098997068682952760) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 10000375941) (lf 10000375941)) (node (lf 10551960982613777399822) (lf 963849490866176016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17181409464) (lf 810743597954924590) (lf 17181409464) (lf 17181409464)) (node (lf 140752589652176) (lf 114359276273686) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 24740957888523) (lf 3416479) (lf 24740957888523) (lf 24740957888523)) (node (lf 7181017131) (lf 83570400231448) (lf 7181017131) (lf 7181017131)) (node (lf 128107668906183) (lf 828747553519894548) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129453998121) (lf 129755526299716) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97316511015049) (lf 963877533110681628) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702701) (lf 8264925057125391384604) (lf 11879702701) (lf 11879702701)) (node (lf 130855844004038) (lf 11812274184) (lf 130855844004038) (lf 130855844004038)) (node (lf 1108019665060905138) (lf 8781623046772594769956) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118209782161559) (lf 918834384642424867) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 1008893185466564638) (lf 135802102669479) (lf 135802102669479)) (node (lf 972895731106496662) (lf 127552744914956) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3457297) (lf 1098992671441682500) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 4764917767) (lf 4764917767)) (node (lf 55528357437477) (lf 6715425569931664982032) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907571875973) (lf 819754095744565300) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 11812503588) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787525) (lf 810737552788455440) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068532865973856059404) (lf 7896017195049270280216) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262138234951729288) (lf 15570526312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742797) (lf 127557845188696) (lf 7315742797) (lf 7315742797))) (node (node (lf 82814444134824463330082835) (lf 918841536971112478) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16308920467) (lf 900805694897848348) (lf 16308920467) (lf 16308920467)) (node (lf 12396716465226405969936) (lf 8707601867903835865096) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1112522164304265398) (lf 1098979475288686630) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759301653) (lf 1008918479804039244) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655849) (lf 918833285130780712) (lf 3825655849) (lf 3825655849)) (node (lf 729161) (lf 1153022669072302092) (lf 729161) (lf 729161)) (node (lf 3440927) (lf 1098997070293565520) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 119309428007049) (lf 7526956208386795044880) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548459) (lf 6715398563727063498796) (lf 1548459) (lf 1548459)) (node (lf 1558297153620230170) (lf 1098979473678073870) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 40134926016521) (lf 3211625) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239321546759) (lf 1008885488885170192) (lf 30239321546759) (lf 30239321546759)) (node (lf 48933166964805) (lf 8265060189303468556360) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 16375922726) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 900803493190197272) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707655931444491223180) (lf 6715326497336932417564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 118759068229720) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929839) (lf 7231871364596804927524) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516339658901) (lf 783720904101576748) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 7895981169550786134046) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973254165) (lf 7969876220142187741192) (lf 5973254165) (lf 5973254165)) (node (lf 2015470) (lf 1062963873080770640) (lf 2015470) (lf 2015470)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 1279055281468424212) (lf 6346391609265000529936) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12685058221) (lf 8265042159511796252716) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 7969885233938512265236) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 900799099506311300) (lf 3252619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112241189) (lf 7379409281792660979736) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852041) (lf 10403020812) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 114361557975096) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 783712100156727324) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 6641602571436743295004) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 134156257165339) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171752) (lf 8560118002699601379364) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 47832447049751) (lf 810743601377476654) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258023) (lf 7896026205547059920926) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511405016791359471638) (lf 78074720927756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 1153049060304551992) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 13221666949) (lf 13221666949)) (node (lf 10671571086) (lf 6641602564839673528336) (lf 10671571086) (lf 10671571086)) (node (lf 581699) (lf 819750797209681966) (lf 581699) (lf 581699)) (node (lf 843843) (lf 17181098006) (lf 843843) (lf 843843))) (node (node (lf 42333143932933) (lf 3539325) (lf 42333143932933) (lf 42333143932933)) (node (lf 11611234443) (lf 7379472332187444281368) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 1044920335768289302) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638249700) (lf 114362497499206) (lf 15638249700) (lf 15638249700))) (node (node (lf 114908697043081) (lf 89620667564060) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318457409680) (lf 7527082315773431414812) (lf 97318457409680) (lf 97318457409680)) (node (lf 130855441318030) (lf 114358336749576) (lf 130855441318030) (lf 130855441318030)) (node (lf 134706416615604) (lf 1099005863433928740) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 100615985488007) (lf 918844280247222339) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418967) (lf 918828887084204072) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777753) (lf 17181016076) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 1153040265016705092) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 55528894341157) (lf 8264952072126085890064) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 7896125296833490157620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8929278100447367282850) (lf 114360215797796) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049477) (lf 918841536031588368) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 8264961083723387158552) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 1999003) (lf 15772262603) (lf 15772262603)) (node (lf 7584194637) (lf 135254426697816) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013723795) (lf 89620801781790) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 8265105201110486532124) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206733) (lf 6789149491433807593480) (lf 15101206733) (lf 15101206733)) (node (lf 7047159865) (lf 8560262118987189125158) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759285257) (lf 1008923970718318659) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 900819985864507432) (lf 3825639449) (lf 3825639449)) (node (lf 53332287234073) (lf 1153051256375050252) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195173) (lf 1153051260938453072) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 972878684850667656) (lf 5829873768000938803216) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1400987) (lf 783720900679024684) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 90169885884436) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869319544422404) (lf 3162479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88858040197222780681601030) (lf 6420169582758764707864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874311) (lf 1008916275210747976) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 13154779204) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731956871) (lf 918841536568459288) (lf 9731956871) (lf 9731956871)) (node (lf 1433647) (lf 8264852999531353325596) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1071957876786708536) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648379043718676526) (lf 8707610890496253411364) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 702645114753925252) (lf 900827139401121836) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9002857885867424759972) (lf 7379481342685233922078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 186922480205844) (lf 7969885227341442498568) (lf 186922480205844) (lf 186922480205844)) (node (lf 3195139) (lf 1062977067220303976) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 990878240020267148) (lf 7379409277394614468624) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 918828889500385324) (lf 4228309023) (lf 4228309023)) (node (lf 193520556769360) (lf 1153049057888632852) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 31338833158153) (lf 711652311524687896) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135164195684672269221896) (lf 738675560569667598) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 130854232637496) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 819740898585133084) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384971431) (lf 7895981168451274506268) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027415695) (lf 78074452492296) (lf 14027415695) (lf 14027415695)) (node (lf 1990771) (lf 1153022670682914852) (lf 1990771) (lf 1990771))) (node (node (lf 87421443301523) (lf 1008901984982138926) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855654) (lf 7896107270340352737310) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 8559955859918876213260) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178765) (lf 140753864425528) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 417827) (lf 8264916043329066860560) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 7896125293534955274286) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 9076536757075279380502) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720907) (lf 878285499884830736) (lf 86321394720907) (lf 86321394720907)) (node (lf 8633859947400709554314) (lf 774702706307989528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 12349300792) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638233288) (lf 135253218738246) (lf 15638233288) (lf 15638233288))) (node (node (lf 936828446616682632) (lf 107212987236382) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7717953587) (lf 7379517370382741323804) (lf 7717953587) (lf 7717953587)) (node (lf 44535388905489) (lf 16375676936) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986896951) (lf 828759099599945766) (lf 7986896951) (lf 7986896951))) (node (node (lf 6715326495144419672198) (lf 1008916274136809539) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107986675685277846) (lf 810743593928343592) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 5973401625) (lf 7969732107153134878732) (lf 5973401625) (lf 5973401625)) (node (lf 3375389) (lf 8560226107782356140102) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414894044026257412) (lf 7896026197850478526480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664485213765386246) (lf 963869283820683316) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047258149) (lf 130852890460196) (lf 7047258149) (lf 7047258149))) (node (node (lf 6346382602072256233604) (lf 1008885487811190800) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 8265042148516679974936) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 747687708499165220) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 135255500439656) (lf 7315693613) (lf 7315693613))) (node (node (lf 1220629) (lf 107213926793256) (lf 1220629) (lf 1220629)) (node (lf 11363464596172608782356) (lf 783713199668396062) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 15101206673) (lf 1098969577670623240) (lf 15101206673) (lf 15101206673)) (node (lf 1693418338057388088) (lf 8707908129171172032550) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10330573028832560988180) (lf 123152819290147) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416639129) (lf 100063074762792) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509721) (lf 11812323342) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162407) (lf 1153051261475323992) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 221203) (lf 6641530507245635469328) (lf 221203) (lf 221203)) (node (lf 4094074909) (lf 8264952087519248678956) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 118757188632596) (lf 15101305037) (lf 15101305037))) (node (node (lf 110510650499207) (lf 3375473) (lf 110510650499207) (lf 110510650499207)) (node (lf 100617059360903) (lf 7895909108658213191704) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 1008923971792142422) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 15570698344) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 83570400452632) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049777679) (lf 810733698323644444) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 1044943975603830854) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 891809494249029668) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733705035423876) (lf 1008900885470511148) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9002857885867424645268) (lf 783713204097630238) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 8560226073697495678984) (lf 65426915254343) (lf 65426915254343)) (node (lf 3326211) (lf 134156257722476) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 1302559) (lf 711647913478176784) (lf 1302559) (lf 1302559)) (node (lf 17248526513) (lf 6715425586424339398702) (lf 17248526513) (lf 17248526513)) (node (lf 141302345441489) (lf 11812388886) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 10920940896786378440740) (lf 900803493189976088) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 110514274869385) (lf 10403086356) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274537) (lf 108864805060676) (lf 7047274537) (lf 7047274537))) (node (node (lf 1225023080250834952) (lf 918823944650850332) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1071953480082866342) (lf 6715398554930970476572) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16040681671) (lf 1098959682065825800) (lf 16040681671) (lf 16040681671)) (node (lf 16443662515) (lf 8707745998485074772004) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985504407) (lf 918841538447507508) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957927) (lf 8265060166213724373022) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 101164465455116) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211535) (lf 1098987173883461700) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543626759) (lf 3473749) (lf 1543626759) (lf 1543626759)) (node (lf 1466531) (lf 7527055287578597376016) (lf 1466531) (lf 1466531)) (node (lf 5167980613) (lf 963865985285799982) (lf 5167980613) (lf 5167980613)) (node (lf 1990887) (lf 1153035863883120662) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093899) (lf 878288798419763216) (lf 112710479093899) (lf 112710479093899)) (node (lf 59927477723173) (lf 8264925054926368129048) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906121) (lf 13288824902) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 129756331606096) (lf 15906726059) (lf 15906726059))) (node (node (lf 936845489248239752) (lf 900806791724818462) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12148170899) (lf 819740901605031964) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 792723703497785352) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880247) (lf 134152231108646) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026205551489900678) (lf 963882476215304259) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772813353) (lf 963865983540641832) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401625) (lf 1098968478427414540) (lf 5973401625) (lf 5973401625)) (node (lf 3490077) (lf 1153040265150922822) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 810742502000967812) (lf 7896107262643771342864) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430052551) (lf 8265042165009354391606) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 11812519974) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980976582788) (lf 107212048302096) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103915728511117) (lf 918817894384107544) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 1044925283906158628) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 17181802604) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3556974613) (lf 112161125400616) (lf 3556974613) (lf 3556974613)) (node (lf 134702591025331) (lf 963857187447570462) (lf 134702591025331) (lf 134702591025331)) (node (lf 1008921229187940496) (lf 1044931879700856840) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3113020) (lf 1153051258119880742) (lf 3113020) (lf 3113020))) (node (node (lf 101715094462613) (lf 5756068777307456864272) (lf 101715094462613) (lf 101715094462613)) (node (lf 499763) (lf 109958679560232) (lf 499763) (lf 499763)) (node (lf 123159866687640) (lf 118756785979406) (lf 123159866687640) (lf 123159866687640)) (node (lf 3326247) (lf 1153051262549065832) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101715094446217) (lf 6641512492847125954576) (lf 101715094446217) (lf 101715094446217)) (node (lf 417835) (lf 117655261069352) (lf 417835) (lf 417835)) (node (lf 778315) (lf 7969732108252646506510) (lf 778315) (lf 778315))) (node (node (lf 13745036271621) (lf 3309923) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368103) (lf 918813496337596432) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 8265105215404137693238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 127554489745446) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961376916589078724614) (lf 878288798956634136) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130304812884109) (lf 6346391615862070296604) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531386380) (lf 1044926383417786406) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130307833036972) (lf 17181884534) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 99516071190675) (lf 123158389325864) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 6715389548831227346974) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 1153022668803866632) (lf 14430134419) (lf 14430134419)) (node (lf 17181884654) (lf 1062950678941237304) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 1286173) (lf 8264843985735028801552) (lf 1286173) (lf 1286173)) (node (lf 1548469) (lf 819749697698054188) (lf 1548469) (lf 1548469)) (node (lf 6510338079) (lf 7231862348601457147924) (lf 6510338079) (lf 6510338079))) (node (node (lf 110511187435657) (lf 3539313) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486322024707295297670) (lf 6420178589958019465240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 1044920334828765192) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 2097328) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222791) (lf 107212853018652) (lf 11745222791) (lf 11745222791)) (node (lf 11142328850567594819598) (lf 1008892084880736284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8117504253868195217548) (lf 134155989114984) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 1107982276363206692) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47830836387863) (lf 94565516730412) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 8264952079822667284510) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 1099005861554880520) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 1153040264211398712) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (node (lf 86441664369572064459407374) (lf 1008885487810969616) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17181409456) (lf 7379517380278345973806) (lf 17181409456) (lf 17181409456)) (node (lf 140752589619408) (lf 118757322850326) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154468875) (lf 6420241640352802766872) (lf 3154468875) (lf 3154468875)) (node (lf 119310502125705) (lf 1044920335634071572) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047028777) (lf 16376168516) (lf 7047028777) (lf 7047028777))) (node (node (lf 114908697059465) (lf 1008895937198424092) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318524526737) (lf 783712104586002460) (lf 97318524526737) (lf 97318524526737)) (node (lf 114362766901390) (lf 101164197019656) (lf 114362766901390) (lf 114362766901390)) (node (lf 16443654372) (lf 9076770951952484466724) (lf 16443654372) (lf 16443654372))) (node (node (lf 100615985488019) (lf 1008906383028650038) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 783720896249823272) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270019068054) (lf 129751768203276) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3522833) (lf 1153035866970128452) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 29139809902597) (lf 7379508356586416799760) (lf 29139809902597) (lf 29139809902597)) (node (lf 1026932878649893058) (lf 7527172400960118521908) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925283) (lf 101166076067876) (lf 1925283) (lf 1925283))) (node (node (lf 95118293082253) (lf 900799095143686160) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238057828838834188) (lf 8264952076524132401176) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262142083443769480) (lf 15838576667) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742765) (lf 129756868477016) (lf 7315742765) (lf 7315742765))) (node (node (lf 10134659219) (lf 963857187447791646) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 7896125283639350624284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078755344) (lf 1098968478158979080) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7986815065) (lf 1153022670817132582) (lf 7986815065) (lf 7986815065))) (node (node (lf 48929945346069) (lf 112161125695564) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655833) (lf 963869282075574312) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 1098997065730162700) (lf 5973286937) (lf 5973286937)) (node (lf 3473695) (lf 1153040265822011472) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 828746454143238280) (lf 7895891089861657165840) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 7527055302971760164908) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 1153040261392826382) (lf 1810643) (lf 1810643))) (node (node (lf 79790579942186610048679940) (lf 3309929) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540153895) (lf 5829873772398985314328) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259987013) (lf 918844282663174216) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 135251071254566) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956875) (lf 900827138058944536) (lf 9731956875) (lf 9731956875)) (node (lf 8707709976289488486540) (lf 7379409283991684235292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 882806692436803640) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856897071) (lf 7305658340891777351716) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516071190661) (lf 810742501865848876) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460773) (lf 8264916051025648255006) (lf 134702859460773) (lf 134702859460773)) (node (lf 186922882973764) (lf 8560172030501967134728) (lf 186922882973764) (lf 186922882973764)) (node (lf 2105569) (lf 1071971072335528016) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 1279055281468424204) (lf 6420178585559972954128) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12685058205) (lf 900814490990870572) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457315920) (lf 1153035863748902932) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 900803497552822404) (lf 3375481) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31338833174537) (lf 7526983234382605828120) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 96767426265100) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 118759604551736) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 783715955829489692) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403519221927) (lf 6715389547731715719196) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 134156391768174) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792662171728) (lf 8707691955289546227748) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 84022336846697872777953286) (lf 900815587817930787) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633258007) (lf 8264961087021922041886) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 81373255860236) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211529) (lf 1099008063799394360) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 13221798021) (lf 13221798021)) (node (lf 303139) (lf 6715389541134645952528) (lf 303139) (lf 303139)) (node (lf 614467) (lf 7896107279136445759534) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 792723704437309462) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772000427) (lf 7527046284777389129752) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 11007123492) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 118760544075846) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114910844559501) (lf 85769423708188) (lf 114910844559501) (lf 114910844559501)) (node (lf 1466419) (lf 7896017197248293535772) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 118756383326216) (lf 1712209) (lf 1712209)) (node (lf 134706416615604) (lf 1153049058962374692) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171532423) (lf 918844288233209928) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 963864884028997672) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 6125057699778824273932) (lf 6510288983) (lf 6510288983)) (node (lf 3277079) (lf 1153049061109858372) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 13355786375) (lf 13355786375)) (node (lf 88253503491431971867082756) (lf 810727105280507920) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 8265060178308352278580) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 118758262374436) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 963849490866135056) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577771) (lf 819738702581776408) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 16509747227) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 17181638744) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 86868935335966) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 963856089681149980) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027432081) (lf 7969741112153366380552) (lf 14027432081) (lf 14027432081)) (node (lf 206716105719896) (lf 8707836071577133973542) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 48929945329673) (lf 1008923977362178134) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825541145) (lf 918834384642424872) (lf 3825541145) (lf 3825541145)) (node (lf 6510288921) (lf 82472901722126) (lf 6510288921) (lf 6510288921)) (node (lf 3227941) (lf 1099005866923589720) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 1335431) (lf 1335431)) (node (lf 972878684850651272) (lf 702640709391581200) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 103366039781530) (lf 6715425585324827770924) (lf 103366039781530) (lf 103366039781530)) (node (lf 1728667) (lf 11812372500) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869320014209030) (lf 3211631) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88859811084653856798556166) (lf 6641530511643681980440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 8265105227498765598796) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 13288996934) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938927759) (lf 963853888912908312) (lf 96217938927759) (lf 96217938927759)) (node (lf 25841409253391) (lf 711654510547943452) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960662733) (lf 891820483057057819) (lf 130306960662733) (lf 130306960662733)) (node (lf 1648378493627318318) (lf 1098969579549671460) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 810733705035423890) (lf 918828892922937388) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9002857885867424759956) (lf 7527055295275178770462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 186922882859028) (lf 8560181037701221892104) (lf 186922882859028) (lf 186922882859028)) (node (lf 3219847) (lf 1071984266475061352) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 990895282651873428) (lf 7526983229984559317008) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 8265105209906579554348) (lf 4228243487) (lf 4228243487)) (node (lf 123709890961617) (lf 1153051256911921172) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1006739467) (lf 3473785) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999397) (lf 783709901133512728) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614661) (lf 96767426281486) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 16376070200) (lf 15503777959) (lf 15503777959))) (node (node (lf 1224988445433233416) (lf 878301993364799516) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131403384971407) (lf 8264916049926136627228) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040730823) (lf 81372987424776) (lf 16040730823) (lf 16040730823)) (node (lf 1666396741031313458) (lf 7305793448880598712356) (lf 1666396741031313458) (lf 1666396741031313458))) (node (node (lf 100615582834835) (lf 1008913530592428078) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 8265042151815214858270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 6051207673089068548108) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 7674737355146901635140) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1543577607) (lf 1543577607)) (node (lf 1351843) (lf 774698308261478416) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 8265060175009817395246) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1098969578610147350) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743115) (lf 702640711203520528) (lf 95117487743115) (lf 95117487743115)) (node (lf 1417261) (lf 6641611576436974796824) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 13153894427) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 17181491270) (lf 1925227) (lf 1925227))) (node (node (lf 7674638247921714299016) (lf 774706001822973982) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3691405331) (lf 7527091322972686172188) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192781) (lf 135249057988616) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798647) (lf 972874287676063782) (lf 7986798647) (lf 7986798647))) (node (node (lf 7895918115861830975622) (lf 1008916280780783688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1107986675685179542) (lf 819750793317302312) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6510288983) (lf 8560027917512914272268) (lf 6510288983) (lf 6510288983)) (node (lf 3391773) (lf 1153035867104346182) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 99517413499013) (lf 8264961079325340647440) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 1008905280094470196) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 16375906340) (lf 7315693637) (lf 7315693637))) (node (node (lf 7526974222789667537028) (lf 1008913528579162128) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511141) (lf 900803495874592792) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 828752501791981604) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930162339885) (lf 17181769832) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3556941843) (lf 95668450738216) (lf 3556941843) (lf 3556941843)) (node (lf 11363464596172608667668) (lf 810734797835272222) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 123709085556937) (lf 1153012773199069192) (lf 123709085556937) (lf 123709085556937)) (node (lf 206715166064696) (lf 1099005863568146470) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 10330573028832560988168) (lf 123156241973344) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416622745) (lf 918844280247222312) (lf 12416622745) (lf 12416622745)) (node (lf 119311441666201) (lf 101164599672846) (lf 119311441666201) (lf 119311441666201)) (node (lf 3211559) (lf 1108019663248212056) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597579) (lf 3391803) (lf 1597579) (lf 1597579)) (node (lf 1286299) (lf 6715317483540607893520) (lf 1286299) (lf 1286299)) (node (lf 499765) (lf 810742498443296812) (lf 499765) (lf 499765)) (node (lf 15101304989) (lf 129752305074196) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370119) (lf 3408241) (lf 110511187370119) (lf 110511187370119)) (node (lf 819750800901554310) (lf 8264843990133075312664) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852101) (lf 10402988040) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 15839133804) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480971) (lf 107212585173016) (lf 10671480971) (lf 10671480971)) (node (lf 11142112669538808283150) (lf 819740897712603164) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121509793800333) (lf 1044949473161969744) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 972874287541846052) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 1008900880973979692) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 6715425577628246376478) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1153035862943596552) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 8707746009480191049784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (node (lf 10551816850382935736334) (lf 810727101253877776) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17248493745) (lf 7527082325669036064814) (lf 17248493745) (lf 17248493745)) (node (lf 1153045214430691536) (lf 101165136543766) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 10920940896786378440712) (lf 918817891967893528) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 119311039013063) (lf 738675560972320788) (lf 119311039013063) (lf 119311039013063)) (node (lf 7584161893) (lf 114362363281476) (lf 7584161893) (lf 7584161893))) (node (node (lf 79724190736521) (lf 918820090991370268) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071953480082866318) (lf 7379481341585722294300) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 13624729743) (lf 82472499068936) (lf 13624729743) (lf 13624729743)) (node (lf 16577880275) (lf 7969885242734605287460) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171548823) (lf 963869282075697204) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957911) (lf 918821192918990878) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 108861046964236) (lf 135804116164759) (lf 135804116164759)) (node (lf 3244303) (lf 7969930296323065118788) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3490133) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 7895990169053459496976) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1008901981559586862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 8707836062781040951318) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835723) (lf 89619861667856) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403915789) (lf 783709905562746904) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 13959913552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 16376266832) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 900806791725080606) (lf 1204243) (lf 1204243)) (node (lf 16308936883) (lf 7527172387765978988572) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 6789140484234552836104) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781975) (lf 140749300875302) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551422750854) (lf 963882483530252364) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813337) (lf 1008901980485435432) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 1153011673955860492) (lf 6510288969) (lf 6510288969)) (node (lf 3522845) (lf 1153049061244076102) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 1026919682631049378) (lf 8265042144118633463824) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490512007) (lf 900819988549009462) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 101166210285606) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 734172511369134104) (lf 1171471) (lf 1171471)) (node (lf 130304812916909) (lf 8265105198911463276568) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162573) (lf 1071946881670430756) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 135255903092846) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465157) (lf 112163272884264) (lf 29139004465157) (lf 29139004465157)) (node (lf 99517816152213) (lf 1008893184392364062) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 134152230862856) (lf 1728595) (lf 1728595)) (node (lf 25502253116) (lf 140753864278054) (lf 25502253116) (lf 25502253116))) (node (node (lf 119307280507029) (lf 5829855753602429288464) (lf 119307280507029) (lf 119307280507029)) (node (lf 499755) (lf 963882476215304232) (lf 499755) (lf 499755)) (node (lf 119311374549144) (lf 127552879132686) (lf 119311374549144) (lf 119311374549144)) (node (lf 3424553) (lf 1108019664321953896) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p37260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44b63088544a257114c30e846e904f10244158826902b22d440a512988a61a2c237512786160c4c16680f68473087c11c5125817203da891c25b059a0092884c05b221144861d38298906f1eb43c9c793106e11da88fc0170cd93fde3518477889a11da233c45308cd3ece7d9876d1fed4476226806708f1446e1ad8416a23301340ca511784b21ac433651158fea1eb20b7c16f0b66162a889c6b100da0a8a888c06921b1443e04987ed8fda443645f87aea2171fd44455109889a11dc0499107906e22f43d6510585960cea881c58f2203231c42dc8b510b543fe390812b0a8d43f622984d30a1f010c236450d8cda1cfc30d42ff8d0a1c0438182ff0a421e0c28690fd082a1d442878cf10ed2335287ec68521be339287dc4d10d95437e35286cc8d2b1894461450f88520e2421f830885ff1a1438087030a1e43b434a82ff05de105c39dc73d0e8d1a5634287010a1e43b43c190df0e060b5c39d825b081a0b2c17984eb0d29230e3bc87a191861e8487cc8770c6143de3ac8dc5918e22ce3b987a38f4622ca34ac5270c3a1d443a3844107e20da41c590510cba0a8436685fd0c061664244847d0d29117e225845e88e7113423946959b8a385c74a8e651d4a36ec74b8031089619cc127869521ed37166e28ed11d0e39c47618ef5089a094435080330cf643de13a847321eb1fac879c8bd106d43c67328e9d055a39f2877c6c31d3943b630986190a4d1cee28786850e061cec29150eb849e09c239dc6850606105c39e83810e91148e21483088a1f1a1438087030602143c2918cd30e7543a65078a09035a27fa873c41f0ef5439603d8546a1bf1a143c190df0e8e197436690e399e2338c3b38ce4a1bf1e0c34287030a3a197439e8429082e0bbc36690dea1c3112c33984a108bd437e74d8e9d0ece3a9286ec4eb0a4d147634287468a1b1a14286851d0e771d1c39d861aa1b70dc433a803704e5436616580bd025503f60b3819481f703ec00580fca1af156409c50d58ec61e22869c21b086a069412150d18846433e37c877ea19b088412550cb85960d1419f50c98bbe18b2863c6ed203543163c7878aa17b18a410d81a7048242ce2d5819d90ce1f920cbc197001a0672059c25700821a341c48282816302cc00480b0a15701342344e818b0e14e42e247978f5e1e5600387970f291f4e1a29054898322d43e940858d02119a040c05700b2016c02a8053010237e47218e971d020cb412c90c31da2021435a8ed50ed23aac1e1829e810b430c7688259216a0a9c75583cf0ed23b52041c67504e1020609a805700aa020472285391bdd020609a805900aa014c0408e991bf63a0c19686b72186423c85a8edb079e3ab43b48ee0810304d40418081010a016402d805500a6424c85986b7215642d42608539218642f46ff44c18d6e42d4855832d098242f66fe876d1bed42d612c90c4a157115485544c184b21adc1968dff098242d485e50c587860a9285ad0b50549430e12c86ab0545430605e8333025542fe33f86cca17b115426086a9090d42ee1ad83d2a17301340cc50b782ce076a85ac1c5157942ce29c8df2912b22f444a45bd8a6216f430d50b18d1e013c235483390e620ca857c8bf0fd942b639c8764a15716dc25f84868fe705a420b479f8f3e1fca060c225018142a61948416a13714045fb47e98c3a13ac2b685268f531fa431987a911011f8684d87e0a14f1ad43c650a58d6a0a92851c259054d42860b681d4a13f059c0ea509d8aee190284dc8cf10e942663318748a12f14ec2a18ecca12b41ec31950939d3237d429c8e96849b0884094824ca0ef087c83b50918e421e2a847c2590d6e0a9a846c42b088d422e21484448f7322b43dc50898f1e326a83ac21f20e9224e4568892a10f1ce43a350858c3a149a407c7a9101d420e45f882ea1031adc152507f912622b44184863919e218a83ec7d710ed41ee80b8876a0f3218c46788c090d321fc43448678f46219a40cc86910fe206283bc62120eb10ac11c5073906621cc3f850718852412a3eec6210fb941be41788bf111941b620f877ca0d71b6c3815069901a22d4463506785960cf236ac67f0e92197436546d38da6194436a50659d6e3bac3b68ef2a0c70fac1308e66a0c31e9c465505f81861b8c825505d91861bbc3d0889f0e65416e0448d449147416437788c90e5e1e963d288a2a0b310848185057a02e414a82ac4290881414e20e877ca0a30fdc809504f81de08e2826c25b04ba105a825c2cb061d41263618730a08f0ab473c504584220dec10a47ab8f5620441db50438f4a1f1409c47d7918a1f5a820c16f0495202e462880aa07f115c22c861aa07b174c81dc5810b2540e62c085aaa06f03c413b8310a06b0f947575019a0321cca819c6ef05c940c6377877ea05f0d6c165842d082d08b610c822ca05b10bc0c68236a05708e411a842f033140a61448e7ca04f0d441db5025844206f412550238d1611b2810c7eb0feb22f43fa48838f26220c3274809914a202244ec325113a20164678804a03f059c012501d8442093280dc72f0efe406644f9017918a230a80ac8cf0fc1404e2138440a02310b4185500f8c9e222c45e88828fbb087c079843104711e9e3d387dca01b0864063822f201704e4804c7d7118a1f0a803c6630cb6088412581bf037a1d9211bc21f046d) (ReplayFast.packedGroup 6 0x113423d481b9056206a3efc82b0fbd1f1e41587c6904721fc411416590fe059242fc87f10f9213e43f885e905321fc427479d90521e723d9c8290f651e6e439879a907f21cc41f484d914a2132423c8a5108d1f1645287c4908b22d4422480d916a20323ffc8b50ffd208646288208f3323143cc4849918a2122436c8cf10d9209646788249023233c4084855915a21523dbc8bf0f6d1e4645e87908e6f22ac39b486d91521cda327c8890c9d21ae443864e8c1b21bc306482590d61832411c8710c192086436860c88132094204481f904210223e4c82308111e6640f840882cb1f240b240078f32001a3c8c791000d1e6e3cd80068f3b1e7400351718d0a45c2915c6630e0546ae03091aaa2fb082c8be515f80f2457a914c20d073946460339190a2c711548b151a78936469a8a1c2572285444e12c911284e319e4138416f88b205ba7fbc0671fed436e15b90daa157114c855408588a6021285ac0772169430603990c082e7088c0b942d584b60b52151c25905450a8612c82a08467087c1194235843e08d211dc21f04750a1612b82848507095c141427f84ae09fa140c25705010a7e12c829e88d3114c234446f88a611ba243c455090d0d9e12e83668b1711642c5427d84ae09f2124c2210491489e212877c88d7114c23550a580ee42928f4c6b323d1463e03b918ea353096c8d451b180e646c2847c07b211d42c622990b0a44b1454235522388220f4a910c0250cbe0a8a90fc1b5004948760a580a8862701b412c832d05450c36186840d0625486e3088548a4331a2c2875217828a02a290ac1452301484e26384550b6a458a908c6db0e01483e3088546a35b1a1c8d6520d86d20662905c06d23351ff641487fca3830ac48e05209816e041a903c3bd082d4816275852aa217442c36451398d2e44e2852c259079e42928b9d1730d91480e3ca8838a40318542e551ff862a04228fec259078a1ad415051fb89d61512152c259054a0a8c1de90a88e131884384519b84b2466a42cc8c510b147be22691ee8533094414c51c184a21a648e051a98dba46a28c5c25123560c748c548378d2e20da8fcc12f01250a9e03b8259079e0a9a8fbc685210d47d634b8476a103096484051f3805607bc04a51f1824200928f7c59f08f142061e19080a3371ad48cd48918f66224436451ed8e421e328f5c61d23c9477e10391dea2bb01e48ae51e988aa01e42e084868ff3018c3fc51e7800a04228f2c4eb0c35478e11e81d68f7722f43dd4899915a22628f0c20923bf00fc057518d8d024632236c453009211b240ec8cf103a10228eec1e10bfd47168e291aaa3b7475c04851c98b3e47228ecc67d012d19263248476a3af1ecc414884108eb113423a51c9889a0abc35191c923ab0e948c851d3841200fc055518780ce461c8c851d184b242028e7c1fb015d46160339184a30f461c3fe51cd8cfe437a8e5c45308d947268bb8478a38f11dc8e2c1090f7e20ea8e1c67f233b1a9c366482f905e22fc033919ca3431aac26a91a08f9722f43e5464b8c9619248e0c3a5053146fe30a85c2a35b114c02491aca37b0cac20b4385870a0dec20b5185a30a45dc04c518980b6462404a51bb89d6152204cc251013146e636c86faa36f0f0417e51b58d021b32125c24b226946ce0b081b0a2bb1aa422a84c522b946c619690c2a35f197c3308024a2ef45dc41f51ad8a4211aa8d5c69b08ed46a619582ef017a0b528d3c05b23090f2e1e58416910b22fc442864ea34b096415251a38d5212ec8d0c6810da1467e1c5874ca33b20e47fb5121a3120242350c25100b202663509120812f1b6c3824001812e000404c519b878a0a9285bc1fd216d4636229918ca2df45bc38051998236056a8cbc7d70fc546561698416a21b4434417518d809a46328c9c6ab0d99464612886a30531463e35590b4a31b1344236518b907e45dc14b51898f66461e41488411fed4616226869f0b3a11e28c1c32f2185460610680b0a047002400c902285fb0bf41768416a2ff420c41c517d801200548bdc38b033145e63b286ad218945de43987fa8f271e4c41651758602148407c45b38b66186a8b9d0f3111508c617e8231228145c6381916f8cc61d1a287c455097a143a8b6c60308fa17f28b5c68b21f945a62299022a2cf02543d8c8730f614596101806b015d458e359806f090d458601e813f2265436e12790da8f7f22b43df515f8cd219748aec5b7090d456e006800903a9456600481d6913709441578297222a02523fcc25102c207941d2829903621fe43e7c89b0f9d0e7626e80b087330e742058398a2af11f42e1508180f642028aac03d0152004c07c41dd83ba38640f78eae83bb07b40f98e1c83b3077400a81d8a2a7454c8aa8e71056a3ac28aac2b90576399a8a9cd511a8e0adc6a0515184ae011c13e475189d6151a3a5c7510caa1d2a384c01b01ba40aa383c7090ca61c1a8a7c64309b219128a6c0cb21a21be48a5c2e522932324401c8a51005451e2a58545017e04aa8a2c2c30649450e3478284a28302e407a513f8d161d2289ec11f004944ee0b381d696d3032c5b448919052224289cc793111509c6127803305be09c289bc167033144d605c812aa26702e407c4f8fa09a105c3a083669f1b3e347c787231f15410611090410c3544c612c82a78d6a0a9a897c61d0c81)) (q (ReplayFast.packedGroup 6 0x20e441d884121061efc3fe8dd702be2574083810b00060c748708ddb09f637646ef82ff1bb9068e0d18f1109a63c320d1c06108e211340358887091209443518ff7107220ec42087bf0ffa375c0d184d31ba2057c90441a3834638a492b48c5918a3c3c2638f10918b231441e806b04a2017c6ea84c71ba63d026eac05f04a23d0c4ae8dd4918b3cac26388c49e573cfc25e8f38907b122410182011e863c4492b8f2b0d32017c3b48f491e8e1e0c7a288ad063a1c9c79f8297097a1fd441e8f38a2e739c43b68bb51ccd38ae8b9854a9c4f39cc6d8c30122a91e5618a834c82bf420c02f8251047a075c0ec913b02be0e7c14d81030f2a389c6e880391b61389e04c80311c4d374e4ae8dd29c5301ac10088871baa02dc083823d03ae44ec0af917b1c51375e03588871bae02dc083823d03ae44ec0af8e2b22f700c43ce51738f0639e279bc68708dd393e1df81da9b6f018c8e04bb5887e39ea4aec44b016e026401a882d0f761e44083815f23c5233e73391c11c7523162698f3690ab17bc2eb8a0e907b222c92247cf88ee1c9c8b947bd911615a68798ff683671874292410982ce04248c341a39e7e3c446ea805f016e04c47fb918710760e7c3df81d9047a041a084c39f03b50016002806d118a02c4057803d206645ea04cc035247100163698df10132233c0028e4f118a43c40d140059cc639b404c88c5119e0424058812d0f7a068c0a58e6b0ad201747fb883b107a1efc3e78855020e042c00280b7051206cc2ff8db690ab233c73881a70d86324a2b4caf30b3e39c47318e6f1fee20ec30088550d8618ac2b447bd813238ea084c8cf118a0264736806f248602c4057812d004e010c01e803f0211068e124918a8213092471d805d02121ef45da895f0346257405b8db88f7b01747388e630342069c6dc8e6904a2274405b924a821301744868e631b7239d493280b7063a1ef4084518b957a2fe40d38b789e773cec084502b80861a0423548cf918a17fc4674e538d4e1b42467ce6d243a01bc815923c918b233c8c58e53118a0264369803d247e48bc920c06d015948fe1069260a46710ac11b48cf8132394c8c588cf118a48be0a58e64919f39b4467926324ba32442b18c92a31701bc8b1902b231608349178e66a4630d740b9518b80de40ac8b1923e9ca739b4729923124be39b2729ce53118a00f43a884689ca7231401e92409ca3462c78d48c59cda026492a88c5041a499c72892331b7239b492a88c5013208349338e511cd213f4729524ba49648e2729ce6d2492152c90790dd14f6026c0ac8e671ce22fdc8a682b11cc539460379163205640cc1eb8e511cce39c47298e6292bb041c4ae8f3aa4cf48c492fce6b091639a2918c06f205639a42508e709e771efc0034f33a2fe11e2462c8c52462499a3c9c03524721a5c3c94e5580da4532462cf33040e39b49248e5524aa231404c854b24c6399c04d8159229a497c7314f33a4aa3cea72ad25522c63cca729c3a505622fb2728ce531ca21da472a4f339e76081c7994f3b9cde38542c68e68918b2314037902b1e763ce42508f42a4cf494c9264db79b6e167c6ea526580be094470a8db91c76058401880b70f29498e92e8a7ca2f745ec0ac525d9cd639bc2cf8e3aa4ab495492e52619cc6399c92fd25f074a38ea92fd25f056239c292fd1871cd54976021920f239611a492dc68724094966738876d1ccd495e7958f4305623c4292ac043248301bc920525380de40aa928c6a50a95493e34091caa49b21cc2a5523789de0302916c4fd08bd1926324845e8133026491652358cfa1b3a04cd24d00d602648159235007a48dc736524d80d6026481592350086003473688c50406413a925c7911059026604c922d80d648d4006904e813348b47369235001a010c01e8099246f080c0509237249337c40988db8a46f29f44678a7f0b9e39ba916d235001a01ac82791e90402080c799d22d1e6502660358f3b246e47a4819904f0402080c79580991e85491e8379244a46f48dc7a084a11e6d3cee255849f1e75491633986c8a4871abc2435241890e19448e55235a46a01ac05782011ccd48fe7388e6f0ece39e291ece71095639ba799cf2b1e661d9c796523ba2ee464291cc4fd21c148de24a848b1e7548d60359165245a40ac919c54b0d4a1b3c918c67f1ced47268e48ff6a45f39c43b48e78a45b39bc3b68e70a44b18542a3521d9cde124c735521781aa00928ead01d2275472642087fd052d462e79082b11e1145ee2a5914d865e381e35882a2918b231479f848b1e71231624f84931e6d026678882b11c0e3d0c7888f4700be231404c504fa03a075a462c69900be1fec41f88c51e7e125423b50338d6e121a815c6a9090d40360818794919f483c32048c5a3d21da47a348bf8d0a1c0244dc059113522f610f902a916b108480648ad8d36462a455c067239122a6211914c85ff1b6c17f48a5884640ca444c4532449221e01e921c90ff01a490b487d841645ea439c6a50d9d192e031864a90e319f43664231828208c2437c06723a9020e1278082847f086c11f424584360912415c621209d09d6127827484df093c1374273849e09ca117c219045d08a610c82288457086411542478436091a121c21b0485090610d82408537094414d429584a20a5223cc44d08f10a5e128829688f7) (q (ReplayFast.packedGroup 6 0x152a992c6b105414c76218931ca6470aac7ac53218fbe218298fd0170ef94c7630f92baa633039c98c531b8e963e6298cc233061e0c240c59314a62f0c2498ac68905054c4e36182891ef14c461ba880d118e1df2987c6c30e654c362ad930b8dda4c2680c8778a60f06341cb530588520d14223530385120ed2980c5750c8d4bfe2ba8644a5fb17d432152fb8dda1de297cc55b218d4bde4048816a5eb232c42f862ca5e70e2c3a552f1a2920b823e4c35105121f244048320a5df175c31a52ed82f208b2975c41f20da05e48348374a5d3405c83652e787364b96208830aa5c71e3c22352e18c0e141a96fc45d18a54b7642d858ea5b70d2422352d98c3e48ca96bc35110394b269648504a5ab106c06792d3830208a2968c11720394b3e3c7861f085608e40a78446a59b1aac15052cb8f46231a964c84d0fb54b1e41488caa58b1a3413f52c3a0a64b0646392bf8f461dda95ec8c9109a141a95dc0e704714ae63eb87d0a56f0c2495ac2cf0e014ace34287490cc61c02958c3f120254abe025827ca55b2e440678b16a5571a0c13f52a98c3e41d2953c27f04fa194400482a2a54b187c11c52a387ea111286bc0cb0202091486b87c50fcd4a8602c849b0d4602548838478a53f07ec89d529d8d064a6e0208280a4a71324929501f80e2407a94cc6a3052d4a5e0b48366a52b1b7c20b4db980e636e2949c675005a1ebc3d690af0fea020c139852f08360b0c9484081812a020400052918d320164297829906a210cc947c32510121f22946d1092513156c944528b89a2472a806c12d2211233e03988ce90031a0c86f464d903a20041724295808e0a020d7c7ad0f961fd43d7825122fa0e940b0864d052a40340d75289905e117a932c04b24c9376e33d8ddaa50f1a3c0278f2aa50b012c34683910505169e43285a68a3f147c941c04908d14a0625c8468a4ff1a3c027846e8dbf1b7c16a527d805e0252925c32d249547e6014805523f149ee0b38387033149e626591caa4ef16dc25c9032a4eb0e24141489180521a4c09a87271122024a939c68f009e472a938c53124df16bc30d4ddf8092377a936c2f1082d1f3e34987ce91131a042668888a4d7013c79c5269809a45a2444c0491111499e25d91ca8a7f14fc30d52658d06498e1c38282a4c319fc365525f8cf6117a916c67b2459496634d9258a4bb13343675259805204d4884525789da1b8292ac35b07a9492e0a4834ca493122436952478d3a0a5a91fc5690f5943ee34090fa97db0f5c1d28beca47b01ec15251158d3a0164099831d0126445414b523989ae1b4a917c6a90da31314368521d80ee3ce2906d209054a1944141828123df0de48f7520985ee0e0c13e52038d6e0a8a8f7c2eb082d478e014812f238301548d5910701211ed603680ae8f231e443da80d2a317117c83786c8a30f00e41b88272a2fb018c1d28298a2f71a3414151738ca20a02870c6a90da1428e0dc81729e8f01ac10080ae9e8b1a0c140450f8d02143a7a0c5690fd51ef63de86c89e7f45a41cc4f398d561a0c795d1a505460a0c81782808f731a3c14140078f72001a793c68f05013c7672a854a9e1f010c2344f0d85f20a02735c161016e00c47354e7580d608040544e6b889a480c38a4e69808209f23cec79d108211ea71dd0af07c209ca715c06d015138a603784c90159389e02184d5015938560c6842f0c4208da6efc51508d1377601d86750d92223484190af08be43ac27a82d722c1376e01d920d04e514be34c82b3052d14a629486110a5d36e619c86b12145233e19c8e06913300940e3812a90a3491c04c41af82c207940d7471580ca47ba36ec3f50881000e0018df085eb0bd436e80ba8acb00d427e85648d3f18c4324c82110ed15962b2885310a2420c879864885a70d6c1c941a38d6a0a8a0afc335082d0016169866c8007000c0028e6d02be068c34f8dd71ced1a7e0308489241639e434f84771072420c0368e71119e39bc269820d1cd202646dc88871cc9068e0af80611cda11c400180051cce1c5426e8e6f0ed6068a38ace6700da122473886970ed211dc73c8e7b10761ad43c188991cea1c9c38a83150545375e33f91929bab18642a34dd3a2fe46aa6e8c65b0e012ed636f80bb81760b524aec4f71041057e002895d02bd233e4678e7092bb0014001895d1e3a1324790876d0ece3c6c9058f2692bb000c036914d12ba152c5da80049b9f13dc4124bb5899239c24aec0030d72233e92c8767241639e2462c5ef0bae2c023c9c6a510e1000e0018e648217188491940039be2001400184dd1cde2ed400280030992042c0d1ce2b1cf5042e3b58f31239a152a001c00522e6000c08581a31cc639bc738800509a612247368ff710821ff441c8061089a1e4c09692491cd238ec462803d110e470400a8e6710fa39da3c9c00509a612247368ff71072420c73480990f26052c6dc4793800a12247fb883909a639a422687931cce233c01f80a922fa39da467ce6d118b420c9328e150072438427a84fb1c4d20f627d90e08f270ac48c383e71401068e731806109123fdc42087fd1cde08344678e7082bf057c737410b800a042c0afc4c71cd5042e8b98e6e800745cc00284891cda01ac41e88872492231403081a300063c4c3c98dce8007001422d80611cda113403588872492122412886a31fee) (ReplayFast.packedGroup 6 0x33ee65382b519f933e60e2821299930894110832d0255331e0fd80a8997f0c0407a4cbd8d120c141404003997e000c6608cd08007000c66a82a91979330e66182b7056233d2661ccf7055a340265fc00319aa339415b8cbd999e32bc66940038006083465f8cbd2336438c660c67d232532f60018201041a185c6608cbd0cfa13247299252998332f436984db281d32fe034806d00de32fc65eccd3197a32bc6674cbf8c3232fa001c00319a532fe3c9854c88d705142a34003995e000c1118221199201ac0eb81d5078e0f0c667846b197932be0208d0288d71b4c30b84c909ba170a001c003004e010c020803d007e334c23586530cb632fc16b86fd195a333c66c867b195e337c27e8cc104ea1fc4419925f013212243678ce499830da49598cec997f32fc001446b800611ac65fc6190086184c01e803f19a632bc65bc5270e0d32be0a88caf01611c1633e90e088d7000c0048cd3007e0104021846b196e10fc98282a30162333c38284dd197932de23586510162000c01e803f00861c048768caf89b21c166578ce288d70d2c6694003833e1864309846b196e334c43f8cbf015e221c05491af1982000c2938cc30e0a0d1c36691af054632f46674cc384460894a0a40038c2e13542699411097a171412c8cbd0005330611182250cca199c0124cbf80de334c43f846b1ba932f666882ad19c932de6818cd288d711ac0a88cd2995f32f42c68cd888d711ac05880a90912136426d84c300a601a40369403198232fc3448d0305020c146578d1b198e16346914caf84a21a6465b8caf1a1a342c7358cc2997f32fc67c858d19f60ab46914cf999f20ab468d4cbf998e0ab465f4d0385f64e5a660cd051a06163466052758d1a49d2a19c6830d9d1fb63f690daa86329340678a68a8171a2ca055021a04243aaa17c49108ed05360a6803d015950b6111822504b201ec012542ba29a1522887d10f21d550a630c8225044204ac198854480030aec0f48000a8370cb4039914d2835509e1558092a84b01340cd542387860a7aa10d2030a8d507e66882b319c9507633882b30d91506e30c92030a895066212877ea40701ec9014891895e19d415c8890a4b3125c92c48ab893622aaa0bc1eb0b3e4a82a0ac6570cb20092235c6870086133c235541388aa1512a08c223044a114c0218024a81f1864a06c7930a89394e72985c6a817132c2335409844a08842b9812a850b012c14253ff8d0e4ffaa03c4cb27fd471e03091c688f3016c23c43918722066a88bc6db222d50162b9815ca807088c10f8194a8031a1c23553ff8a26119a9fec223044216dc0eb446b8a2611aa9fdc2af03e602528d7c223044a46ba9fcc67d09ae1b2a9fad3f504e1023e02b81e3011d4fde28084a908bd4fd63f887b101014f5e31393d6a36716641cf805703c646ca9f9c5b507a94fc622a854ca7df069c12052878d6e01ec94353ed871209fa9f5c0cf045d4fa60e481cf00494f9e30185c8850b0e4414253e588a6115c292500f8eaa1dca37bc6f70dd2403a9f1c1d121991d3632e86510e994f860de8248a7bf06fc86653dda7aa4f6e83e8630a7b318d409c88818f8e22029ebc24505d31f8431842e385d20ffc1715201a40215329eac421018e08ba9e9cfc11b3a12447ea500fa01e1b229d2c3ef27494f4693785468b6316c430d53cf8b0217542c950cfa57a433a834c18d07310dde8348376a79b15bc86e50998d0a426438142858d1a0a129e5c4850a994f263908340a73310bc9cc53c7a5ea43429d4c76327514f160e18214a7874b2c9ad53c1a02e489a9dfc61f20594de621186ef0ef6231c464880d10064de29dec78f275d4ca61a89328a7771ad415053b9858622a29dbc58702e54ed62428750a76700fc05653b18ada1902996c61f085608dc3c7932d08894ebe21383f708894eb6039829ea7570b0c37880cf05c94d5e9ab88c6a75307141ea53a787d64de29d2c6c30eed4e8e4068372a7431e94399539f883609841f58376a73b13cc060539b869211029ccc18d04654e5e3448280a72b1bbc9b6877ea5ab108496a87df119a433a326c2c30c994e4e0b593918e7e162a967c61f259e4e129c7c6c31f294e368a4877ea7170f0c03b909ea713109c22253879b8a489a9c2c78f0c894dde0619376a5ff187c97f538380ee0a7a9c0c68904fd4dfe144831ea6fb41a41b9537b8a0e181c316537984c20b842038372a6ef05d411953758ade05629b9c5cd042d4dc61a883e106e54dbe2158444a6db0b0c46088c9100a200c3d2832105c20ab439642298f4e08a29b5c5e10c594da60749076a6cf17a43b9536582ea164a9b1c34920a14d862f08592a6bf0b0c172535d89d614929adc5d30ee54d662c085d30b554d5e42d8592a6ab1d641db5353833e16aa99dc4f326754d4614e83d0a69f1e6c435534d8db622fa9a5c8af0ee94d264669226a68f217c45c534586a20f8498853438862039c119818503164aec308809b004a448c98c8145018144be2bd912ea67b038c99e534185960d1c99fc11b0e420cfa99ec0d700494cee08780c0a6730d6c1cb5337904a216c27bc4f70b1d4cd634391ca901f203c43053338ee64b2c3be52c7a58e140a998c6c30ee94cbe0cf8210a65b082c321532b86a24c4620f9310a65310d431481ad0eb2091c1db88150fc94c9e150908f0e36)))) (q (q (ReplayFast.packedGroup 6 0x4f549a4c7df2691439621190e527a95236310823aa89b1d84a26548b831200926f9c6150a891cfe19e9481067d13be217821f06b637ca276c4ed09de0b522ddc78d0c361acc39f85bb0ec937ce3b0875d000937c66f98df1055a37fa002d04d000a105aa44c0471e89521e0239140a90b0a1c1dc548380e6466aa40c073234951fe11c8237008a44caa3ecdbb1d3204c46fa547b826a36eaa3cc35f082d51de0d6823ea8eb195432887648fdf224c3f7541388ae504aa39cc011bb62c9aa38c279061951be05484e28e23225438851ef885a47baa36c01b03b551ae7fb8ed6a8d346743c254678e8e3c12a32c6ed1df9518e31082390a363a62a30cd451cfa517e036829ea8bb405c3bf545b880e0c82a2cc0bd05a9515e13b830ca8ab0de420b5453885a1884079823b28a30e1c186544f86f20c42a26c75d0cd9495e1679256a89715ac29454498c520912a23c56b2409511607f901ca887069411f5441833e084a786c0471e1950fe0d6943d8c52090aa1dc6ed0ab64064a1b54398c2a1492a1bc6ed0efd50d63858320a85f11fc2a5542da0b241849ea542b8dde3bf2a0fc411062150762178236835f018c0d750d7886e435a944c56125114d0e9259342a273122c89c456589161592a07d3df281d0eee24783ba9a3b136c68e4d158d463452687c4951a1d506e34c941ca7f701649fd53f580664fd291ec6b72479471603091c48f9f12543e7485189422142384c00b0e11494e2759252a30f18948c353ef80b650ba9bcc62927dd023e015808ea60f0fac9bc52ed885e4c1a92ec41d25d902060148080a45b1a0492e5175806648b2727c16d1c9d0876024917482cb08740b2541588424faa9fec425045d459e30e91669a4b01bc692525f8076497a94cc06725314fb603c93fca7171a349f652bb83fa4e2a94fc06b253d49de21892ba9f6701e493b4231808a08c27d2cfb30ed21d9c7d2482b843e20aa68fc68b1a3d504622a942c9e4f013c793502b89aa40aa819c07b2065450e0279142a81f1e2c3c490250d5a1d92a06c5570c65501e0bd9403884a08b2a00c4eb0ada152237bc6f10ded4b960948248a4b71acc2dd8486a4a7496c293524b81ce4e628ffc6250c61479e0e88248a16742cc12151c98c52069c12151af8696111a8d3c1192039461e2e79038a2ef06f41e8516f885a4b941ca516789d615b4295511f8ab604e2885c0c9084a08bc3ef88cd0ef943d6212822f21cb1f7c871c8cd0f01438609c87c10f86405442492e1048941ce03991309a5f34bc2a44e6b8c4208e2729c7a90489376e064822e9a5f44d403a85449a5313ac30d85110a910eee01786970bd202543d690f30ba611e21dcc3bb08060ee2297c0590a5d3496261814c9a4742bc6ed4d1f809a11ba68ec6ab0d9d346e035816703f6076a68ac71522ee45f2689c68522dd344634394069a1f019c3e74d0da2160a5a684c56b0ea1341666c8ce3091a337267dc67b19f533d60338cf499f700ec67d48ad80ce22b2680c03b24be13d48b74cff807619ec8754cfd8032447a67dc45f20e643aa665cccb03da459c3f84cf58d464722666c70101e21c0a665c67b230d33266648a0702f62872664c18102fa27f23e5c7eb0f9606c2662c687009214842374477a1ea11da660c67308bd32fe3b185ca997b12dca004cb9a12a1dfa001c00319a51eee0238cbc800733a43dd8cb900061c2c3c64cbb999e0aac6684cb98cfa4672001c7931982000c33e8d0919fe0abc17d8d1527da34ba65bc04b1a0532a60278d028007000c33e8ca78d9a19743a34003800632a23ddcce90006329c3dd868905f64fb465b941f195132de67487bb194e340c004919b196b45343c647bb8f7639aa658c07319911eee0018cf719721eec0048073196a32dc096812f197e32c265bccb7194e000c67b8cbb199632e469187bb00f634742cf849b19fa00b40f5805723b51eee65b8ca7000633dc65d8ccb197233f40168d2303d6015c30b919b1a52171c66287bb0f5a0244244849b206634723ddc5a103d6015c87987bb0f96469c68e920323a20c54196839f196a479c0d84cc5800633dc65c821f025a332465a812f026632c468f83010a3603ea65dc2230c2e088403b90a5078642042e181de99730ae46674ca7800632e46538cfb1ca5329e6528d05194d32e60018ca3196e340c17d804b008e0024013804f229a33349258c9f0006328c65c8cbb00aa33146918d131962346c25381f3016e04bc04891c10f5a34743dd91ff2405331615d8cc51a1e16346884ccd994600248a68d0c994734046538ca30562329265dcd150576349265cccbb057632e2650ccf51942328c1548ca4996f33340018619196e438c33e90e0996f18643098d0305f6011c0278cb6a1c7186467b941b285618648728cf6997f087c1128cbe99ff34241558cfea1c348bca064d0d8c32506c2a44d07809a500a67bcd071a1a329a666ce6b199a1a2417d923919ca0aec66a93ed19d9333667b8e6a996b32ec15c8cb49997333415c8cca9cd7000c64f4dd5887e33ca685ccd505763392680cd0b1ba933de91c8e6a99eb33dc15a82af19e933de68082ab19ed39ae66782b919c9394e68982b919ed33ee15d8cfa9a0f394c68382ab19f9394e15982b919e9375668982b31a01343665182ad1941342e15d82af1a0d341615b82bb1941) (q (ReplayFast.packedGroup 6 0x30149e08b27296a2b0c2ee90bc826f06ec1d58137025a0ec46258baf15da040404483ef1bee351ca4ac06929ea02a21d8c12d07ca0ec473f828915ba02240d28d471c7e01ac8509508a23f1b3486f86a70f0d3ad60ba8392826f0eac0dd8eb5223e067c64586c3175e312c080812d292a083caa2807f190e04dca605545842655142fb86d31bfd52560ba812329295516109820f0bee54ae03480ad29eb002c095511f975e312c0808437047e1f8c3f390171012447c18f83ff0ef9447e5d78c4b086e040411f8c8b0d8610b40968137055e0aac6fb8eb11c7e399c038952b04f20d7436690df29ee077a09bc7e70f8a1f8c80b813701864e649138b5a9d6b547c62f83e50d863ac475a8eb7239a19fc3c6875f0d993ad662d87591d6a3ae2746c4db0da53a2e38594f48763547c5cd43ab837610b409694e917e62dfc1d58ac3034a0f9c71f8df700e24284a9543ab885a11140dd8b7f17e653a46048bdf075639fc1d881ad07523014747875b0f063a2c74691f70e8e3a2433f87231d0d0ec6219911f047d0eae5bf821b17e62f7c21994e9025a551411f819f07620e9466a8df71d721e0c1d58b27031a4e64107806904950eae5f98bdf086610941d595479182489aaa2cc09223f1f8c3f390170f8a447c9138b26aa871b04398511f8fba4e6460080c3223d54ee1f181a51c7e351ca7fd15b00d602a2a6cc58b0c3540269fe9009026d271e4e382b5055e398a4e3cd430552350223bc47705620abc6a844779d0e0aec6a141bb825a08840dd835b07a245dc0e89509051f10b41ad94d707a611143b08783209a105c17582ef072a17f414790bf22a50a3e561898718123014a2685dd0cfe0a367738ee90e463b920ddc221051a11dca6c89c9138e322ca7f90cd16b61b0c0dd81b5084a5344a1d8c83051e53f2a6cd3df2a3e317c62d83e50d861d6475c8eb11d6b1a9c3b286550d9911de1468983130e0884a7f90cd203a2c9c0dd81b528e65344092828f882210b413b94c901e20c44342873a851b0b5c1b4812d1d6a2b745ef8c4b01120f8c6a38e7f01624334147828d09125424035835d015254c401382770086399c754847d0cf609d423b8eaa9d6b54ec75a951f15da02241f78d469d6b10b4222953b158630245f983e71a8e022c5fd8eb5164e1f7460086ed1d66344c75b4eb5a03a433460494732a8615ac75a95451d5951ce212822728e64184a6c5545826a1c946de83011d65550e08f8983130e1e0c29d8eb91d5a1d6409a855b180a36f460080f127d10dfe1bf8416aa830d7420b553b885a04b4a9d90cd00d602a4443803f0466547c5768b5b2a7f489ca9ec8cb0f4e501aa9dcbf3158604b40588489085a0b5c1f390cd00d602a44438277007e010c1198dbd1cce3aa4a9bcb27019233eaa8fc2892a3d5426216806b2a1202a20dec35b037a54dc8bb4d779ece35dc15a8f18a9fb4334a7e901caa730adc731553787aa1ad415180730491542613b9508aa6b10b413b8191072532c66588cb29bdf01cc03b8deeaa671c2c3c5553180d6076aa97c72120cd229e09d87310f8e229a651cca304f21b32a96c07722995346216841729a2063c891552b99aa37dc20b952980e243628b7c27922dd549e99293bb0f0d549600681daaa470cfc19d86b12a4301b48d2551f87ca39faa5cc0db297154760458cfaaa37315c1448c82aa33456c73a50398baa40e2a8bc1a5076d54563858324aa2713fc3bf520180ee4802a88d2250b89543e9dd908f053e01dc2e4550d8112022c5fd550b834a38f2a84c03f0725541e0ed950586ba059c1c9550388220e6aa80c7630f191b8630c86e0a83f10b4a0f8392a9ff4e64866901d01da53f60da8124a88f13ac296944724e553ee2ad8c969be711f46f985c4a1c3156c87054f98d821ddaa7bc75f0f1953d63a9878ca9e711f427054f18fc653029a9c75326a553be3a991eca9db1b0c81492cd1d391c36164870d064953ae2a78d2ea9d32f7c0808b7ea9cf081486654e5971e2f14a168b14a9c7322ca168b5aa9c311f42a554df838612042e454dd8c1e185429654db84ba524aa6ccc09286e3002a4bc721292d535e1678416a923086c80a88052922207290fc1bb243d535637782c305c1534e092901ca91b03cca4654d1885a105c1c982772245410e82187e6875720443a98df71d6a41cc18c8e7f0756207289ec249024b049489e54cf842e084c03580aca99b0d3c40e4319880e0c641da54cb886e09128f8c12723e1048e212934904590476091811ca99309dc0c78398a17b160485e53338bd24ccaa63c5fd1d5d53161f194bca987097c1c954c1820210dca245327a75a4c9aa5fcdf7275a39faa5ec2891cfd1f6e40187daa97744d40049132a97303b401254b78e8e0e52a5ac42d06b60634976d2ed072609e43a3865d0eba0f4c1ea94b380ee0a8aa58c747072d52be0c48191004916ee10f84eb0c4216ec2a254ada7d24332a55c29f00e6407220ac2c1082d0016208840d082a0012a54caff035a2acaa53c411081a0e5208ec11d0049529632c8657082210341688397072a012c0c38024a7e3115c9f854a395da321c0d38baea9430d7c3a2549f872a0e5ca4ec04b0501526e4fb89fb0cd952663778c32a92f1e34165812925ca42941a15495831a2d6a278c4f10dc1524e1ae8024a9230c7c1d5823ea91f) (ReplayFast.packedGroup 6 0x109c0438cd3209a56b4700882b0c42037411b818906f6105c16a86650cb6009415094d31d2d3806aba83f7010e04b438391551d3e3514ad5956d1cea1bbc7008c08ab5b55d41fb8087025a56b46a295ab2ada56bca718e75285a40a4604556daada2b725b4cb69166e032461946df817a1b7aad7ca9f01122c9aad6cdd7007a004c07a55ab95a602245e85559984a2f44a55902896d3031c5b452b9968a304c56e8bdf011205ec9ea92b92ab156a63eb93d4ab4f161c30d54d3a07e534aad2c28707a1438637890e0ab471f94ad0c4c103e95076217821f0c42385441587092839567e061959d8dde562aacdc6530e8d522e3a9876ea1c3032c870541da9165072accc175279d27864f089e50049565e10f903f0c42279214ad58f052a0e4aacac3ad063d564e460877cab2317f4723558f87261a341cb558d8e0e3a7aac5c423271a0b92ac4c395082e097c16082e0a0b718a42ea905aab0f0e54344949eab0b108c3be5583818641daac0c3ef266555fe2f3845d0b1e182c281557d89da105a9a7c6f91df90a4e344906a85230a4c148934eaaf701c40ea41f987de02240fc557988665332abbc069015155d60968087084e0d34220557382ea048a8a0d13500124502ab8c4fb24bd55be0bd85e90b2d55b60448bdeaad71b04399556987de07daab3d2030a9554ce21b88052a660c92ab2c7590b02174c0d685aa8f2f1e5c04a54f1a78253c2ab1d4e31849558615b8f589ae30d348284d6d818e40226adcd6d1ab60adc6b8555d97a22c9c5bf8423058655749ea555f818e2c9aaaed4910fa9556e23b8d471cfe0acc758555995ba17a40fc47878d4a1e1aaabc5b90f1955562be8ee2a6471d64859c5810c5242ca892d2b903f13c8689a800922493c268e8854c9abb357479093231af935766ae82b305723c22aa9c47d0b8955460bd822caa9f0ab473f4eb584be3ad2aa6c2f907251c7e38f91a50675552e0e09350aa9310441c0830aaa8b3514700808915b954de6c08f5f05563ca26aecd5d055a35aaa97c01100460652a85c3e507de2bb2a84c78b0f121c64a2654e98202534614483e5297d52e614494bea96b036c0605461884a376a278c4f10cd9416e2c090b2936f1c841a14087810e0d144db83f120b60b2c936c72123da1ad439f50bd891e364a82dc087068a54bc04349b78fa6021a09bc35b07a1021e0438137136e39d614383f707e2517c14f93ad00ee52aca5a94611bea53a40808089156526de09b83f107ee021c4db8e751d2f3a5ca68926d00d237d4a74810120522eba74bc06b00e23a5a73ac42d07e20fdc096905b217a39d4184830d21b252e4a68cc4b15ba542c5cd54b9a8d637d43c990f129d139d609691351bae39d4a5acbdf18962b745cd8089034a34fa85ec3f707e2416c0968277015242f4936ce0115862fcca858b7ea0b704b48ad81d50152006c0958e97a17a39d670094e91be926de66689b69c0340a482d8aec999b4334038901c936f0884043813707e226dc21683f7025a333473a8e9728e6413420b9123031208cc7009473136e49b2a39c42d032203b4119526d859a04b421690f722464fa40c485fd1cfa35147328e171d360aac0f78ac2a1ef02a46eb803f04653a5e2168137070e49b41194e75a19a39d46668221010e04dc1f889b7085a0fdc1ed82d706d251cc826841721ee003401381db1cfa351473282ab04de2b0c3f5808b0ad22fec23e8e96a1ef0b3489193e902ce39f46a28e171cca0aac5618bf3164e30140f790f7244d51ce16b8369025a02c40548489001a009c02181db08fa39f47328e951d2e3fdc33d8839215e09d2a35ce7d1bea0c7475050bd97be416c56e4e75826e0e240438ea2999b021c09b83f1136e10b412e841106ba0de4185830929723332700c22104960922666c9b7203a02e466649b7936e27248148986999b00940788e010ca2196c6664e0190e243c4a398b269baf00f40544cb587de32d2685c6110a9933aea1d8bbc99cb13ac2a64cb5811235e2658c06b03a9328e86f86cd0f0f1a9c3c64761a1b244d418746e185120f947aa43cf88fa15121d5c411061104de043842d0881021e09b808723fa0fc421f93250f0d021e09b83f1010e04dc21f8cf3087e3a448f78e7b055a0aac77b8d590da6136c26a84c91dc63b2c76b867b00764a2462f828f8512322a043c137085a0b5c1b483f7087e2b0c7488cf323de39ec1478d590116021c13787eb21e60f3ca7483ab1c090f3e80e83ab8f16150ca35428f825a02c4244828f1cea21fc86694e91c090a3e01f803d0086373411995371d9504de09b828f07560d6c12c842d088a0f3c1ea86b50f060a8c00c806d0dc20e546eb91528dc30d6c216827905d60beca2686e1082d0f3e03b83cf19690ec66858c9e87570d6c0968bdf075653a45bf843718120a1c2168cb1082e0b0417790c1063e380440386ed278230043ee8b268757433480e83cf119e1e32147c13703774c949dd878c826f10b409681bb026e0eac222835b07a20f4c3c187610eba0a3c0e081b7076226d44db8c5f29a21b0c1128ce5004a1b3433f94c8851f0d6c1e987630ec20f44a84828f194632821d8c35b07a210b40e081b70762534420b865705d61d1ca5343b1844a3344675812b063a32ca1d5c13706b60f440cf83d30ea606ec5ef94e916fe10dc11f87e30ec6))) (q (ReplayFast.packedGroup 6 0x1bbc7da86851f615886aa29058ac3f45449578232ab63105c1de833aaa373dfc80186ed2a363002a54d5b117d20fb456154a3a952528aaf4c0872b691a363468748999700bc66550c1a1820f2a67ed5e919fa19b2a7ac06929ea02aaabdc57d0a95557eb07957aa953557ca54529580360d8494a428f98be0a3c604561d85120c8c97b83b8ac37060469e56199b7635140978df4ac2f08048665615aa4a54c2b09c041015158462fb9552ac1f006c00a812a8a1b40fc286560d8f2614a2b05c2a91cd933f667e801f025558262a1853b09bd581e1018eaeac0b14dc3c5560386ce105ab00c74106cd4b4e20e92d2a8b70a241f2945b260557fe14f945f00ee083aafec21904362c523a7c6850e9d57b6310818b2bd957ee97b8322abf34c1c5bf55f7a60e2fcaacfd59f20ed57d60e1806904295236218948ca133069484c426985663d7a133c26704d24a22a5ec3dd297957ce6048261187557c69298702a1c7106c16c836b21c557be1308e64abdb03bc11a55b58e963c12a8bc35107be545a6b6cd6d0a91534e1ef8374a8bb1bbc211945ca933534c3769498a9a756d461d5041843e4134310882b09d64104a6955438f4a550aa8ad5150f1956de20e95b71bb557ae06f8310abd3007400b812aa6b71d649ad55a5880e0d3cad2831e83eb2c0c64e817903e9579e1ef83b6abcb1d2c75152d788664b5aac3c4252b0d578e3a1858706cd57861a88372abbf006c00680f6abbb006c07b55db82fa4c42aecc41f286d575ead5906120d95726203834f2b9157560bd8e18aba700f407b55d18852111aae7c76323d9226e24d86a311354e8e9d1881eab431e2c198901ca7d706041ba47dba6be1f6c9f552b988224ae284cc435102240541d9823f050e03fc19d46dfab421f6219bc3370dbd07d62ee81f49f0f3e2484c8f86ab9b3adc84c8eb2ab97136430048b3918e0fb445955c987a60a1c19050e3904e438aae3c6ef1d3e426475155c58616011cae1c6830505570615c8f84ab7f230482943279f6a558c7d64323864e101419155bd8cfe1b3432e8748ab771a0c18655b98dc614a2adbc7df119a414aad9d54520a556c61f583ef15cd56ae20e81810459565e0c09310a0bf10943eb901720bd064e01f8192ab0f51848309436a87f10d4a1f505fa7fa417c3bf55818fae08b23dcc04f0f71558e33f8748aa9f0b0440e554591961e9c92e5525801a00540545519861e0c2ca72c04722f5538eaa78eb0a94b011c0228392a48304cc6a25195928e549407c4d6d8a9a11f42be4ca7801206524fbc39700960e524a3c013001203e21bdc03d2481021e1bd824d010d22ee80e844706621e2a28dc42f13ed13bea8680410725021e1bd851b06b6021c21383f12562251c6b6821f232a42a420b88bb026e0f4c16087530ec617f4653842311525604acb86ef09de3acc7448ee72b1e4a7c6a981f3055e2b0a6b6c51b07e2251c0438d6d2b6654641f795ba9adb021c653cad317a20fbc6534947884e146c1f8837b25620d6c04389f7128e538cad98d6d0d8650b4377894b0006465420b90a91176488c09b8ef1289a070433f94a4a9c7021c4fb837b166e30ec5e8957327821b0ca8683931162010410b85cd28c753bc3b749f7831a0a549cc451b8a360f6c04383f713ee30946458bf321c22bb24fbc0870a360fdc1ed89f7171e2acc5e28b7f21c3108c675c6c32b6e1df24fbc37b084e146c1fb808719d6538c21190e10dde27dc21f8e9f0e0e518c2a785ba99d7021cab180870a3653941fb837b29c656cc848843f19d65466ad88b02a9c7021c1fb837b15a62f44675843f212133ae09681a5011238f4a8c8d4493ef42441bd451b810e33acaa2851b184a56e4645451b99d60decaa2808713ee561c21190e10dde3acc38390770a3616ee39085baa1c353bcac049f7a9ca27dcaa295ba99d7021ca7190e1171e2f14a728b7f08461b0c70a8ceaa9c7021c61294e319162fcc2118e150d8650ec64150e1884e0dec2228087086a56ac0c6902d1c2a4e643088707052a1044ac390e107ca3acc37786f92111438660490e118013c2607f8f08a1c3438407f87211e1156ae04395ab2b660f94addcd6d2b731bbc75991711d6d56cead98c08ab57021cac3cbd107ca329e5e88c3b0d863ac475b867f194d54ee32e86cc9e133c241a149f7984a04b45698bd12b5654ea4cec7071df9251e4ce8947285a27da45dc8bb2b0d56065819581181156de2f492c0ab6b1be464d52e582524b94275872123da1524672856b23d156cea168b26ab6350b454f55af8d0619fc1cc55ad8a361c1aabac47d2a2155b636285610e65557e0d481a517815576331865b0ec91f9626087e491771a14381481b903622ea35ac6b50ec94ae63c192b8aab30b449ce5545aa162fcc1f38ac2aa1b0e4cac78280a5730cd41e951558cfa1b3474bc65b0e0539d60e681c70049380638f8077067535b6a478b708e3f1c7c19f437baaea0fc41bd4b698c063a6a1bdc37b010e55d40968427069a2da4119838b1d452da609680872aea0d341bd8dbb07ee0f6c73a956316d2407407f8d6d2052557caac4b69825a0d34700956329ca10d45b44e01825a02c46a295451c012da66dd8b690ad63a6495c8131205255726a1cd511a860ab46a04d6d98262d14ab68d6c9c035434561437b810e04b41a6957507ee) (q (ReplayFast.packedGroup 6 0x5a546b28d85055235cab4ad695056a0abc78a56959e5e0aac7b14a7b8aba158c53d4ca7802a329ab48d69117f95a4e075834b06195a46562808b14915a3e2f78634ad1b069421a8f10a89f0e6c2168411289d5a2eb2b862cad1321dc3eb901727fa5064adcc0c32b71465ea01919704855a1e2b88640ad0b1b0c1f28776ad0717842c0862526d621d443b8859202e163c3be8779080213e44125681a03a43340da811cacff1e9443d486990d222e2b3ec6c31d6159ee31285d70c614d5e9ab906caacb09f413f80090ca24692aacc6292ac90eee02d83ba8e13087c3845477886a51da1bdc14b06f504860909558acf300b4736529185664a42949c2b325251f2621987c89a031a1468053a788364e9a98cc431263122660388898a2df19fc8b756778b6e59aa6c6cd8d09423682b3ac39524d20e4ab39c421045d488612c9220a147061c8515671820251b2b37d06121a15906b208a2ea9970404a65566d9a3e529ab35c079090d36b6009800901e913c66d6863286bf0974208835f09e159567dc8d8d2caa3682b34c651090d599e3eb822b1641599600d800d01f1598e0b58194acc3022c0fb565f9a8a3a741598e7c9f7f12a47df565d8442446ab2dd27305f214a2b2cd4af046d595e9e088769f733ee47e484911fb159562478d949f7312742548fb8a0df49148378cc0a147161c85156538bd62cfa78fd5af1e3d59468688a2cac9f42c423390ab0d160e62b26c67f0d060e52aa4c4232c4d53663d187749eaf10b4aa44f1f850259326bdcf1f1eae0aac6bd435d86ba0d7ca6c564daa1a1cec1cc564b833e3c42b24c4371e213cc679890ccac8f265c063893cac8b0a9c866563b81922c1a120c6270f520902798c78d27be4094b1d8f3081cb0394012529b8d124a6a851c35d2145590e0678b0485d3189c1748240ac83296ca1f8a5ea8ab01cca2a54e3a9c6399ab1fce1b0b1a3afab1ec00b001204aab1dc66b0cc21d922e3c5850eb6171ab1ccee51d0a0ac47574fd39fa63f8c24e8d9aa8ab068c3c652e7885a4b9a920c03f0735425631390949a6b37dc75681311b7934ce69a8d331b8204bc6a64d33826204cc6994f4380de3cb602080ac9b5b1f841214d359bf636b409a8d349e2737d49208e989e23189c17482429e17032c0638b109b0751343c64d63870651526afc211070e08526adcd631b06357c15682b91ab5360e6b182bb0562356a6afcd5f05663c2a6b1cd631b060aa415a8d5a9b073d841558d829ac73cb478982af1ac535be0c78187024935867a18d61055a0ae46b74d619ac20acc7884f439e8636841558f6cac6b17bc2f58abcac5f1a2c3a35627a63e21daa3dce9928f635126b5d6271eaa3d6415d8d6aac4f589c6be82b11af1589e15982af1f095896583953f1549588e0c3818f23e1540e341867f224e0c3418580452a0557e61ae818702e506fe0df85f70b8957de217821f29274134a498416ab4719743288746a96f095c12e94b6aac71b1c3bb552781d239aaa5bc66b0cb252daa8dc559171552c680b90d0a95310bc10f866328b251e2a36c43727ad25664b290d112b14c0e2199302a72b18542a65313872e1ce483c529590be18d2867c5ef0ee941e6ac794b0a0af004ca364f7f8df2108c8674f31837e53f4334865f0ec9261e83c9186930714ec0ae47db802a00240cd428f819e1bc43ed41f5a1221e2c3859057234e07d463b8be918862e9c21b87e5183a0a3c5a8936918de5264211936d286d0a3e8d38ba72122310c210843717d21e2c385939483eb424482b81f5051e549c4c19369211a0d2c383874b2a35260e84890570fca424482b91a703ea0a3c4c38f3121221e2c38581f5051e415c8d395fd130e260c21b94a90caa549c94a9313184a558c1448f7ea953549c88f9313a52a4c4c6125295883e0b0c3e495f6a35f0fe4222498796fe2c9c5f98bd12c4a2f7a147d0910f161c6482b8789051e087c215908d254611141a583c1252a105c5da82d50466002c0cc428fa122415c3f2828e864f10dc8e4428fa1221e2c38c871b20ae469c3c4875d03ea0a3c1f581f521221e2c38c871b20ae469c3c4875d051e261c36183269e634c1c6094987a60e589c59b4983abf22e3a147d5fd21aa2dfc4c38983164e2f445ef8c05086e19b420e82c3051e0fd4b11428f96fe52a4ad18ac283eb424482b8c5f03ea2dc49b4908d19360d2c20f95f31876526416182e11006232486841f5a122317c3c59057234e2f1421b8c090f121d4c38581f519160a3c1ee83512606205c404963118761f9621491ae83eb424462f9057234e2f1421b8c0921aa0fac0fa83f5254610a460483eb2be630ec16187e519365264067958a8fcb15bcb17874b1e6107d664e8b03034e47243f281f4a0af57a45468a4720ae58d453687890ea61b0c3b892e91161415eaf48a4714c229b43c48753144e58e453b83dd06a210cc9819057102558e6af48a47151a29b43c4875321aa1d7436183eb2c720c9e1fa8326ac7357a45238a6d07d62a245138a110bba4e1ab1bc34b211958d621583db088958ce187804b262958c61618320ac5f3c9c9c091510a5158b660483e9160558ae1fa8448ac531bc406782e2ac4f56cc56955a382f217740d395a323915896161841d043610cc1a886ef103a23048735623a0b21bbcb1188c92b16200c87194d4ac47) (ReplayFast.packedGroup 6 0x3fc68288a711b134160a28e9899bb1154229854f0aae158c270894111b234240538907023603fc48189231262246e2f1946c8b4306fc332865708aa114c48d8cdd19da1684682861d0c72187c380894109c225443768ec51dba13f42ad8dc711b204fc9074d05923640fa2d0c5a11276187c4e1864099db195c334946699bb15c42d081bf123624ec66cc61f207d246e32b86690e8e33b22d0c45508a616820dfc45508a606fcb5285a1923616846828cdd0916337a2d0ccd908ae116496385a10c72186a2d0c4550d961682963c45708b218ec30d4cd99236115476b92c7091a337c777491b923611542298ecb1d7a336424989c31d815a960df845508a659bc36596a51d7a3b0c24c96df2cae18d2b6fd6a508a6115475e81bf2cde1b2c761849d1a923afcaeb88f702a23a52b52c1bf2d4a59bc24696df278221dc31a96e6adbf06fcb3786cb2d4a123c2488d511db6054474e56a58cae19a43a384551da559be0df966f08aa114cb528ebd092a3b0ab52c48b09423b42b37c6cb037d4b1e22a84531d96122c76b46cb8912197c32b86caa17b12a485e49b392ca51b44d9496192c2500a4efd66f2829275e4ef946091d310dcb524399a58e50620dfc399037e195c33487471dbd06fe0df89d72bae23dc2b988e893af0e644eb8cdfadc2337c4e18ee293af275c1cc96ed2dbe3b6431d8eeeaddb275cb6f8ce3207d4b261a492b0837f275c1cc81bf122b5b7c31a41bf837e2454474845310ee1f5c80b93fd2832030c371944a837f275c0df88770fae405c9fe8501283106fe1cc88e90cbe195c22a84530c6a18cc2e686270c4a06fc2b988dd8d9a137a0dfc45508b24b24b7681bf11ba561c4b856edadda561c2f788d4addb17bc48f52c993e6561c47949078ae6241a48ac39911d2595c48a49df81924b224ebc39912365b8c4eb491588aa116431a863325de17bc31389df122a06fc4b256e3a44e5b76465885f13df178431a491b92365b74229863b19b240fa4ebc39911d25b9c2b9891a939305d4a01491b8cae19a422987471f890e661cc891a938718e481f490788aa115c483491b8cae19a43a384531d8d241e08c85468733275c47493c110ee22c432b86690e8e4f94b7585cd0a9e109422a845708a61df4a9f88cb0f4e4ff406196ef21da0e642fb891b0c62189c48385470232247c2b188d48733048c0ba95d72dd617342a784550032004422996e32dda270c4f784e30d721ddc3b783db0ea61d641cc89c91e7242eab71d6e30c615bbe2e680230032004400f89e1122a47fc2fb89dea7cb5bac2a785f927ca54fc48a56edabae54fc47b80a712355bae2a796e988a6115426f865f0cae1b32b73d5d711ed4f9630e93e491ef23dc04389c2adcb595cb6b56e38c4a189c2a7845508ae25a42a3811913e6158c47956d78bc218c2b44c4252b731f5c80b951327f9275e27e84fb21e925868309418921f189c8d3896091d323a432b866908a61d1c09196d71dd523a62e695b9139e23a421286650cae276c38086ed2d6233a44eb903f0c723bf2474d5b9139e115422b96892dc6274c48789d70c4e23a2b71c45508ae18a4474c9610a8e04644ed958711d1243e2fa953f121d5a26adc89cf2d12275cb70c63d19e65b8ab44c54f084a18d443b9017286e276aadcd6892b72153cb70896104425b8c4eb86250c6a274c43b87d7280605ec9ef890eadc3189c2b689d6ab73109422a845327ca18744eb862712c247ec3a881190e1603fc47489db0ac6406cadc93d8ad135a242a796e12dc65a2c4eb56e38c6e40fab70c54f2d16275c31e8cf2ad13114c9f2861d13ae5a2431853e588ae114c9f285270dc6030c87a56df8b1a048ab6ec4531d952ae658e817b15715b6e02a8133095e024ab5bc0572d6d443e02d802d221d5b5633a86c8ad6f00b40f482b50129471605b812f238954c610095309c87108c81846778cee5ada2d0d6d51dca3b6424a8ece8b3f1b1c3608b808b3b167472185a11da916762cf859d1c955b6671096d78b1a3b1ab6ad6d51db6126476656d58956124c768482f891620bcab856d389aa1a0443956d1ada230243608bfaada31b0c3638c94a823013ca089286ad9f134493956cd81d60562663c06b198d5b2e15980591a19130e26181511e8504c603081310ac95b2603091f4ad6f00d4b5b4d1b873e166468d56c78d2e4fbab62c05b005607b404a43a7874e2fd2931c04b24c55b0e0a880b08d430abc35056c18dda23b237dc6d90e461bea14dc7fd05354fce8e893f320655afe02b81e924f95af6017883ca3af475c04a527b809649ea8f9d23f23e548ee91d911cad77011c17c9133828244ca1c8c04f07215ae6014813501254fde014867127ed5ade280845ea4fb12a493e4f2d80da3cb2b5ac7df28c15ace31b926ead63155c3768cb8ad5f1bbc37c8a86ad5b10ac11956ab8e4a1b6416f86fa9a1b1a6468656a99a860ae41598e62ad4f05ec36f9550ad4b158c0808e52ad47108c3778cb89ca7189c72954e582f6500c83e967a829b13640a651cf8712539268ac2a91a2935de035803f239d35a66bb82af055235a2a13c02d284d5a8617c8f26ad3f0be4a44511d8d464472b4ec55d0aa63002b4dce671cfe0aac6a35699807609d2af9d5f318ed323e6478a810aa22a1a647c55f0ab2323ab4bc7db276558b6b168c76ad2b))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc0ff854f09f2173422a84570e42151c8d380ff08d6155c4d9446b92e251b44dd445983fe153c27c84550046006422b845319b211ac22c81bf12a225044918553043624ec2a385f90be603fc48196df03ae25149bc8e410c5216044ae87e288d733640ff854f09f2004400f82211e66469c4e1861d0f1203dc292846b2df24334a9785b90bfe238446a855b27c923864f5891f11fa03240bd8dae91ab5b0446a817b1c6d1496838894088d7199432b870108b318742929710877f3ed48028769200107fe4e7970b11c233642158c8f09f211540088459003e0efc30185fb08d603e411981ff0416172c3c1844488d732fc215821f0cca1154011801108ae19a400f846b05aa151c20b8fb906ce44cc9cc446b89f2115422c92db27361e0cb7b43bf91c223cc32f865708aa114c36684e308d60efc2d1446b88aa115c23543bf88aa238466c88f312fe087c27c85fd207e10ac8d380230032116484687830b96075495883bf0e425c624bfc65f0cae115422980a728dd23ce27c88e1191e004400f80f90856197c32b845508a61b3447984e3041208ca470c42b043e323c27c86650cbe195c01180190022007c390970b05aa105c14086cd24424b8c2b984d9069a35744ba88e112fe4ee44bc52e399b210ac01186690afa180c2fd8fb9197e053c9cc8366a20b25d49e3897e9f73008c33486dd20a20d9a647c9cf19b213e4332865f0cae1154229970b0e023ee48828c8f219a4b8c9ef82030bf651be36684e2a5c713e44e78cd9043e40fc4de8602a20b10c4073834b04660c3493185a29f73273c66c843109f23ee40738573069608cc301820b0b453ee64e78cd919bf5c2c10f903f13e726f42be4927837e249a4e9c34b1361273e27c8cdf0e1613e487f81bf139d23ce32f865708aa0064008845311e5273e47b85cd0c6a21ec3d29049124d26c621492e292d3029c0ad496585362102479c6cd28dd0a3e210828e91db405c3bc48dd868a4412453c8ed11fa15644f540e98c4203a22d2c5e11fe5168e215844089f31b2c27c85a509f215ac27c88a70b463b62453c65f0cae1154229854f11ba1b2c2d2d70b1f7113e62d088f70d9613e4b7589ce8b47168447b86cb0bae3b8c3c189f32dd2274a27cc4f90b42178447b44f98e421b2c385845508a6338c76c8ce11d9e3b0481f853b203a37f4777878313e63bb427c88a7136113e62d088f70c6a21ec3d28875202a16944b8896512d218942d1869f09f21cba2d2c5a111ee1b2c31384370202090c2d289d30ae623ca476c55711d95c66332801f0c26188c20b89fb05a95c5e0df890292575a8c49557158a9e323a87fc1bf12a1323e22a801908ae007c87f8544920f241c4a84a7b991e155c53d4649893a362a317c6490c5d4496aa8817b22495c4e426887aae0b1224b82571199a640fa65fc45508b2071465f56f98f124094b7c570f8bfa3bbab86c1bf12454a5694a88ca8fc31f84317570b843e188481f570987e21112b83d5ab2642164ab82c6030d9527ee0118011086227eab81c7491d4503a6074852693f7039c4f2c19904652686a28905492970a2474448f7837e252c332865711ee4da438089e50cae19a43a38ef891ef23dcb8189a106d227ec33286570cd21d2438186ef1df15c0e47b8369037e252c33286570cd21d243ee870113ca3be2b80c56f02b95bfe32f8657003200449cd844105460d2c36682811ab55bf631080e904755bee1f88442872f109c1cb56f98cbe19a49ef8764adef08142e556f5a4ea3c0ab79c4911aa15bc63a48eb6addf029c10b439786b60fc41cb56ed86b60fc41e856e7a0fa18d24e7c9cf0aae276a476c56311d95b8636190ceadbf240c4a281a712455a966ac82ab1d21526e4e3969a8a4b199432b845708a6149429383010e05519e9748876a763156431952c78c3a4ec2838c9510ab62362799c45708b23cca66cc21f19b13fee1a290709f7306fc49d4f338442186a4d4cfaf1ff61db47f94999933227ac37c89a893331bb437789988d9717943654ec58c3e190a365cec50d963b92762cec5091e114c7604ec588aa3b3a682cfb9093612c42538fba99bb123424c8d8e93cb199432f86570cd2526c37689e493e7115422c85c293c312946cb49078aba158c49d890711b113c6313843509e126f64f988a70cd2195c3a385a10cca33742cc85fd1a0a188438085810b42008c00c8011003e3be437686ef13c22664b3d887710b2405c9b0906d02ea26f4b5683f720a20be48344d058cd2195c3a381bf0cbe1b3449386c31de5337633486570e8e17342d081bf08aa114c682894b0c4613d47638ed319ba3b7c2b188d91a12469c07f811b124624c6a3689309a0b1684332865708aa008c00c801108a6007c31087011a0a27847638ed31df21bbc4cc8cdd1dbe158c476834b1d45337624484d909ae3554779802f00b61a5c7998cc093e7229c2d081bf0cca197c32b866908a6526c4a886210e0227ac3a38ec71df213ec37c85012d063b7c4d48dc913e6136407385f71aaa23f448f80891315229e2d086650cbe195c33488a7293617843a38eea914f229c32b86690e8d229e3328657114e188438085a11dd63374682c6ed1df1337601180190022007c2f089e0914f229c2d0856b0c45229e0df85a11296254466e845508a6138426f86b900fe1154896920f0e16) (ReplayFast.packedGroup 6 0x5a3c43a90152996424462652db8e122ec410f89cb0a9e4b6c53c8559190a1884275878b0e3642443c48719189a143499e925301e6309a96dc54f0e122ec43139369190a154463f92db202a21d448352db8e122ec421592db189a10dc9b48c850c4e09148e4824301fe32240cf847d2a22483c2e692770c62309c9f0d4b110ed4d0e440813aa67b189c21b90d70202532c1618c850fce40544048875064a5a3c385854f0abe31fc27583cf191217649eb52e3870a0fe2952c70b2189485e2b686448e131c2499e51ff821a0042384c9cb1056322c3848877202e41b4632901d2b0a33348668c2719b251cc64285592d0632240e48124905710ac30f92a5242e08da384d2e315de10ac4e585e32686321441587091e6647fc6445343a5c62bbc2f191a714f2156431a52e3a7be322497185cf0c4a43e299ed1a714f14b8e80b89cb20da319470a9399190a407486690d10172309ca398ceca4431d7c3ad866ca43f17648ff5217a19a441480e504b8c4e532a19dc2cb0676412c0df8308a3e314ec3c551598f1e1e2289ed1a7176144e62b88646a2670604b83505b834e416a891c71b0e3219b288bc3c328bd408601682ab00b2408414c510d85e60c0c20b5109814a027c01251058172011400850ff9e4e4a6c294509b83c625c2838cee11c0604cc6ab50678a52450c736503f9ca60fec65c501f88c603bc2934fb981861b8c8b34fb58b0218942d4457b8c3a15ec3224f558d620cbc90382a08ecb446c3b240118022407a6c1c0111b053ce600896809e670044a564f31802259621afc01106bd39d600894da9adf00446b74e518022588a720c011292538ee00895f69b5f0044a574d0d802239d2676c011243d337e008913c99b30044a0e4ccb802253f265fc0112a11323e00891f0824b0044092411d80220472002c01100092ae6008944c93f700449f449f380224cf24f5c01126852266008889893b70044891466d802219b2012c0110049273e251957093871a6402c82b5005a270c14c89cf07ce02524e7c6751c761eba4e1c0590cea0ad401687f70ff642bc3d8827307da02524dec301226526ee254909a914f016494988a6936704cc884499980963ce24cac6a300ce4a2489c96d493170814265940b0bfe144428585b292ff01943e7497980da47824bac58126ad068e0d183d5053d25c60168057012924de0b381fb007e348a493c2bb07751fe634c87f891fb23f460c86ed183d23f637c86ef18e1226e0f9889a91ef108c5c548d9a2ea4434b5c48a780b2509a332c63d0c05197e19694228caf0c7402f8d0c8b4319fc3a344578d6e59da093c127090d08ae0bd822a81cb1044206839281b3004406c80e488ab00440709216848305f455c41bf80221a2488b4147801a4562074c11727c1008e42d884a803f0ad4665401981fe51aa008c023028e00641a586650cbe195c008801f20a21b3414190f1124e039c9b487010619008e01181bf01d25c320dfc14700320d2c332865701ce4da42d189fb2d5a1c04a2840e988aa168447b802301d25c5c2f7968d12e203fc0df878d0ec624da0dfc241037e5b7a22ac0e908aa115c2a785448cd321d4b3d4023a34e00662d086650cae006447e8975004619a479987012d8227cc76e46698032051c3ee88d88047168447b80e908aa153c8fd88a6803316840a3802300321f74074845508ae15142be89bd1e650066011866901d2051c4ae90cb043e10a432f801923da43048d2402392ea40742d088f701d2008cb8b85ef08aa115c07f85450a9e18d443d87c5027602244934975828e03a433490cb12ba1f4ca4191ec92470fc485d40239246007e0a380e90cbe007c1a282cb08b21cfa00fc0230032004400f92209247248c074814712ba19a6332865f0cae19a467e897181d24fc24aec34520cd25667478eff063a380a4aac0e7061124de0df893692a3390c479c8cb10be5a3a470c3f124a9051e0a385a12e0a23dc479854f13de21dc80b8951132a23843bc49518b4223dc479854f2a9227ba4a2d0172b092506b528e7a927756a443b446b9ca211ac154956092570fdc8344147828e23cc2a785a111ee248c66f970d21fe189c0df892a9263175c9ee492381d20044798490fa0da175c97a48d9837e23620a3c14719da10fc21e801f0cca0d2416a88f302a2469cb7f898b12ea25e44aa89270586086c21b84231c86087c46094cd082d051e0a38cec8d97046c1a0414791e615cc479854f0b4223dc0a386cb132a243cb5189da828f23cc2a785a111ee17340a38995121e276c367d2f51c85051e32b865f0d9e051c9b490ff124e1b1474e414791e6153c2d088f71332469c0a388c911961e9442f86330c4e25c44aa86c50e65051e66988f30b42469c47b85cd0cae197c367854f12b2189c88280110cae0a0447980e90cca1154011801908ae19a400f90510a9a051c08d82d52442356c1fa843b2c05247e10682010b911e8621187a10efd241e2f78630920710ac36e48f381d2504a470c56b1331235624a84af1b1114962c0817d26ad13e6104823688d73d541568f8488b30fd43e94453884e5bea0ffd6e724b903a60ff966f08b223dc0ff80e9114e5c54b85890681d3116447b81ff0a9e11ac074890709f2248a074c45708a603a227cc45911ee07fc2a784f90b9a115439087512e1603fc498446b88b2)) (q (ReplayFast.packedGroup 6 0xb7425d8ed5053215a2236cea5043a3bd41258d5705563bb402c91f285bb087477a8ea50496355c15582990d02290409a846d1b950a663408497095a3b549178eec849701a40a28e26843b3a944488dcb0172050410e8efb0e52092c6ab829909565afa14cc0691d4a050402482ad0d3219d4364888b0ad25aac76a424b9122372c75281410172087477d8729055a1a6433a80ff19de33c402c802d095e506cb65888d1116223c18a90af0fea1ec404182730532025416e82db06a210cc40f9291102a343ca568ed5033e01d4125489181fe33bcb608d5700b212bc09a8891114d5b067528069028a5b042698eed2d323a92b64c43f1e0d5b0602180acad7f3bb4b57d16b1e055aae25e80acad533bfc9c5c5371dc1346e29b8efe9a23344477d438f8d46019c49b87f710720a6468d911c870341fc781938b258a0e3c1c08eb909de5a9e15d8d568e2313ec393869309421c4441e925f007239e48bdce2320ff4a1478147118db21c4441646fb9caa3bfc75c82b71cf201046578efb2d4e134c26c8ec91dc213ec781928522f60e3c1c08e2309de00e416b883d20fe1beab53c76d1dd95a96036804124195a6e77696998eda3c1c21f8eb8ad03236400f8dcb2cef4414711566f80e201d42ce565b83de07ac71191051c9559660c08592ac8f371483641db801a00240ed56238d4a50ca3f7c4ff0cf209c43f796aaabef2f94aeb8b22abcf1bb487a5319a4964c627dac5cf1f69407e310901e9d2b10d474a55c9830240f266ec49b19b956a615d96be8df719c437d50bd894242f286bc62721ad331e01f8cc6a4f707f493d55a5892a5b22ac8c67b2d312d762f68b5ca4af1bf492b50e385be438a148c251052152462199490a5270164949545b8866516aab8c4032b49558620195c8a32b415c8ca4f31885e3cc21aec41306b954be17d965aa063106c81854d58846535218cc433063145be33e916eaa2f10d4a8b550989d615bc2a454fda4421e229aac55f0ac62ff28ffd0cd23fe40721e8c361036e0f424d6c3e126a92556218895484bb096c679825d082e095c2158427127a24bc4d68439199d536e0d68e4ca99b17e4323504799e641324dcd0471d1d25b64dc896c82df05bc30d5043a096040482154b7887e3a42a58c3f7296d41ee06187e8939741ecb3d499193962642a57c3512bb54c8e31390d2a42f189cb6b51778bba1d643b94e95835a4c8a735c627120d398e2f496a685b30b6440e49e788465ac24cbc9e7134a1bb44cb493d8cb219ac49e84272e0538a633086590d99279e37c86ef13cd272e37789ca9c2f3c947ae82ab1afd350e250918a87a7187490b402184b2005c010825d07a6076a69ad6a91a863a1c1558e70999f39ec75d8371024524a63778928937323e408089b8922314dc2e449098aee191a47fc8ff04b609744848cad082e109c32c866b0e923722484c12d001e007448480f491ff23fc66780cb295e10ac4884ccf91fe25ca4e3cccf05be33a249eccd32099244606194af1cd625f247fc8ff127a242610f842b209923fe09689c71212199c32c825711fe399c16f87031d6523fe1fa80cb025a003c00b80a9087223fc0448c9f209923fe06188ff20ee2442484c12d001e005c70b8e631a6a0fd405489090112327c7144d35818604b432c8259001e005c33582572d3634d405493992de1398e0968259001e005c12e82571cc65a6c8bb80a89cc70884714c4392099385e09689c79d26096473e82571cca0964878800f002e0aac6a292290152389c74d82071d2a163470b493d927a24a40648997025a003c00b825704b2271c05680c31cc604b4007801704ae09644e380ad01860aa415b8e291d0d24f606580c7127a04b4007801704ae09644e380ad01865334731ce63056239c4714ce291c4e136ca588528a99b003c00b825704b2271c05682a9056e0b7c7438e891c52136ca58c79323f534d6061812d04b2003c00b8257003a538cb4d8e291c4e02b47498ea909b634d4756812b09fa0cc48fd9646a95f25cc063892491ff23fc0638908a95b0d44af3433b85960cfc10f8431082e0d841b1833b01b603b4012549380e201e49075483ad5e29443768a56a8df1784b45546ba3a22572a2fc13b110218caa28c08714fd362666e8d88a89b004c00480f6a84f11f46845027835a0f843ac8435204d4c8e2e99322a8473ae475787671d6150762b79204a827069c2ec8f10a7e3046412453e5822e092299ec55f2d1d4bfe080819f047d1c2627b88248bdb17b43848bb1265a322c31385e125fe18c4aa48c268bdb2bbc3848bb10bda187c3108c8b190a189c2f1863110ee405c8688c2725ff322c3848bb10c4e18c443b901720da319443a90150efa1de41fd86e327ae03fc97f8a7929963134865c72121954bfe21580e7069608cca2885a28bdb2bbc3848bb10bda322c31392ff14f24da493b8c85184e17bc9f08630a5ff1c245d88aef0bda322c97f8c8903b217640d39590a5ff1c245d88aef0bda322c83a92ff0a9e15642af8c8518fe13ac07983cf184e1c8499e8c4ca5ff2bbc2f68c8b085608dc0ba968f10f213042f781f917e917b63c7936f0bda2bbc96dc3f72b6917b69b785ed1916187c97f8a790c8619142b88c7f011646046ac45ed83c218ac96d93e514f23b8c2b98c7f0bda4fa63018eeea7cb1c245d8862725b6) (q (ReplayFast.packedGroup 6 0x1cc03b8eb91c0641c472595a5220e000214bc2711d1e01e476a8697057200b42878e0300e6023a07ec04f091200ac26585150a263bb46e58efb052e39e415c93f503c207ac07e8e4a852f144428a804f099611841388e8f00fe00ac026808f24c6005403b8215117a0652138ccc504e103f60b3804d0a2a144445e80fc84e30acc027848900563ae44e18ea51cf20a5c1388dcb050b0be41428f02852f00ac3d687f51b6e392c78181671a3e0a143ee839084e300a402c84892d724fec138407980f601e2138cee109963bb2047cea500560134678808f05760ae475c920d1cf1023e047914d1dfd023e03c8ed50d2e01fc02784890d7200ac0268cf1011e3bb4273876d1d72483473c82711b960a5c72581eb0e2a441c4b8429784b200ac026816725760f0c14f8315023a4714701427180561454118cd1f1e05023e02d804f09963b843e792590ce208c203cc04f091233c425b8ee100f23bfc34987271d4a4a1c73c82b9005a5b5444787b12db6380c196920280f34534752404f805600de9348f02805701e477a802b1d72023c01b82b7009d00de781808f006e3b540158eb9136601e477a8e2322d6355c939849d2d8a1fb473c408f806e3b540158eb9136601e477a8e230912134c6ab82bb00b620da01bc9b3097200dc027d2731cf100de4d980372d5e355a01bc03700563ae403c8ef5009e3a3c14b89c2809f00ac75c8e2300fe01e477a90db0fe21ec415b89b3097233c47d990331c9616bcb5b808f0e0a04b483885370a625acc694857c806f00ac75c89b31d4a01e477a8e2319e21a5c34c86931daa3a3c77f84b9250e3ecc8198e55065e39e472585991aae423c86d805703c605841cf87ca80573a9403c8ef500561a5c6878ed4805726cc75280791dea388c67882df1d1e11bc6ab8037005639e4027868f24124a1c9068f0d05023b5403980771b960bac24e8e031c963d5409781e310e500de4d982df1d1e3a942378d5700f23bd433a82b904e2372c32f914d1dfe1ed401b84b909963b54770805b0f9d1ed603c8ef5136611bc6ab84af1dc21454a058f02806f3a9416f8e8f136611bc6ab865f229a3bfc03c8ef5057209c46e591ad1df61b6439186751c4600dc127897b2daa2234857888504e61cd47818369227d197e03c8ef50572388c01b89b300e601ec7018ed50a1e3b8426590231e0511be02184d3041a1ed2138cea505be3a3c4d98e231e0645ac6ab846f04e2426c8fc8e4b1c0637bc32f446f80f23bd4711846f095e1f3477090af197911be244849d1daa42048e890332366392a16fcf0308de01246e58abd1cf201e477a82ad05be34446ab80591366388c67882712d72426c770898b1c9509c603c8ef51c4600dc3d790af010609c416b91711df511be55e8e7900f23bd415682df1a22355c02c8e23006e26cc677846f1b963c0c34591cb0972132c76a8ee124b2143c94996b888df2af473c8d111aae3c0c03c8ef5055a388c01b89b30d1611bc8e5851509723b8476a821d0a1e380a688d6af13650b7e55e8e7913663a9403c8ef5052e355c0218d1c852f122403c8ef5055a0a1c02c849d095e3b5477082df009214dc6e58cbd0fd61fd487d8296997b26cc1388d1085bf32f477d912105be377c6e5512180f23bd41568e23006e0a1c04187eb0fea0a5c29b90fb8a72256268ec489041a02bcb61806f1dc2125476a4d0f8d321a4c7478eff00f6453241bc8372d893316b648ea4957b013cb7a49b39dda3a9403c96991de902ce0598f0291133fdc747479da4323c0a382c4af0a723b82118c7051b9501e6752823100f248e43ce925121f521ce8e08efe8f3b1a04917450f892e26ca03cc2311c061a047118eed00f2355c287804309aa21cc76a8eff089a018434d88a7111234740a88dcb1d1e02b401880b704a201ac725859d02c21e72453c50f0d02135492640799dda08c4711802b03de01e47018681114e222426688732346372c77f8ed50936478a453ce0300fe3b8483884ad0122468c76a409180aa02443d690f31fee470474791831dfd01e67118eed03de00ac1188e0300aa01fc4538e4b00f201dc76a8e8f09362af48389120957b1a0444484cd10e6372c8f18efe914f388c77681ef005608c403f819f042201fc77682dd1cf22244747807d05561aa425d8abd245a12b477048919c06015403f86ab00f648b476a859d20e2126c8ed42dd80fe3bb4701969f1b9604bc40f807d0b9216743558a0f245a0552118ce2304620024034807500e6355c76a8e8f00560b7473c8ea51e8a570c40a8eed2cde126c44891072239205626886d2846308c473c88152d9e3bb240accf1046239e440f8ed524d63a3c0278e23102a355c015849b1d4a3d14ae1923f112333c49fd91ef1d71207e25d9272902b135493942319c4608c474787efa3623a92382ccc51df508c6752824b1aae0aac40a8ed50976150c29c8eff1dc208c40a08dcb0fde1c1477d48159d4a092c6ab803708da3b8440f889109362052448c2ab2311207e0f78815a4723bb2236c6a31d4a092c6ab82ab0462125c80642dd9d4a092c6ab82ab005a1a04004807100ea392c76a941725163bb214cc5691da908c6752821d1dea092c6ab82ab005a0b7425d8ed509a23bb414c846d1c46016467888150f5a5ae404a8dcb2cb608c482648159d4a087477a824b1aae) (ReplayFast.packedGroup 6 0x1bdc28086f11dc2160c1aa873702a21f1c09e8a808053019c75280011d92007c77a80291dc205448fa803b055a20e442090af0ffa020c94c82d70f2900a675280011d9200ec00f8ef5055a19cc4ca8a41029605146e58e03013245fcad2401f80023b240148e8f003e355c924804f1cf23a9401b8e23011e081c04891df01625b0c037814b1dc23b546e58ff722fe45d2048c0291d1e013c73c8ea5003e355c01b8e23011e081c92480011d92136c2648ee11daa3fdc41c882f21063bec92f917509ea372c0a58db0811f00dc711804f1cf2492400f8d5700523a3c0008ec91d720aa40488eed011e132476a8d15071e392a047c04f1cf200a47478eb9055200dc7119249003e355c6bb808e8123013c73c80291d1e3ae4154801f1aae00dc711803f249213748b2808f97da392a01bc0011d9200dc00f80791aad02066e98efe809f007c6ab804f1dda01e626e86d2809f45ec000858d1d91007e0008ec900f20244781801f1d72013ca9d919e809f013c000808f1d91013e0148e8f00b20004764802f1dda013c73c82ab1d4a48e477088d91b96020477f91151c060504048922f1daa33d441783151df60c041a640918cfe3c0a040ceed00523a3c0278e7924723b840008ec90f263bec36989cf098a0a64416404f9dda1a0c9178ed51d4a1a0c0148e8f00b20004764969f2472372c770813521be3bfc2b287250d9a3bec32e851d1e05007e0148e8f00b20004764802f055e007c02787fb0f6220fc9fd80951dda07a4725915d01a5007e00f8e7900023b2424484911daa1aa4a19404f80523a3c157805900023b24017804f105a20d43d993fb012a3bb40f48e4b22ba0a62027c04f1daa007c73c80291d1e0abc02c80011d9200bc03f80811c0602d429b8ee120e2024c0488e4b0c9606bc22f8ea51c4613ec65b8efa81230004764804f1daa007c73c915d1dda3c0c942808f8b1a388a040c04f1daa007c73c80291d1e0abc0008ec90a863bfc34e917d1d4a392cb4f915d1b963bb433b858d1df632dc711404f803e39e412b80291d1e0abc02c80011d9200bc43792992322392c18a839f010221043d993fb009e02540498eed1c460784096804b02ce023c092955e811f007c73c80291d1e0abc02c807f20e202d426b9622810300a4444401f80523a3c157805900023b24017867b0102007c711808f0f5e1eb484190af21e633fc13982d706d60dbc0488ee1012e14e4069cff71da9025e781867f05ae0004764925f09ea43cc3fa80291d1e19ec128844b19de380c05a80971df60b6c37485371daa1a8c94c911d11060c6c2c088270e6d02d67478eff12b2491a048c0011d92497c27a80291d1e3a9402c802f11b2273c6e58efb008a47644de8eff222a380a047c0291d1e01640008ec90102007c71182af07b600bc03f93fb2d6e02540498eed1c9607840b3915d1daa023c77090712d02003c0108d230b3220e488e408f80523a3c0008ec90cf6135c7a0827306d21b54781408180023b2403cc48909223b5435492611e05013e24896c4806f1634776402b9caa3bfa014c6ab217e3c0a000c0011aae00dc77a802923423a3a014c02b006e3bd48c68eed0002355c26a80291daa0a1c03386a31aee392c2ce8ea504965b4c45389592d86081c23d8eb910820e9414d403780523b540008d570056013c24480371cf201e441d87bf1d4a02047018061012201ac0fd8cc7110e04b46e580b7020e08f494f909f0b320e7c0478e8f055a48ea047c0291daa1a5c02784890102380c0008d5700560244663812d099e3b8403580371cf23a940fd88871b9602dc8e3831500c219d472a9117011d02460008d57009e133c01480811d4a024478e8e8e812300a40008d57009e134c776859d1c9601e442087fd006e39e42448ed500560ab46db923b1d720e7c781820707160fe2047ceff0df61f3a040c0371cf200a476a80011aae013c2678ee11d4a19d4015804d00d208740a28e8f0152331c72a82071c963bfc37d897e80f300046ab804f099e3b842698eed091200a476a869700561c54ad28e4b1c06331c0a28ea4806f41fc015402980021e746ab400180023bd403c8e790052207c76a40298056000477a80791cf2499475c8cf1009a00dc725921d1d1e0abc02c8251231a3bb40f9825702ea33bc226849b011e380c88280111b9602d401480810f2e226c95087af0f5a166c3db87f523220e8c1d0816524e649fc26684f51dc204d406880d308420b0c204408f80f239e40008ef519e200ac02680371c96487474786a3231a3bb424d92651d720abc4568eff0d4a3a94b4f922d1b963b84014850e806f00ac0008ef5231a3bb403c8e7924ca3ae40f9807f19e2067c10a80371daa22ac747899900e60b7475240378056000477a84bb006d01e601580011dea1a04026807924ce3b5203cc02d0056000477a918d1dda01fc24d807905560ad47528e8f1d7246c4355918f1c0648b4725907103d6224404840798056000477a918d1dda126c02d8471005a01e4725859d03d6475a03cc0791d1e00ac0008ef5231a3bb424d802d00fe463c03b8eb903e63c0c93484cd0fde380c83880911d4901e601580011dea1a0402680791dc213348e54079805a000477a86a30a1e11b47014001805608c41388e8f00f23b54027848900fe00ac23080fd1dc20a5c73c808f24c6)))) (q (q (ReplayFast.packedGroup 6 0x1eb487996c71daa12fc23e8eed0bc2174c602403b8056355c0058029003e3bd40008ec9007612fc29c847d08fe3bb470180550b1a49f471181e103d64754725403b805215cc75280011d9200ac6ab802f0016007c77a8ed500b61a5c8fa8839108220fc84190af0ffa223c66092450076380c8fc8dcb008e024402786f1010639e417c834c809f00a42b58ea50056024c6ab4047803e3bd476a869700160004764802b1aae016c8fa883f111e491441c90af005215ac04b403b8056355c014856b215e002c00f8ef500023b249228ea50a763bfc3918092806f030c0a9402b9d4a002c0008ec9003e3bd433980371df6011c770872909f600ac6a18851007200ec6e58e23050a39e2015c01f1dea1a64349802b1d1d00de6578e79006e3bfc78186db00023b24005868520d61c0416b84f519f500de0008ec9195e39e401d800b0052007c77a86730d2600dc8c586c909ea223444590af21e6225467f82d7008e3b844288dcb007a052c6ee894701f2380c00e91ab0cae3b5474784c70d6e54847158eed0546163418a8f031c461c4c3428207126e1b5c336873d07a9011e014801f009e3bd201bc01f1dea00a4393805e801700a400f8ef5006e3bec0238eff0016355c02b87271d4a017e770804f89b25a6a005c04f1d1e007c77a8cf105760ae47528eb9001639e202bc0371df6013c7478029003e3bd40008ec900da015c73c82b71d4a3ae4b4d84c709b2083476a8ee1110e372c8ba8131105a380c879832d23ea445c0328e4a80af00dc02f404f803e3bd415982ad1aae013c73c4047803e3bd475280471d1e0acc1568d57195e39e2023cea5003e3bd467880570016395473c82b91aad00de752801f1dea00dc74782b3055a0ac46ab808f1cf100de01480011d92007c77a80371cf20ae46ab969b1caa136477f87111dc100de014805700023b2400f8ef50ce633c401b914d1dfe1c8c90680471b9619dc2808831112646e416b838080af007c77a8eb90df65a9a01bc01f1dea00047648cf100260024039806d00f6380c6ab8ed505763ae4904803705f20bac6e58f55010219da01bd20904fa0a041bc86510ca642a415082d5240d002e34482fb1a0609fc005800907060de415290a90cb60b54903829e8053000476480570052355c7818037210602d477d86771b962ff400f8ef505760ae475c91cf1cf102d6781801f1dea000476480291aae00bc01b9083198213d468940b3803e3bd43498d1a80af007c77a80011d9200a46ab802f006e420c02b8ee10e4e20f477f8efb1e0e0bfc7814057803e3bd402b8ed500023b240148d57005e00dc8418cc109ea42bc29b80979dfe1c8c752809381663bea02bc01f1dea000476480291aae00bc01b9083198213d433986971d4a015c74782b307763bb40499245016a025c77040b5805e4a3204bcf070c7a40342be40938d2e016c445888f21e61ec423c927d0b32477202bc01f1dea000476480291aae00bc01b9083198213d40498eb9124e3bb47818f071a263becb5e8ee10c7a19dc02b857c8127024c77f801f1dea000476480291aae00bc01b9083198213d4857809701671c1c00f8ef500023b2416b82fb1cf20ae467f4097803e3bd40008ec9006e420c77d87230cee372c00f8ef50052355c5fe82b91cf2473c78140938052355c02d801f1dea0004764802f006e420c66084f519e21ac4467914d065e0a84701801300120ef48fa88410f66024c77080971df619dc6e5814f05fa03e204bc6db117e3c0a049c0011d9200bc00f8ef509fa20f4b6d8dcb1df60ae43dd8e7880af053c6e540378052355c00f8ef500023b2441c88971d4a00dc15d82b305721b0c35e8eb91d1e39e40498cf1240648f418a832f05ee0e0c77f93810e261b6477d40379d4a007c77a969b0f5e000476480291aae00bc783803703c2025402c805700b63a3c72584571da9024e9f78ed48123007c77a8315065e14bc7474037911a1ebc0008ec9003e3bd433980370d921a5c3498ed501263bfa01bc7af003e3bd435d80911daa024c77f8727006d024e0008ec90052355c017801f1dea150c70196db2715024641c80011d9200a49f78d56805300a475240378cca3b82014c0291d1e39543c6403586f6480c090831523a20e7c35b83131c0640cc2cc806d04b2007c77a89790b6e388c725816100ba00d475c93f303ca0d840d880250f9a010485790db1cf100d61bd8dcb016e00047648035089633c4b5291811cf204b41278f3a8053007c77a80291cf200dc158808f81663ae201bc0291cf200dc02fcefb009f32bc7524037805239e400f8ef50d3200047648673006e1b2444690830cee372c0278ed51e86052c752404f80023b2400f8ef50d3219cc3de8037805239e4020801f1dea000476487291d4a3b8426181512d863b540568037210619dc6e582f9128e36b470a827c806f019c41c91f48053007c77a869900023b2415680291daa00dc4469245009e3bec39487232d51013e00f8ef51d4a5a6c00f8ef5055a3a940148ed500de00dc78187f7050e4784711804f1d72083490a96c31c06017c05a82ff1e0d013e00f8ef500023b2486d87f11066340201bc0011d9200ec00f8ef5055a420c8578cc1010613d416b80370e0e3bea01bc01f1dea0ab40008ec90ce600ec85782730106420c6608ea50d32094403f844b107a) (q (ReplayFast.packedGroup 6 0x114422685828b6716cc963460da58e27a22d3c44b08a2440c83643a38746169a25ac44b089a022c25a45d188d2119c00496688b5b3b0477291a31d9d02ae021806f015516762258451089e174428180230b1d166e2a9855b11cd163636084b288f7112c227847a8a570d6c1f993a88a3b183c2e2445788ae14742c6852b0a26174c2f488f127be234a2c6d1a708ad160e1d188650b51115e29584570a3a236c2258451244e144c46385cd0bd2216c4828595014e05d40c0821707ee256a295c4570a3a112c227852b11b6248430f931d20ea4da44ab80c30acb258c297d0d10df2232442685088a57147411891a711ad14762b8851c896f112c22884b68a3b115c2258451089a1e3c8ac87530a3a4e14323861f0b9a17cc4908943219a067c2d6886310ae163a28ed1590ea61e3c22b93850c8e18742e685f30a3a067c866896308de5ad4430451d88de1144226885710c2218c3ef85ad28c2277225bc4b7280d144e22584512206489a22ac6290436114422785d51042219422a45118dc63fea22bc4570ae2143e3c786468a1b1094228844f104a564a280c61d21390f3e1e784fb8f06455a266c7630b9113160538154898711f476744bb8dda506225bd2dd0fb111ee376839888bf18a422f446d8f1e190a22bc21b0b9a17cc2fc846d122e18a422b446d88da216423cc5cd08df112c228858e88db22c42f985cd0896114423686290b1e216c46391590f1e1d4c9b3922707b64dbc4a1446d8b9a117e10d84578896114422792dd0c191156228844d034e16a2204c42722350f261788d62877b41b458543bb97fe2f3c3788c06875310cc9bf43a3889e11444104391884a32e21c7c5e320da4d5c46586050707217c48343819d1a353a1bdceaf0752391a1b7c04309aa493a19dc0452bba065218dc36906271d2c75b42df8856410216ed4070bc65b9a16dc56d0ea10a96a288c68853710c411c4299822e0d0214bc56d23f50a162ab901880cf019c4b28ff685030aa47a4427384e605f40c08a9a84e72d2c0bd8ae084e308141e383f884bb1d1430786150a5649fa12dc13f1bad003e00794fc84b3003c8ff4257801e4422128c00f2245093e00792208497003c19d4231801e20aa10ec00f08a9036600780d88023003c00841f3801e360a0f4c00f1e7107960078f328363003c79841af801e14320b2c00f1add04c60078e50824b003c6d74121801e343208ec00f19d9041e0078cde81fb003c66c40f9801e332a07ac00f197d034e0078c8e816f003c09240b5801e0472059c00f1571026600789fa812f003c4f94093801e27aa048c00f1131023e007866c804b003c01240818e4a1ca47cb406d898e483a02fc57902b9003e007893c805710bca93400f8056017c00786670cb20d2c4c489730e0650aa01ac5e127ad00ae01a805f001e199c32c8349069610f49b4898912e625dc381802b124a1bbc21182c3283a5064061914a806b017c0078081069610f403680348103199c32c870080db26244be86f112e5017e00786670cb2017c036814b069610f4381802b283a265c01a406d84b2095c7148d3480cb35a47b38f350556361a02fc25904ae38a402cce7b00af3bdc1568e90809f0aa47bc40479f5a3d9c1568f348077108c86886f925e100be377901a8057184c826401d8ac65a8a00bd2f520d9003e00b802b0cb2003c335801d005e109c21584290e92253407a89a5018e3722017c0170cce198432c866b209a0884017834519fa25b401d402f843e199c32c800f04ae007438180f5134a271c6564017802e10a42158427087a10e432c86670e06095c77e86ef1252333c4c74017a09a00bc6ea822112a6198432c82590cd6095c66180170d9a1d24779402f8cb2199c01783450e0600ac47f904d19e633a421f86ef132233541f28972805f08f401586670cc219643358cfd005e040401dccb3209900be333865904b2096c12b825d087e00bc4da85630c4e18ccb51887710f6263480b87c512ee526c03f813d01860c44371870128321f74497402f8f1e0972015c02b087210fc823402b8cc2196412c866b04ae00ac21e802f11be413436687491986349a01acce9209900be21e88df002f0964007801704ae4134a5880a9194100ae9c488df11ca23e433086590d9a1b0c1f58fac805317cc320402184ee39d200fc3c9082d002e02e80b71e7500060008ec9003e3bd40058489091e128425484a51daa3b846ab8eed00423a9401a84c31371008600f8ef500023b2400584a91aae1284770848f1daa008473c84c31d4900866628eb9001612240008ec9003e3bd42508ee1091e3b5405984a51dda12a46ab8021040608247258e2321b61fac3fa917d1d1e00d47524021998a3ae4005848900023b2400f8ef509423b842478ed5016612a46ab806f094a3bb4752803502a23a3c8e980ab1c46003486d87eb0fea45f472585b70a72413a005c0011d92007c77a802b1aae00bc752803b1dc2002c3d7908319825af404c84f51df6372c18087068017331475c801f000200ac014803b09c63b847528ec91aae00bc0058ef52db656a47018e4b0042016474786b7065a52ca010c01f00520004015803b09c613a46ab8cc51d723b2477a95a91c9616dc017800b1dc25b6c70180952d7207840f68dcb004259da01dc02b1aae002c01480011d92007c77a85710076) (ReplayFast.packedGroup 6 0x16763b188e08a1b008c31383a3043214322cac5e10045164634584668b07469c47d453d8e32003a281c75d0f1911562c294a080470e8c21280230896115448c9551264255ba22ac3a3084a008c22584510246575c3be81751382231c1fb808710b623d42c785cd0bca5bbc4ea440188fa13ac2b585448747140c01183a30ba627b42f489191292173422a89c10802385447a89e3130a27e4284c6c32619115629e80c30046140c4a4844b089e41b422a88c902ea213491986210a12278a29ec0230a060e8c2f4891912924e64b5689c102ea1152284c5090dda27e2077c0dd01de0092297c4850b89140e2f083a288ab112c228906d22021652200c18d21464e6410e81c3013608421d1c40107461152237c7632a0214f42e544558046140c4f6845512ce333423785a710b626fc46380fd0ef2277437689f08a07160c22a85910a06469c225844f219a40742ce80c30172026407780ed11d614bc471459da03a43340e480b72d5a112c226804d03221d2c7e585b71f79140e46d844b089e4da44b1859d12de1bb433285028b23160c2c8896f08de216c4638e430ef2255c37687dd12c51646237885910ee164431a45a9a8e602da2c8c5590ac60b7c4f44583804627e4011846f10b6231cac28779133e1bb43ee89e28a0b161c0e481892461117e31a884510f1100601189490802248422ac6270cad100611e901d219a253c1d1894300462524226864b0ac6425c3c685b90b823b3a1d1c02308a2113422f89490c4a0e8c49090cd033e16a4282886508024c7a1d1c45f0436008c4a4862508aa11442278505033e06b449a83f5074620943a988c124aa41b4499450588be008c4a486250b05117e22a865f08be18bc011844b089e5ab4061859111ea278c33285050ab627e22c8c62f0b2223acb41855711f516462c885ad0ac627a22d6c62508a2113c32c85ad12c51966b56844b089a433480e8ccd033e06d405c8583004a012468c85391a2d164631285912d5918be0c680230cb2062c2258451089a113c312869f19c2335c9408cda8b5b086c31745918ab2112c22780c30b5915960db81c10439117e22a865f08be15940ba844b08a2164442b8863031a008c32c818d030a062c0ba844d1f6a067c330810d04911596011856513c625ac33380e101aa11e2333c023089611441198431133e19762c7910121a115963128451089a15949cc865d10ca16a40cf90cd0b4e256a2b2c0c301c203540738565023a4fc22b2c44b089e15944ab46659096216c237410d82220434012466188a24d5c4ad465f88aa197c70a95ed0b4e03e44ad465f8cbe086c312844f08a21a7a32fc0231c2a19662d389c088f30474866445588aa008c48c86250cb211e432b89048cb3008c48c862508a211342d4858310ce086c43c89050c5a469c46985631239195e228844f04361a7a329c9cb20d916b631697130a091676011896b0aae25ba22ac455004616b42ce896a8b5b16640118451089e169c2fe85ad19c2189434f45ad804627040118087234e23d22cec6250c6212d632e887688f3067c866445785120ee2011c02308ae12d423c89430b3a194a23cc02308ae16b423c859da65a17fa23cc479096a1e3c22b893907a624fc4a786ed0b39194e25a878f00463b144a1460d8bfe191a23cc78f0046115c23c89d10a9e191c2e69159270a1d4c30f861d1272273410c83a30c52257c8d3866088f3153c322861d0ca6187c306854f0c8e173432b91590ea619641d188eb0c5211e232bc61d0ca6187c306854f0c8e17342a9855522b21d4c47d91a712de18a41d14653804627742a989f08c1b086449f85550ca50e8e228844d0745166e29d901c8a270d2c9584023804612d62d685cd0a2511e68d38962804711e401184b5127e16363c7857a896b4b3c011c4790046153c25a88eb0c3a4e1223cc023096a115c23c859b11f511e62d685cd08f2187c9549233263a030c0ba844b08a2113c2c8885d10b6213446385090dda43444d344798046115c49c8553129d008e2d685cd08ae11e4011893908de2174423858d129d008e2d685cd08961144227861f255248cc06181750a0a008c2c8458d889611342c644798b5a173422b844b089a11e442e88470c1a195c4e684b30d8227a232bc4b50b5a173422b844b089a4da447384b30d8223ea306c47910ba211c2d685cd08ae112c226893909661b044a7447988f216b225ac5ad0bea173430686650cae12d432f8912896b16b42e684b510ba11ba25ac6570cca16b42fa85cd0896113c423884d096a141406180c92552240232bc6650c1a16b42fa85cd08ae112c22789cd121a12dc237893910ba195c95446658c1a04b422b8659139a19862cd89d88cb315542b089e88c1b16b42e685130c1a16b42fa85cd08ae240449c86590cbf12d4421865d90b211ba32cc4570c1a24e42b0894e8c1b187491981750fba16b42fa85cd08961144226859110ba216c42388c70c1a196425984b50d82247232cc4572b0a264a306c4572b0a269c2b089928b5b16b43c78ec48b5b112c22b85ad09ea18343c786588cb7112c22789d68cb33bbc765808508d23bdc02184b11ab1183630685ad08ae24e423d89d88c1b153c28745ad8c1a4b1c22b89cd0d8216b422b85e5139916b6225844d0b59195e42680c30a09194e10c821b0c97235c8d389208b07))) (q (ReplayFast.packedGroup 6 0x407407f90c50f1e1c2c3399091168519ce376855b218e1cbc1ff83fb113919b680593fc8cd7058408446679dba19966898ede8cc33b2c31e8ec08cb3040409c87c10f86405442492e12995192e27994b48b6f158c16e410982122bfc00385fd0bd2021c23cc74b1dd50426084824d08f1042623c800702122c042b185b7153a0b7c57c86ed26121b0c56045b7800e2c04153c5632dc50426003864b085640748668ccd01fe17842fe85b71dde18d476c887b0f8a0b7c29d85390afa1e347678489054e3a1432b813b087e022408481dc8c97001ca9f8b6f0bde158cb47887710f621e480b87a50f4619643a9864b0cb71dbc39187788cb31e34385864ba0922c92317d4790ec916de2b18559208232622cac42302c513b620f96b088f7189c0b14479800e11e457f808718e611ec1f684c32b6610a41658b6d043e105c1a795da8987021c6398c9d186e4c1c602447b800e2bfc0438c73083e11ec61b8c9d2b662db43ee8c9728761b0c602447b98b6001c1618c9d285a4ee45b6959f192d11e6003847b09da189c32584c3068a1f4c3ee847916022be42b186ed207e03fc86544798c96087c31385950b6e158c23c863317e2320443d86c30dda4e82261c627000e130c00386270c5e158c00e8633179e47b443c87530f460fbcb70462f800e192c313862e8c97189c3258429068a19642b1863310ee405c82f906d169e2a74958859516b119665b788c520be43e2325c6270986189c3258b350cbe30e2325c01d0c962dba32bc5e10cb1192e2f793dc8b5b41b45a744ed800e11ec5588657068a196a23dc0070c96189c2d684ed18ba158c2d386330fba21dc23d8c5489db189c00388e92096405443a84ed0fba4ec464c44ed800e412c3f388090fc610dc08088e90856087c10d8c390846435c1618c990f320c9483b834f0e16030c20b904309da53aa2d6c6270b5a31745a1865f8ac651ba2d6c8e9020210dc2d6464b95622f0c2b1864b1626195c3ee8bbb0dda2df4b47967f261d196e55885ef0cb317f474d46579786158c4a88b8c8c97158c16e8ab08c5f16542db44798c4e158c3198877202e21d480a801d08560fc423c82cb2b6203fc12283fb0ef916de2158c07118a3224044863107de21dc43c9017098241b40fb81f918ea067c0ba83f106b64c4c47045ad918a4f5a2d3c62711d200746084595834a5a3427885631189160e080891a89872b4400e8b0088f3306c228d4671cd50e667b087870d9a19fc7b24161a5b2187c10f90c522b24e1429993930c350476a39939901720472068d4732732036c23c4007800e28e40b08231144a1e3c0688a5313be1142068c1610f1e001c51c8231144a10a40684161800e28e40b0860715122a2c1cc8a25203a0b7c666811f15061bb42ab84c30a1b21dc4f744c39092405c283906d018629ac09296ac8733001c51c8399292e4b9452989df15050e665448a8b000e28e452f953f141e409453a901d086603fc1cc8a5320b20b0c4608805063e0a24522439982c21094545860709862a0c37694370aae232c1cc885f1229130e0038a3901f203c421495d7024629ac0ba83f7096f09dca64941f07261bfc39d4161800e28e40b08a89096e08c451244b7898612da068d30501a2297a261c1611512001c51c8429049a297c3c780d0896f294c4ef8a8302c22a2425ac61d0ada4e120b0c0071472058416f84b51515113e476887682c7113c3be4161adca2892003c00702c2189c0b14161800e05840b1ca8902c6087c95492d90f1e4564996936f13620bb48db92e282c7001c3c78163260a297a0b1ca250f1e001c21480d082c312dc0b18a5f000e10a41a2905f02c1058e0b184b7944a001c54587dd096b5b5c54184b390ee11ee37688ec87a3040c0694163886e001c16b88ef1516551c80a82450486041408180d302c321dcb6b40d38fae405c01840d18f12291418a844523fa3a441448a7507ea0fc450795b314d5001e545816114a61bbc0688a890c4e001a068c61f25521e3c9c295ad1df9001e0038a5f1516294c377842302c210ac10f823d2d62390c65c8a831196153c2ae885f14fa18c48f6872109d6407c2a485bb10aa430406983f507a1001e5458a530dde058411388ef01a22a24313800681a31e3c1e9899c800f008c16184370846086cb588e431182232480a881d1006091412194d5114a017408181630066001c068445187a62a0a0b0ca2514a611440b095d714d5114652989df1506189c544861d218a15b438c8a8b0dde43d406195f122cd058651284211516416446088c91196200c3d3940302ea058452f84511512117e3c7909088a34164227c8cb10be5b5a0b0d015084e086c21b82c329aa090c40e825f069e0e4c1fb83f1089d00c60118425280608bca1b816100621e42227ca75034a283a226c19f11c1112e361872c8747595c73541198faa21d446093fd2a2618ca011c4b50746008c10c844b08a2113c2ca869f0c4a11349ef847b203a277408c80f911e227c42b1845f13a215ac2318ebe889b008c1d18451089e08642ca869f0c4a12d4286844d12ce25bc22f895f0bee130a22fc02308961134360855d08be12ca25ac595096a0e8c286953f120912d601191a70b0612dc48e8563096a18d225bc4b70745160e1d1953f11a511ee01183a30b4e160c2ab847a8b4f0e8c01185590cb5) (q (ReplayFast.packedGroup 6 0x3b2c2698d588f830c7474247bf83a6072c01247bdaa021d8c8f381d10f67233c3d947b78bde28323dac74b1ff11ece1ad83d88dfb1bfc37e808e8f3b1e74012452da62a14b23d7d5c30f7213923d6d3430c6919269e990bd0c923eda3cdc0db0f351ea629f85c48f3f42e401f84e4871f05f41c7413d8c6a220409e479d93b648da3cdc0ed01311e6629f85ca8f2f4e542e2474983861d223c8c56318e109b606d826c853710c43078587053608dc07681988f0317dca6f47658f0e21c2283c5e10a0d1d762a890c88e9306e401245078aae1bb43bc88c71192232c42d884d10be18b430386050a0e4ddc9b0474587d61b0c95f473d8372061410947358bee1cd239bc9db082d1cd6012825727891ca6184830d0cfa4ad2391c60526ad14165398a69039f0f7ca5741078a0a51cc08380b7039e02644ed864a8b5314142d4464f8f3e193a38ac01500120662389c5e316011c462f085e915fd1c162f287768c87190c44546eb802a121a209c5e12e1d09b6076802484d709ac13684128dd31afc37587328d6b0d441f095968cd70b2c33543cb87961d0435a43758cee07a2192d04b202a21d431393b0858f195491542718086085a0c1c9df187105de9599518827704ec25a8177027609c400390c5277a1c2c212818325f256dc63a4183abae31b20bbc13b08be04ec25a813b04e2001c862915902c24ef43858b4316ce2d3c0bb8b13020219cc5b74177883e1d4c385901d219a409407f819f16b210cc1a891790e6a0f841db8813102e202c80b880906ea0dcc3c08323064a060c0bb86790dca0b1a34fcb6f1c862cd2261d05922922292163c2c705210a56361930881df03bc83b413b8276001c14a84c3010e0d14af2450d8ac255aa14ac0070a1a0a5434f85631872523c5b7469f800e093434f862717862e34a168b128d3f18ccb2b8704852b1434003824d052a158c5e18c390b5b189c2ca429584e2087c14a86212466061427591ed2722186a14ac50d049a09c400385ad0c4e0a522d6cbc30dd22df214ac63310ee21ec80b87c50d3e1c8421583f7205a06349cc82950c22030c208835b1e1204e2286c271000e10a41a28711049a1c4c286856317861af45b7450d8b5a417c28645ad962642542d64713868a4142388c345059609c4481866b8e4249b44ae4413882619aa382cb6f003a2cd234fc69d1c86169c64c469da0da306a2d3d3e10c6504ee34e82710276001c2d38c5b2bd23274382869f186d1c16a1682c32b3e2db234fc007010e31cc20f8bc118b6040421b87dd16da414c09188c1118e232c0ba9015101a1e8c3d3823f27fa067c061869f07ea084c60285cd0df71b0c1f587768d3f10a462d8c8729220d441f082c106e6097c184843f297230122d3c0070df61a7c2d38b99171a0b0ca168e431626232483b88030186229237dcc5d17861b5e21b810100691a7e00387dd054e1a7a35ec42508f514b63dc852c8d3f1a7c5b7413b800e04ec0438c7305be575c5b644b7a9361bdcaad413b84e204ec25b940f0f121ce4782413b85be407407f90252956433400390510dae04eca7384778bc23a6a09dc6fb0276158c35e413b9d263a6445a813b0ad62f3c36984768daf39f407c8027036a078421480f1088236eca9894e71a8a51ec74d81350ad6424c36986d6896f09c4003843f087a0d3416f80f9203a03fc81294ab0df612dc2b1855f180e324c0528710896f407407c80ff096e04ec3828711a936556c13d8ca28e0b575c5f3413b80fe04ec9e087c2896f03c40b284b68df72d0c5ac94d116491af6aeb8c7485ef0bac17b84168d3b001c34e8c9d18ba32642ac86bd17861b6631387a920951af60038c9d0ab231749dc8c390d7a2dbc06494450cd91af636a82708d3b09c400386bd0d3a1c4438286d92bd21bec3744711a0a25792382c69d087e1b6437486fb010e31cc1f5831a8dd31ba45dd46fb91d23154374c6c326151b666028bdd11d22df235ec271000e1a7481294ab0d7a3a647718e83087e3ab436c86d50dd20aa41588e6d1db61bde3418ca28dd32ffcac38b248db31c1c34b8edc8dab19dc07c46bd84e2407407f902529564334003869d0afa03e429d8027014a1e2c3c6900728ea1c0435e86d503c2081421f919d1d3639f48498d450daf597c95046d58daa561c5ff8ca32ab51b565a18b67164a2d64376894a8d7b4094a3a9007219a06d480e8221085619dc0c590870d2e5164b568e9f082e5aec21f90692c011a960c682128d3f2d0c4748b128d3b158ca7d46978dda1bbc6184677831603b4b56402382e60092005c02300150a4601182908cd7008c435465980462212327c0230c9d190e01188828827008c3cd42718212117c335800702122b6c0b08a9d1602196430e827115620404a168ad1218a1e3c8ac84290e161d4c356864315e615dc31f85cd244e048caeb88c1270e05d4572953307b60b0498984130c5d190e08084250ac2406c7dc866c84e318740b08a9d219a40740388221218a1e3c8ac93850e16190c356854f114609c4568465995b6001c57c8161153a1bb42ad86591562407407f92a50ce5196606486588cd719ac33b468fa2ce4cd43f44677aa7e19da138c4292ba211141e390ad1c9e09c485b91ef073519de0848677096a042233bcb6f000e2d9c33b8b13218a1e3c848870b168619ee08086728cef) (ReplayFast.packedGroup 6 0x597c3c386cd0cfe1a0c70b43a788fa4f7c2fb963d09ce53cc3a483a68ccf51ec74c856310962f8456280f10bde0794a368b8080b713e40398055087e199c25b805a8ccf11f49ef85f709ce53ccafa868121be451a039d3ad27c601ca02dc43f09f2015402d856310962b143ee8665aa7e2ca202dcead091216646a6847d1d9a016c23a88410ffa120c16e8e830d421a8c8be80010b72391227cd01d00aa11f42a594270852228c2fb84f909ba153403585b929fe375cb09947d087e395491188950622212c332454d88fa22aa27cc47d114617dc80e92250a96509c24485991e2634cc21f82f90f061c6c2e594b32936212c4378ecd1d5a3a0c1f3923a88cb183c2e543a789a21a0486f8df285bb11f427394f30f0e46d20d7d27f2cd9037e93f84651e6e449a02ac1af09f214ec29c854f053e015431595010f1a1b4c2be88810eb61d7c41687dd2cbe1bf416e80df074e0c343fd82790f710b7636993df219a58d42dc828d05b914669ef93e307f21102039d203119e01cc8a344f9835e0a7c0d784830da6015427c965f26a913e602a8e988907233ca2a41af8852015428c84f9016218ac2be84eb035e15343c1891f088106be2be84eb1a4a120c7a1853719a60c3492b86ff0a2e06bc3c644f9816251f401e80ad002601ac0378751241e544427c95d28a33015480e8f132c32037e061854f085218ac369857d09d603c406f85190a2a1fdc01284850ff6199cb2f888100ee1b749f383c50881199e5ec904316f102561f383ed17c5015604a8055053f54ac9ef80b080ab18ac02a857d012a14ec92b853901fe153c369843f08521e34a809073049e556c37f829f27be178431a93d910ee030c80b87e104f20c4486c94a720461fec1d3cbd90db22de214fc6d30c5658d43d696910c060a3204ac62b00aa15f404a80b100fe40742a786d3087e0a7c2e68203041219c431a813d19ca21dc0618e550f061c6c80b85cb0c1e161437e9447283e22543f0429f8c5601542be809509d61b4c21f90650bc21d2c7578ee50ed200043c191f70a9a4f2c9d98832812b18ac02a857d012a4074369843f053e19c4672870b0f061c6c00083a7096e454ca5982fb05f249cca6e85ca874f153c2e6863510f61e9443b901708521f8429590a31102199c3b48e870e620e9a338c5b50a6e1e32333cdf719aa351c0978dbd05f20c040788519102e1e74938807c853f085410b81c303721e740c7874b20c9025680e862b00aa15f43ee843f0c06153c04a84b72406543c672952d11690256b1a8d4f0c6a3abc6fe886f10ee04bc0f6808b2ccd015621f805501fe0254a95963d0ce2199c369829e8ccf1b4c21f82d71d5a3b6c6a682bb0eda18d49ec8877202e1f8429588811d061a64333952f1cda19d44e190210b3e0e9427846678da63b6c75682bb08d23afc4dd86668ce3015421f80952a561b4c14f86d30c563ab476d8d4d0576234a14fc89314f5025636993df199a43349f180b1053e556c9aa96351d5a3b6c76c85b90ed2000202ac6d3087e166480e8055016219c404a82030412391470d87b11caa559a3d8cedb1d5a3a0c0f887f8812b3b6c04a8eac8ce31b4c2b1855f14f64d545dc8c530ea20404a9792031be102563b68ed880ab1b4c21f82d71a660be4180915326aa37ec76d8edd1a9a39b433880552cf243ac3f887b111ae078445f809491af18ac469d635106122fe2cf86d90d822f8245ad5010ec62442456d06d167520f623e85c9107a554a237c547244a11ba455c54b244a2272453c47d241d228e2a585470f0646fa44ec7830b9507568ad944d03a902de86681c9016d0c3eae2830e83ab57740ea489b9ebe3e6c1568f289133135403491350a512256a718895056254e244ace7105523a1a027c0432251011e023804f05620adc78c404f809e3d3a09acd591b9a04d477148938a9e4d54a9791529123107c5a9488f868a0b2c21493171ff507c676d8ead05623a0a0eec1dd1a6e351c0f88d4e85bb2ca416e8ac488cb01242328882911b19446e8488b8c2e2182444c54328d5221677282b11d091fce11187f291074adc1864881a11e4eb4992829f277648023f0c8810fc241b45bb4881a0da2f523f0c6270fc2412a439d54d046521be55b86d9154521ae5f086d91701219e03590f690c3578c20b40c1804a09b4060464b859a192a42ecb93071e2a9a428c5630ab23162425c5630ab2300a424d37d21cd211e1a8817929a5211625884a51b15210eb2b8630904b209477b483f920e41f4a03483d8f064e5241dc42d206d20de3079438906712144194835a26a0c42419c0ad1e8600f4a0f482d8f0620b22b4c6052dad09be38d82510dfa51c204cc36905ae43342dc80991d9e09dc2b48e6f0fd609ba418c6031db120be2b1855916d520b692b824e90571d8c1eb4825891e3b5a404c1971992389234dc5e3155911ce315880880c311d47fb847300c23a4434d8e051b723c02410c5e11ddd207e3138630902f06e40e1874913b657aa404ca7b2aa91fee3fd8809091e5bca404ced10952352a3fdcebd1d8612746a447f78446569a3fac4eb0a8a494c12847ef838a13323f6cab50fcf54fc58b47cf8bc62ad23e6cdf91b7e04bc6a5479d8f3a037c01247cb9bfa04bc6e147c78596105a3e1c43104da276c0c5823a805b0da416b866f04f239ec13a9591005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e243c580590a7a54940df804701ed06fe17582791f1d03de2f087b51ee63e9c13c828081e303dc901800f037654043b186b129662274470874b053603c207bc00f085217841af80f7088206fc0588e9b08ea48a4878961300d201ac2a641bf8852003c2f0835f0ce203de21f84b7016211f407b81bf09ba2254b09806900d622aa07bc0b108fa3abc07b8e8511460aa4abb80411cdd0d7e5248a012a7e285c188c7dd0a0e290a167c8812406540435894b311390a760cf859c84f7580439b40f19992065c71040278afe4d5a007c027260a003a032c47d04f5003e007806480e7367c72e81e31c5d016686a81bb0701003e14e800f0802509c23e856b004e01649ef85f704f601cc26f84610a7901ce3c9889880b30a740078401284e233c07f847d0ad6009c039807f2aee1f740788463008214a43c984df0b9a1eb42b18059062101ce14e800f0802509c467847d0ad6009c03985cd059e3b8c2b1835f06220e066ac8ebb055e3a421afc62101e6494c29e43118cca2b12167c2d7296e356409a8ee31dae0be418080f10ac61a8c73d89411dfa02dc5628b810cf25a34810429d804e10a4222829d004e4b6a14ec0270c56180c410400f801e009c3c542758e9258420b9c9db06110186342839a801f019400785430a76009c214806127be09d414f8069222250a484583f507ee08040b94275801e14ec2a1806104ea09ee2fb807280c30184013908a84eb009c2394061801e233c29d8027085243543c4853d07f219bc13c80610f26470c13a806910fe221c01f944e84eb250413a4061804e09d41fc83691a6a01a4443806084eb212c771412f8c4e412c8698c48801f003c032c0272ba1003e032800f004e10a486a87890e321d6c127812f04ea577c9d78cf31f1d09d69ce802721aa10a413a827b04f21d24679817308e509d69ce802721aa10a41888687088a4ebc679847304ea05ce4309610825f10a410f8677082e4ebc325874910c24a5c3a596112d5a1b4c23482f906021a42032c027085243543c481bb0e32093c03291af04f204bca268dd7004e40744a08172825f009c38c8789049e10a486a91af04f219bc1b4806080cb009c0078429043e105c032844506fa3c12007c00f05da0b34208812e84eb08040fe80510e9104be0138429088a37342398e05025e35641038201276e095a007c06506d20bac17682cf004e4354007866f00c30b5c2cc8dcd1cf611cc019848908fa09d476b87eb21e60182032c027085243548d7404780ca0e740234173909605ca125c3450cd5037e1a288dd053a092a02dc0712141009e0138055868a573c33540278852009c1af86dd11024f7c06f960f2c7a016c29d80550ad611f42fb854f0f1a4144b00838108ee584430b886122221ebc3a58e1688ef070ca949409082d0e069ef817286bf009c9ef80df2c1e016c29d80550bee10a421f95f52812436420b843f0ad617dc9ef854f09c21e34440875f2c0205cc25b84db112a0bec13c835e81bf015401385f700b610a41c084f9107a15ac220905103fa3a6c11b80df0e965b621c0c43f00aa016c2b580270bee4f7c2a784e1110220f40e181b902e612dc26d80a504ae22544ed82f9273902666b1830880a7584c878402780b60e0429d80272a024eb2013c05b070214eca808053085211041fc805b00aa014c013847508ed009e02d83810a761e3402a856b08fa122434080b7219a047c2d480270b721a842f780991d090e0602a805b0ad611f4029842908820e0444091fd25620f0ca8085cb22261c6c14d9619289a0a8a1c0c05300aa016c2a7856b0a32407423a83812562132e3a585e11dd50e0623a8381107911d626c84d72cbd0e06a7f965f247211da1b1c7631245014e02d843f00aa16fc029853b0f1a540483984b700d2136cb098894837f136426b955a81ef3abc7428885055e0e02029c5bf00aa016c2b5847d087e122436b88810ec6540472a914d03a622d41ea92550b96135c265836322a606fc0298009002616643a5829b01ee1f3423a8ef91072420c6e48ec71de64fdc6aa46d7896e136426d88952c2601ac41e45bf8b7e1a0602d854f00aa15ac0b945bfa19a015402d854f0ad6146411085350a761e342dc85bf0d02186a350ca91157e561c56246818c56178431185a908f1146680e817289f7480c3f7950e89f311f430784fb1a1513860e288b4874f489c5484173adba21ac0b986d925f62f6a0b9d2fb16f504ae5ba932317ad02fe33e95ba815310440b989da80e7139c270868121bd016e27c805500b601cc054806908524f7c0529111226a1d841849051262902a603984f900b601a4214825b0152584cb1e803f061a0c2428c8411059e0e6c342824f05fe1e32039c4f900b601a4039805508fa10fc1d386a127be17dc89a812b228e02fc3ce86d708fa0f3c30787b18b0a1fd236bc5590ac6214436b8bbe8f3b07c440086668d4301a4039825b0152584cb1e8043112a4f8c33386a12c1a1002350c5590ac62bf442894c51909199e741960b1d590e9e21f84f900b601a403f807301fe015423e8489074e4f7c8a386670ac62f845c084370069199e7668e830f5a3ab48c2878300010e9e034807f01fe10a487b80a92c7a010c01f93e3074e158c5628b2917ea0f9caea43a7ac7e1eb202dc4f900e6016c02a80ff28f602e41d386670ce3) (ReplayFast.packedGroup 6 0x7c42a7855d070227146118c7900620d2c237908d16ad0e0680b906d08c6167463341f1a02e390c005862b0702308c1a58e9903e23a6a1c0d01720da390c0cf800b0c561d8ca8088e1070230641a58e988913189c2f786312d1a592443b8c85033e405c3b188e108eb41b46384473987e49745a0400b8016153c2ab855908e60b5c2448a7b1426520c5318707045611f44ef8423058623044658a29202a217c2158475147a4074a3f90cd27c6339c2f1912d0bda36e477384331d1216e440e83ad00011226239800b0aae122456f90d1234e232c5ce885f1cd51226239800b21a2232c42f88c91006231c42d88c1202a1be421191a70586155c2a8854f091211d43e786310c0a163c27e82e489132ee47358af688eb189c21b8245048618c407f819f0d4511ce00585590aae11cc0078a5688e7002c2ab8473182a2b7c1a591a7173a17bc735854d10ee405c83692b1188911ce00591a70aae15442398489185e2b545c885ef086e11d2244d1a70aae153c1a5927701ce5ab4307815902ba03fc0878115007e0494008848928da2ad41c78ba889131734aa9866a88e7155c3f685570c4e10dc23984892dca2a82244c5ef08eb189c2ab854f0c6211bcb46887721aa5a245ae44738aae154457b847316c90d7e065835e801711d4244800b001e2b1c0d08c148913002c24493b90912003c38385e109e618d443a887710f22014408901709821e8c352901d01fe43349f1819f0ce6268c56a85ed0efa10cc1f383ff07fa1de43bb9661201e0ea41d986f30dca1a6432186c88ce71bb43398ee70e16555a352c63510ee405c36c92fb172113ce27986a52b0e17bc56a46a58bde2a4a279c63510ee1f5c80b946125f62ce2244c00f2906033423ad6dd21a1033600780cd140508ae8688a568257032cb1d4067884a08aa005c067001604ac1a58707234e17841a5863510ee405c0ff86ed0ae63b720ffd0d1172104ae00585731d31019e2f086a50c4e18cc43b901702560d2c03390d1181a5a3456340678d4a189c3198877202e002c244839f08fa15cca80871b03fe52cc76680671d0504ae35286270c6621d480a823d001613cc0dd812b1d3611d474c412b82562ada358c627047a0c44869854d09762cf2279c6a50c4e18cc43b9017001611f42b981ff033e074c0e582e901fe151c27980250146056a0ffd0d50ec65404470889d03fe183c2c3842b047248cc38a821c8d4b002c35286270c6621d480a84371ca603fc121819f0b9a15ccaba46a5886e002c2b9846f1dc51a8e2e695748d37109444846798bd61a6a005c5e10015192e33a849d221d002e33c85e10c56002c8d386d30c961e0c3518831000210ac10f85370702456c30185c31dca183c93b923304721da489b8bb5070a3aba351c42b106214dc1c081d30396180c10e85c30c1e08e2325c6d3085654040dd8b6906961c1c4188149029e08cc85586031d820a3432592de8d233ab43b48eda8c9737f43e08ee88c0f01f404b45a9a1a22b520ffc311115a07fc25d8c448017181c315860300160d2c74d400b8c56180c8d3800b0da618d443b87070b5206ec3258151087e053c7738ee51a9e556c6e189bb1d82164483245a9916a1a040cf96490b51192e3158b6880171b4c31586030c6a21dc80b8875202a04b4188864b00161a04095854d0d8a3b92340c7632a020d8c1f892550cdf1c6ca59400b8c6a21dc80b885d115a19bc00545a9a02e1f5c2d483bd89760ef233cc62b27d119be49681ff1355192e3258b948cd715442ab85ef15ed19965ae9415184d192e59f89af0015181e31588308b7f28a4a0a8a568b532e44a0a8b168a9b2e74b468c4c8a7b155c2ac8a128a5f2efc2ae8bb28183276c060452d8a7a1e2a1c6c41d108d02561f7809486ff0e341bf452587ee1a92033c6a300cd14662ea852489f7003c09d40ab897a02aa12dc06904b513e61a2901281331f4c165834519a610a404c44e187ce45da120c1e10481135e578855d15f911de0078a5088e739ac21295b910ed11be78893d7033e03fc2a6446388fa15cc237422b91e650da0d0c6ed019b113cb47400b8c4e18cc43b87d710ea40541159551019a0fec72982430342002a1cec57329c10e062b9853727cd0d7e2d390d10df2181c95e4311952a12ec56f42cf85123d8a14fc6f10e5d07c62b98602837f10bc0c8823280ab0d14165852f0b8a222438f400f80aa003a029c0532cbd00b67d28fee801f003c01693af2b69011e0f8843f1d31003e01693df001e10a43158047037e13ec0dd82cf0bee0fd436e95010a56183c30a86170da6233c72a914d27a2454c004857d05f214b20dfc00f005a4f7c0238429037e11f42fb829f096e027c18887870d9a3a34341867d1146444441a4311853e00b40df85f7001e4f7c02385e12c710a7e016843f05030fdcaf241bf801e00b49ef804708521b4c2f081bf088212dc44a829f008249cc17d82f91e8602b40e1828119ca537444e42818c5629ec2be81f0837f10fc74d820d2cbd011e2148a490622011a078c4252d61011e51586bd142d00b6078800f085200b4440844501ee0fc414d8808805b03c400784290b3218ac2f0835f1d223bbc301916d09123b5c88e8839215e03c467990d52ba21e2c023853d005a0fe207bc881240647f41e185ca80b3284c53c968d1479011e078842921aa)) (q (ReplayFast.packedGroup 6 0x1ac6216878710e2540c366469d943e12ec53c40f18566433a02cc0070bb218943188877202e016434e84bb1429019e8d3934100ce1764312863110ee405c35880f10352002c1a581d91c7903c65d884bb1619019e8d3800b01e22f0c0338b128d3b1894a0983fb2d610ef62ec86250c6221dc80b87d7077a1a72358c5d90c4a18c443b901710ea405426b86b08ebf2f0c5898ba52a8a0ef2078c62701e1144e38984f90a251c562ab9682849310b4b2e82cd06b60884a6b827904ee02cc090878d0f660922033c55700cd144e389835b085a0fc438a8513043e1cdca9a8417059a1c7c2ec86250c6221dc80b875f25f628f2289c7130e2a144c3cb469987de1a623cbc5d90c4a18c443b901729ca4bec51447618c4a210a3afc6252826135c1fd96b114c51c56389800b0a26001a1e0c429068a334c3e387d3078247b2389c00b0e2a1c4a39bc34b0b451c7e09090cc8e2b176431585fd08f11b6631586d88e2718ac00386d98696195a364d1a7000d1a7658b925d17511a6643c87a310f61e9436190491d16433a339c2d1223519ae3898c892d1a2f0a23ac1a908e913c61f78f83196a572c7c0414791c2248c0a380772276543208cd0b7219903c607881a521a613c480a855702322dba078cc8901e22d620c1c18316dd045e08b8e0127c9055e08a809d02ad12ce08a84b28b4f434434e44d7886e504a1cec2610dde3c8a005c0cd073a2bf400584d7001e2834567801d0c4e093455744d7873a169c066800b0db2135a2d3c0cd073a19cc567800b25a22abc31396a315f911d604483e303ed0e76005824d073a003c0668475177e2e2c51b852f8bde11ba23ac39d019a002c23a85a70ac6189c1ce800f019a5a3c43a90150d9214ba2d3c0cd00161edcb4695cf14e514be00e85a688eb17bcb4695cf19090e76066800b0a5e1a8c23a8bbf17161c8434c839c88eb002c066852f0d460d242d1811b08ea153c0ad93c9241647b223ac66b0c4e5a3c23a8875202a5a8c2d3452f8016046c0668715177e1c84865869917160e76297839c8e2b002c08d85ef019a189c3188877202e5a3400587152b9e2d5c865905918451c562f786270c621bce33288768cf307c4735466b8c4e165461a44758bde18d443b901706924ac423a8e4320da3062332d3c116d516a651b90d314e5169e5c590d3184514f6588925d1745122649d8634826b04d459940cd80160934066435f9432497452640cd86be033424489ff156a561c29e448986be03340058ab50ce62a9437885571c861224067853d951e10ac2834489919619e4244439d9c86232c42f839c845305d411444b3813a056a227c7211ad90d7e066835f0a7a189c3198877202e003c2d486ed0c4e113c319435f819a12cc313867306bd12ce00585510aae1b6457b435f8e0e002c1a4863310ee405c2d486ed1d3d068637c8b90819b19ac00780cd09660d7c2ac81a086bf15641af8b9089670334335800f147a155cb478877202e5942066c00b0cd6003c06685a70c4e156425986328b4f189c2ac86332b9e1992066c66b019a155c313800f0de6241a066c66b0c4e169c007948301991bce43b901704551b9650a80cf145919e636c8678873b046c3908635073a19e236cc7210d311b5e01e80ae8cd719ac364800b0692168c315811b23da1c849e4875f0d32474485a86030f2d1b26ae7800a8d4b155c378930e8d470d24165809903211a6608d839c8133039c04c466590ea21dc80a87d721a61992339d34100150466212811889f30fc427c466b80164d042f783490cd618d4735854f0aa2155c08d872129c22ee2335c87510ee40543eb901721a241b43358b07165a189c86992b1165d19ae9fe941909764ab447e862721a64ac43324643818602622a6c557278d14167ad87651eb113ce21982892c61122642f882926f511de2ab855914c5118e0cf9196832310ac07389552c665ab2018c3e308ad002e0058031001e06446078a5d15b23164428895083e3517443b41918062003c0058191141a2b3c57e81b18ac65b7472141918062002c0f885ef032259c400784630586108c0d8846f8ac64a5472141b1977e407407f93e30efa058c0d88c8488c730d45c58563203a03fc05b93d9071e030c0df8c18832311dc54382c308ee390c46488cb1006217c4528e6b018628dc80e93e3016e5ab40c8850483e317bc005803103e2003c237846310ee18d4a47882e88df54fc59944638fae405c9ea8e4316d507c6a9f8a2283631824460843307ce20744029595266504d692e8c18820b525409a40318016469c0188b970c4e2b642f7968d0c62312443b901720da1a0461f40318062002c8d38aaf177e04142b9847d03e206c41c78ba3084e54fc588821f08c6524c453912d2142427c20b823301ce0cda231d27704722e2c0618381858656720d8d1a703e22eac1f3847d0ae60e3ca9f8ba31622109c10f8381021e045409281b1046644b407080e7176a39021c0c21f084e11f42b994e1114e22ac93b823924663aec5da838483e3469c1c786811745041600591a7155e17bc5df8bb30a5e1b04b47887710f2405c3d1906d1c862e8c5c5834b25622eac1f3877680631784313863110f21e8c082800b15fa00c4b428abe820b17bc00584892d1a00c6313863110ee405c3eb9649033e51b4082810301fe10dc096800b1c86) (q (ReplayFast.packedGroup 6 0x94e1298255103900a62b880288c3f43148ac878f0a7616e432345b1951e06b454c402988fa44b401445a9884a108c54945a7883e109454b44df8be6137a29ec0290be6183c30883cf0c8d07de10d86290ba616040fb45338e963eba23ac58126c911ce1608349267d044e08987210ae650ba1ddc5710be653ca174cf572a310b567e08fe3094e3672082d6551a0a362202bc05716062bec08282d50e0e2b4c37689df153e434446488030f4a10ac74f83bb1422156c17443bb887e3acc1a48add1586535498386c32a160aa45738ef106b63a24b26919285ab015c57d8b0305aa28440438ae72bb223243d2855b0dda0ba69878ac285ab0b5421480e70466015c1a58afb16061bb41748d131d450ba64d080f085ab015c57d8b03153e1bb4ac38a1106960b5456186c30eca3a7216ac34b1d3d09661f58f88820b015c57d8b030dda267402b95e90fca284202bc0570e0e041457e878f28562b3a082c0570e0e1e3ca32934f15a9015e3c7805713a604145578429260a2b6422290cd203a2afc8629159119e0f1c748828915d504163c78161047a2834862930515b204047028f210a76041202bc9d300ae0584509910b1541015e0b086ed0f1e3bf467989d3085243144d886db088a0bec17787011eaa39ec33e80570d4228020b0c78f22b2431410f861f02c23b149c285330b610186441841100c104be0ec94da81e31d2c77c40bd8cd6497202cc4510c56002c02c80bd025e088412c901d219a333482b81db002239d4b5680f123290966315800b00b2042402980bd04b2487c43c84c10bb20b54511847516450b5602c862b001653940844259a43e21dc80b922716ad04be315800b00b2042405e8053025e089c16a85d90c4a5a3412c42d5826a17645d584d71cd60ba4624887701fe405c8658696825f014c05e862b0016016408485d90c4a114490f887510ee40543eb85a90a7a2d5c5d593dd27fa04bc3218c2284b304d45d5875907ce40e44349366821b0eec16a40598cca089c05e8053001618ac02c85ef0bfa169c90f8877202e1a5c0d48e4703b2415c0ed901d25a20964086816d08e51a5e5ae8e43184519968d3800b00a602f42d3921f10ee405c2ec86652d1a489c5884665a43e21dc80b87d717562d5ca0c84d727fa1b8c62480c31ff6308c33c8c848b4f32042f7968d0d3d14f62ec968d243e28dc5bd85a710f113c63ac964688e7088421596ad082e0b545da86b0826b06a40d38baa81bf214452e40bd81be04d410f901d085611441ad83f1081202f438f94a5037d1146005862b0bfa17bc23c40df81be04d4217821f22360fc4029800b0c5611442ec8473177e59ec43b8859202e390c5c58737146e158c81e8b7b02ea019c2784473826a037c1f88451243e21d480a91c907f618940b1445180a6002c315813b19321cdc2f785fd0d2e1c1c77340df8016014c09a8451243e21dc80b8875202a11cca0984d726f20fec07f877f0ca623f406f8c3e88a32eec2288c6c88e7194c5d143a382f605f45a6413580a6002c1d1921f10ee216480b813508e619949e08e431666144c288c175207911ce09a800b00a60e8c90f88770fae1a7492e8c71234e29a42b1869917c904d600580530746487c43b9017026a11cca728b111c86135c59984f9168111ce379921e826b002c02983a3243e21dc80b87d70a7a504c26b83fb08e61b6436f822f0186390c3bf851102691b7e029869c8db31a7492e8c70874704ec5b383a30d3d1b262b18a368d3f469c5dd469d8ca62d32335c1790dbd18064609337118d169e26084748a2710a412484f787e20b4a029c053025a104c270c5592d05104e005813a86830224ab441f789ee208a0c1c55725e9014e029818303ee1764005862b0e0e0d021ddc3370d6107de00586c88307060c02983bb03ed0ef60d481a714650eee2ec86250c6221dc80b800b0c561c1c1dd81ff0dda17f477343bb8e0e1764312863110ee405c005862b2826069c26b83fb0776520c3bf43bb8bfa3b9c72381d925620fc41a48eaf07de2f843788bc683ef060c02981f686bf18ac20941f7801618ac38385e10bfa3b9c1dd81f707e20fbc75741f78dda19aa0c1c0530306002c31581f70e0e17841a0c5fd1dce469ca4141f7801607dc00386250bb218c443b90172ca2504c1fd96b1045507de215800b0e0e07dc1af834927361c8408d91ed06820f141fc435f8bb218ac1af85570dda3b7477385730c010d7e31285d90c6221dc80b81ff09ae194c62241f7801610ac1af862703ed0d7e2f7863110ee405c2d3418380a6002c0c180070c4a176431888770fae405c868835e8307469c029800b03061764312863110ee405c3eb83bd28260fec28996b109c1144e92e88fd2831060e3af81830c4e503443b901709761a7a270d01720da2d4a0fbc5071785014e28980530e25019e17580e480a710b4005862b00a6087c02c8067203a51cc8668ccd20ae004473a823301e30bf432b4067800e1764312863110ea4054033824b2c81019e2ec86250c6221e43d184d709c228ca02cc00b0db1014e005806700b2525c005806700b2001c2ec86250c6221e43d184c110ee405c43a88110d3a06a402987890f0e1d4c1f183b901e207da029d4ab00a610fc3c390cd2c2a12da029d4ab00a51ac6aae878c80a71e1c3588ccd00a51e1e52484bb142d) (ReplayFast.packedGroup 6 0x9ac71d81212d5a18941ed862d29560bb417888791af61e8c9ad8aba81fb03f421383592082016207ec4fb0bb2407408f8ccd219a003c16b84270c56016427a80fd06d60fc41248513038e190c35385fd198e4464b22955b1a9e39bca8e8ec086d7433480e862b03b6585400885fd03ba0d7c21f865686b313ec90f887710b20d64acc851286b313ec90f887510c6176431294e5143e0d5e2c08090852318942f0810d8c6221dc42c903c818b0f94998409183521d642d540338442407486680ff023e0dac048810d0752284c4fe8a031412390c2d48219058610cc46088c71192201440e87a310061c3418f835906ae0e84a6a88a5075a00cc06282910d7e1dc21d4c36b04424074866811f012254fc80e80ff14320e9450f8423118210cc1f38805228a1c2c3c68753266504361b5864d04424074866811f01220dac213862b075204242ec921f2cae0432048c42706b60fc4204809113ee0cdca2c85032b35043680e811f199a4334315810d0d9a0f9ca6343a9875216dca47869287531ef42f783a886d7407408f8ccd084e120c8208125098a0fc41b5464d8bc21bd21d4c6cd0752158c32686990c690ea61d48b388deb1b9cb71948f0ac62b52373ca9308de2a82366cb2f08de2d72349d53f167119362b1863510ee405c23792271631178e41f8a2886bb188c1ae45678aba5a8a1d4c2c3084610cc1f3816326661df4304875311822334413878d100a0eb4a1a4319902220141f2945b06320ea22a3ce43140513162d18427203a4334666811f024a5ab4b5d82d32a0d120e820800a874b28a47218a1886ef178c2e78ada86d7333486681db1cea407421794a9021a41e2190c3a506410d562b7875101b246ec262924286a713ec18bc5d70ec10a2e27d8a4c84fb175c09d426b8ac6156457e4045808a00fc0a9410d8442393c0868416840f106c21b836a8293409c40d935a828310acb0f40238142081c0114117a0da06041bb406380c6045c8d38ba6822f018c63b834918860d2c60e827d26d22d4482c88c91006535412f88c117d21bbc00182190586108c21b936d103a1c2c1a781f50ade13ac3fc843d087e152420b814523525a52031d1a702820d2413e93690696045c07f814503ea120c21f84b716fe26045e88b2700c62f7a08bc27d0ade09f49b495fd02820d2c0a481f509d610fc2a4870b0f06045c5bf8bd1164e107c21b82c30dde416432688c1100e2074ab086cc822f07d413e84eb0a921e0c38583490a8e480c0a4936902820d2c21f95fd083e4c1c5c78b3704d610dc82986c307d623041cc880505120c5c08b8c2484d710fc36183eb1c1a38248e68e0a829305041a4834b18264c1c5ef4141a34e09f49b48b7104320d2462f834b18760b0c20d8c092be627d427a812d178a10dc1a98149028209ac2b3885307d641b429993a31182231c37386f506aa20143ff828b0cb10d4e5e2827d0ade0d2462f843704fa4da45b88219069630ec161841b181257cc0fa84eb087e1524385878307d641b43e493a31182322c402956084d739b49c0906680c710dc16186ef0436107c82c90f5018a193446088c90fc6201c40e8803047e451418f870d06aa0d4ca6a80630e1e09aa326d01721cd0dae16186ef0a660dac871864c857b116c86e428b85160c8434982bc8a674e3417042a98552359c7a682b31e2d0ab640487fa8557003400481de84fb469c13e42a985520ab415c8d7485533ddc1558da684fb0d2c1a4870729321ed4299827d1cd2052c0a88819056240ac41188292be60aa46f08f6910423daa414d4990e0e37647368f3d09fa30cc63793071935208ea4c87071e5e378c7d08f9f2be6208627e8c33260e31ba40cce550ff10ac640c82b1056e0aa47ba42b19e960ac478a48199f523cbc1568f6284fb0d2c13e92ab0f6a1c1ca4c9695232619fc77c427d8f6a0d2ca4c8707069214cc407827f04fa194400482a31003200440bc81705620aec6b948179eea0abc6d24533a9321c1c5e88be918022dfc5ef8c092bb2108c10d82c3086e230401d881d06d614ca407c80f102e0ad415b8da4902f361415c8fa8901f3cbc7a582bb1ac92026404884505a9202624f84ab095a363a400cfa91b0a0acc7b141eb9c3a384c0f58d368ffb36747e984991b251fee6c68d9a8f3b1e745c747f9a406120c2a547f5858600ea3f8cb8f0f3a2e9a3f7c2330c451fae0b391188fcb038ca2b47ad83c21eb23f0c213041e029c2fd47d3814e50123e7c34b0db91f36277820e8f6f1b0c1f587b68d9b2fa41a88bf28d4f0fc41ad964d0d9a464c35389228f8310849d547b79f0a4aac78d47b5887e07d23d5c3fd0f551ece0d283e71cc51eb62ee87108f3b09845bf4797814e15e40aa469fab92203c34f4137900a218c1908287026e4d4c85d478782361c84a84475f8aa655fa0ced559033a51da38fc20f0b72085a389c34705964c62380c3f30a3503a61a382cb01d11bce08a80248de3159410746df82361b6e2b989688db3025c0a946b180220852350c75907ca06b4aac881908ad1a7e20e93ea8d3b4b4c99095c8822f558440e40e981d2045a34bd2f708ad19be04d80248a370d6c28d466b81864e62332c7592ab2174c431934a896715cc2594643a1764954337878c830f061c0c78024898b15cc2624455849e1152166c2cd267509562c085d32265)))) (q (q (ReplayFast.packedGroup 6 0x118e02c8ab088a318cca0686c8889b390c5834413951e41645524103ab464982069c0eb0619017621b86271e224f5c318805d020621dc80b905901a501962b780a700ca10021d3c56f27690dde275942708fa186c8a087b0862f03ac3e940fd806604245c9862701fa5b9459d40fd821200cc5c9831706ee03f421487cf187a10d41a580e70126054c07f803486ef04241bb8c0a862f042452c83a7181613ec20983171675104e08487dd09c230fa1d3c10906ef00cc2d68b9280bf029c02f436badde029c0ba846304290d9e0ba813881bf11dc06f431f86b610bc0c69399053b15943e642459c86157497a410d814e0fdc14e94270bee063c08786b0821303f40198109021a0c7c31382452dca16545954245837a16545e3410d806603f4084824509f659ec43a9015287e21dc00783f727820d9cb3d887710b2175c313842702c6043481d83fb06b605d4788931308990d9e2138e1506be17b42838c4886bf063410f83f7084e0d6c48182f705a5091601980fd0212189c2ca8c151496158c12296e3165509162138e150a0e303a084c109048a2e0c18fc34b20a109160848b9d08460fdc1228e431612232c3d3885f045a59ec0ba8b99053a2e54188c55d2dc50a762fb96ee821328bc5ce810903622e0c27d96e32d062c2470a8b96848b10bc0c696fd0a0e2e5a0dec3f7084e11041a5818d2d5a146caff814b096d04360868b4282730fdc2138243048a067c07f820f0f9a026c0508411246e39d2090c7530c85043674a8b3c81fb03f456b80331726189c0868c41037a504a086c0fd188a2b5c22880331726189c2cc8679181613ec9b4831e821328bc2b18b9c81fb00cc07e8adf021204342f08a9500662a9c3138842821b109c9b4850715b103f6084805901fa4da431385ef2d1a18c443b810d2782058c1fd94131e220a745a1410daa7e2cf207ed36901f90426084805908262b7c38a8ad882130424086800f09f60ddc3128139140a2b7c0908a94827304e4084810d001e0ddc27d81a71cd621dc43c84c12782286c1a08b1a8273042408684fb0c4a003c1bb8a2f173a2c24090c5632d1504360908627027217bc735887727820d7c50d41098212003c27d948d06ee18940ba810c8213048431381090273281456f801d158d04262f781210c4e18acb468631027221d480a8183021247240dec3fb02c5060e10f84092a022ed483b4139981a19e46264121954e28bc5ce852f170503f6a9f8b0881a30bcc17885288067469c01980fd01a24f7c620967b10f21e8c2eb8bd5204a30f462287590189034618893df02760fdc6b880d1037a52ac0908625203a03fc09c8a6314ba175c0c184ba82732144319945f10f601fc3e284b7027203245ed4359833e461a188d3df02760fdc81290cd29560c446268be10bae0f94b0384b68623385409090cd033e189432f83108243189450d8b4716362cf42b185d70eb21b0c1f281208623296c3ac835881fb469c07e41218c5a4d1c3ba40fd806603f456b812100a630fa090c03301fa2964622856315ae17bcb47846f10ee302c80b87dd244e22b207ec03301fa281456f856306ce002c56c8adb06ee18943168877202e0dac090831086d74f1c563436781fa2b7c502856305be5b8c54a40fd80b2109c3158367021218942ec82df01fa487c43a887710c62164a728581207602440ba8513167903f6315810906d6298c07e8a4a86d718ac08485d929ca0d7a1b3c00f208217bc1b3953f14350d9ea9f835f968e11bc595431f907e2cea019d1a700650c6660f90d118e100ce01983a7063e003c18c8007147e40948668a65033e29bc2eb836a86330c7c1d380330daa13ec812901d01fe0d7c1538c6517d61d6418c8668863f0e9c0198367149a0b0c5379025203a299407f84331c862304402831f051228fa1b3c3a700660d9c9ef813b08d60a9c3128931183d11ae3128b2d16a6175c2b186ce86bf2d4c5a48b1d0bae0d7a1b3c3a700660884812901d219a06d421581650e96105c1b39601058e1e3416f853b11fa11ac7f545418e860d9a235c5590f21115e06480c718310e9e01983a708ae11ac5038a1d29ca13ea235c3a70066115c27d862508d62a5c32f8ae888d70e9c019845709f6189441f84fb243e2d4c2b186991639115e2358457140d11ae007813b08ae1f74571826b84d65a0a22bc7dd08a10e9e0198457074e281ca9f8a1c874f00cc22b83a708ae00cc235953f165911ae2f7846f2a7e2d4a22bc03308d6115c503446b806611ac564842b090604ec57484c58c4a0072235c03308af0b7c22843a9965a00745a943a7940e2ba4564942d152d0d762358e691ad500ce8d3803282cb4074a2c8337200e1e32019c0330c564f7c1d3842d07ee4094828901d01a203e40b282772992019c1c9873b28ea1a143c6883b0a820d721d3cd7100650d7e361835e8067469c019436b8d860e821acc987244d03f64e58e42806718ac2138033001e43340cf80fd06b2001c42a8a0114261b0c1d0836b14110e863ac83e508ae206c3ba436b87e2092428986430d4e17f466396451ac10d7e3ac83e506324d2a1acc4fb06b2144c148c17505210d6627d80fd0242433400794ab2c2a189431585fd0bc218c41af8877202e0e9c74d843f096d048680e811f199a433400784270c564104a398125027643dc2fe85e1098a) (q (ReplayFast.packedGroup 6 0x59c41538ab483e303540a78183a02a19a20a7d43f2096282206ac625156a27fc2b185d7003a18d45528877291a216423a40bf884e5c22048c01901fa00cc26b80908177393471f843f1c79024602c85d9084e189490f887710f221643d1859501220fc49e080bb017e2c5c9d28b04817f5664a4640bb86b62c1c81d821f0c4205d405d911a8123487c43a886300b202fc2ec86250b0253940488b0c817f18942ec921f10ea218c2ca87dd06ae2e1a05dc23b20f2014e33180ba803303f4019801901aa13ec1a59051017e189c213814f09ea014c58085570dda0e442838a9c829f02fc27084fb069603ac21b826f27ae03fc9ba40d581fa00cc00c80bf086e189c10d8427030613d40f883f70e0e053c61c82c313be2dbc0c69399018603520a7c13b0aae503443b901713ce1bb425d8edd166a41440a7939883e313d431380531602279c5684183806603f400c80bf03e20fdc2138183193230c41c0822d01864e645b3418387ee10dc313822b02760a3c61c8b6f030618c42e6836b0bd6324a147c13b025a08ac1fb84370c4e16b44cd8b3500ba17341b585eb185507c601980fd003207c405f422ba6d204ea0f8c62709c208ac0f8883f15a107c613781f0845b108416184370436416446088c91196207440187a7069e535475a822c83e3189c0f8883f160109be315871083e3189c0f886308457189c09d936916de2cd454e8e430706232a05fcbc3027602fc5dd851320a20d2c5be8b8d037a0a3c11540bf978604ec1378b8d069603ac8288ab117862df409d834b0d860fbc14f83f1175a0a2473e8e9d017e464a14fcb7d17861b0c2138f8522de1a9c8c986e1175909be213813b26d22c4c21282190586416437788c11192232c40187a705c2500c12f817504de0fdca9f8ab084df0b4c1c99579175908ae58b8b050aae05563618362821b200c3e040d5a1a2108c37c82e6819b4f6ca0a401981fa006408683250c4e13d406683f70a5603540aa905103760d2c115826f13be309ca8f8bd284df13d43838b3916522d7437c83e51d6508ae21b86270aae5034729887710f6405c3d284bb09ea1c1c1158b190dda4c3a115c6f9053e0c747444155801e055443b940d045641842df415589ea520c80b94190749043600c80fd0066035408684f5019a0fdc295905103760d2c1bb87070dda155c76e814f02a2371c25b964316e504360078155021a4ee4ac38b9082ab28549dc8b06821b28b41478a3c81ab006427a80cd08ee0fdc06a8d7081b329ec2be869080730a241f280358d860e6200cc019007203f401a83f701aa109c220834b01b2189cb72810c827315cc16e410d8b2a2cca06cc3f7084e11041a5852b037610dc08686d302aa1784851862727ae18c407f887510ee0e9c80a87d701b2272409c41558ade0fdc06a842708820d2c9d7852b2146189c2f093d70c623c4407f8875033e0e9ca84901501b21e0c0aa8139000243fc104889506f62c7a0c1c8770fae21d480a84212ce608b4061836681ab428c0c6939901aa038410e87490136083a01ac0350031011e2ca8a18806b003c6b840198072006407e84370bc2002c9b486270c564f5c3188f1101fe21dc0cf9509284e405c2ce8603006a011c2d4877c808f189cb46883f165e2d742b38b54806b0d2c07585c704dd006607e800b001e10dc2138047043e188483b8183046e0d340dd8441070a2ed400c8034808f003c21b86270bc259c47888631033e21dc2ce9017008e390c2f18a1287131e0c9e5404794065a34527403981fa00cc023803886c741747214157814219ba023c157008e0fdc2958bab16f60c460dd951e808f38541fb852b275e41440dd834b021a15bc369804706ee0c441b18e430702173446488cb0186200c3d394d52806097c0ba80e5042e084c99d80a10e910c461888b8886ef2ec4a8f8b8086c7390c46488cb1006217ca6a863504be157444a8b78808f2c5c5828b0f0aba011a17fc8f702c5055e0078157146e2e2c0d88bbe82af178470a800f02ae0bfc516832397220a9c58342ff857a523c51e831114690af658b846f1429055e70a800f0bee13ac2b58157079e4eba0abc56b0c1e185c1bb403981fa00cc01c800b26d21fb415e815705fe2a8c2f09227118e1a043d1968515550bfe15e953f02af002c9b48b07151e0d2c075856f06461574587840102ae1c6c38c826f0caa1d6c2c2852d08aa455c17f834b01d6334c9b496930a521f941c48f2b09a613446b58b04864717bc31a869916090af600593690fda002c9b4856f05ae0af421085e10646104c1c088c1118e5b8c0b180c3100a216c2ae8605155a163ca13840108b603fc385833721da4514204843315550c8ea9e8e42857b0b5c0058a8f089a2304465880510be5a3c2ae8b0f284e100407f870b228a0c8c219828706c62c3201cc00f007258943f681b113fe54fc50a4039801e00e45c88aa5145a158c2f786350d322dca01cc00f0016060c310821f09d6186c2bf84230bc20b0c15e8ab5147a2ec43be816308660f9c46088c71196182440e93330982216c3d1885f0eae0ebc2c785930eee4cf41a0803920dd0af621185e105861bbc721846f118e232446589ff10b6200c42f82e52d1e163c061854f0579144e0298ab085cf2304464881d10060d3ca6182e689c3016457c4477a49613ea235c0591601) (ReplayFast.packedGroup 6 0xe6448183f5050a05d4b56814b0de10e662f6930717dd0e16313936918e2390c12288c1118e319c431885b014e40ecaac817518c25ab41fa86f086ab06dc9b482d100322e8c3298bba836f0b4400c81b706ee0bfc0e0cb17260e2c120dbc3990c4e06dc21096270c6106de3138b4d169e108c3be83851182231c053901510c6216caac903b169205d41fa8787041e03f40cf81c1036e10dc12380ff06a90e665d48ba50dde1a521c8c34923310e165a9856716950e0eaeb8b0e86f741b4300801686ef189c1b5c41b02c50d9e3a5900282930f840a443318836098419843598c4e0d5e20f816286730fac1b9433187ba5782197d06d2202165a192d5cf02750c8ea6c88a0863f1894487431d82ea4d5a17fd5ab0fae21dc2f0856922650b469ef824d0066469c153c65302750a362eb828c84af095c2fd429187c24d6a146c3e109e107ce1a881f2850b173c4ba41f387c21a7a0dec11b02a5053625d86ed050900be211802e82632e442838b8a82133714ac2406d94a2141c52b404781fe51da00cc36900da00cc00c8625054e011c0848147026206f4148413186d201b4019814700321894153804702120634b568e15297640b42cc85e10c6221ec3d28877202e18ac17f96510ab207cc38386ed1dce3b7439785fb097e1c2c68541098b2a2c1a023c36900da00642eb804706d2051c0368109086e006431285990c5618c47888877033e216423a828c808f0da40368019008e166413e404786d2051c1fb806d021210dc15380190c4a166431593d72ce23c4407f8047033e06348168e152d5a14944a381310bf6131c0a6920e85571864abe42a786d201b400c85d706d201b43b08018851b0fdc3f0423b8bae59c20f9c1ff177d04f63778bbe8263085c10785cd2c9501b60a3936300d901de1f9831e80db178403b8131027a051c0c6902d1c2a5ab44a3870722c200f4a4180ad1dce1364036413d826204f4313863110ee189c9e08046827b09340988077028e28ac50a9227118e07cc51e87a32d0a28ca098c0770262051c0c6807f205a3854b5680c322c204f42a78721243507ce1fb842703e504c609886270c6221dc80b8875202a01dc11d943f0276561411d814707ee109c313863110ee0a349e084ef1632082481a428d88220e7c21a93d701fe0b74a9089b68477051c1fb84270c4e18c443b90172b0a051c0f99227165d04c603b807f028e18ac098818d0476189409d902d1c2a5ab43089161089d08ee0a3818d049a3854b5680c30b2a546c09e4131849a04c20f9c35b01b213ba098c32308de523c58b412b82563c2c5c54077828e0fdc03b40d986b6552c11d818680ef051c03b8217031e085421380d90e4247b409890a506861044168874928ea421ca4f40d9828e0d6caa5823b030e4c4c8f6407783e609340a3862b00ee38540c69399128e599410781df0b7217dc00086d301b101de213814720a207cc126828d00ee0b742fb84b7234a1b4c19481c322a6083c1d8837e80ef051c03b818f05563d14a4d832f054e464a155d1532ab6527419782a7a8ea1e3203bc20f00ee0aac78f428d8c5607cc2e6824d028e0a3409d85f70e4247b438f85b502623394abd428d8c4a18c443a8877202a405c153943f17ea2f2c82c8b1e83e7051c1ad954b084e414411d818706b6109cac7931320f242ec331832f03e508ee112867280ef454caad807703be4694006917283573d746bf82b31f31051e0a38369012213e41254147851a01640d5831d2cf621dc80b8875202a0c94a1f833107e208ec217821f06b6218c00583690122446c168814726261d4c092835926a108ee146805903560c74b3d8877202e0c9443a85d7202a50fc198836901224b2411d433195d643445654325955e4344552431d80b2002c2318af908d62b4431389e6851b0da404887870519051e1ad8427028d0b7638e94f6851b0da404890910bc20da404891ed0e4218ac16e8427087e0a34275829f0ad617f42a4854519c60cac359862e851b18ac30180b10da63abc6a78ee505765a44146917120c90b762f0836901221c8431586571d36100430142a79702390c5b9429fa84e0cc420042918b2a2dca147d58110ed0416b2a81051a0a33744f0426f892e3f62135c4db0a5109a60209240848736041348f9a847708ec9e089fc84774f04373422b8ea64e1a0f8c339214e52020d5c369049a02420a7c1250465035636185d70c4a1d641f28775115e22c445c88051022405c42f945b260618b439283fd0efd024607e80190122053c01980d5035610dc1f8835b084e1784788819f11c20a4498941ab83e208ea06ac625045621d443b901501aa09bc21b826b2982090ca2482d711a2284c4fe81ab07a109be9e08a8e845718942cc863104564bba135c87510ee405480b94c10a8e284a06ac3f106b6109c31285e12cf621d443b901510b2035421b8243045b067c81d88e102ea4c4a06ac9ff01aa09ac557422b918a158c42a414f829e0244213801901fa00cc116823b086e17841158f11035a2bbc2838aea84772ad438a8aae845b024400c80fd00664da40f884370455060e0c1943e84571784b3d8f1110ee4f042d841f1a6d21894b728a8e829f00cc00c809101fa07c4b3d8875202a053c55a89ff155e158cb4141f18122006407e803303e218ac2cc81d90bfa178472390e90b62))) (q (ReplayFast.packedGroup 6 0x7fc02f8b5d08520d2c8288b530d360d44146906d16de230446388cb27be203442f8b1726e2086c313843504be2074160888b061203ac07180d716d609d43ae8b6480bf005c214834b00be019604980e7046619dc0a9818503321bca02fc01703fe0d5402f855700ca41b437688c90f4a4c3c58f406580be0d541a883e1067e41b414686ed2622230446388c902ea20443ff87a30f4a0afc59280651642029c2fb8138867f0d541f0835100be13d41b4833f002e07fc214834b115a107c14686ed1182231c4648b4310921e8c3d293df00ca097c5848b3f043610d40538b1b0376207470b82c102ed017e1aa801703fe0d2c1ab8b5701d641b402f88c716aa1e8c2f586fb163d0d5e1ab8355002e10a41a5835108660f8420f906d051a4c4446088c702ea20443ff880d0f464dc412f82bf16460d8c075821b2a9e0c2215fc4330d860a24b4282bf0766173403f932e86c72c149ef8b2486af0d5419f801703fe0d2c59e8b4120da0f8407588c700be1e8cb2994f9167d0d5619f801703fe0d2c07e835520a22d2458e86ed0d860a240dd850486ab0cfc07e801703fe10a41a59051088206ec5a68b1d01d615bc361805f02ba17843698b49051208347b6433f802e07fc12543318b0e09d2197c7d30966025a06cc3f301b1045e20e8116863b109c35342e988220ba20c8c34b032107c60f893ac8633002c27042d18856120a166c5cd10110af632a8454850b15c429e4077a49601da122c42b273507fe21487ce838303f462141b785ae005a048c369012105c60b885408333035c166405983c201620a4c79f033104c6218887281d310441e5406d81d200ca032c5eb036d009ea338632802f04c431380650032005c1ab8c1e802f17840e08149085604c403281ff004e189c2b18016804f087c0368621046e47940ba802683ff019409886270382006452685632dae2f2436181fe8383052409886270436019400c936903821d2c3838245186a17841bd80170afe16042a88c39185e17dcb0885a50372070c27f821d1bcd09160a481c100ca17849b4842b20da141c4638745179907060a493690856019400c8c1f0a0e30620a4c13100ca05240e095d700ca178483688c70f461bec58c41c185fe2ce20a4c62700325b9459640cd819a4e6a0a0c3eb2ac504c6168806500322e145c881410856052451685630bc20704098414980ca0b440a0842b26d204c20a0c2d100ca00645c282ff160d04f6313801c82171b4c44a40658b5a04f4215810b00ca0b4400c874b08461df446388c911962034401885f0282052412285e1050a04ec2fb8eea850b1894142801702ea15649198621177d09161688065027a0064211877d118e20344648803021610ac465885f028205243a585630dde0af42fb85e1048a3f947f981750e0e145c91942bd898a04ea0a4ca3d0dde4e9c5154141975228c42b18507005e4dac5d1870b0c4a10045d240ddabda41dc06e8734827b16b403282d1003204f40a095d70bc20af20a0cba9285a2c2a09eca3d14624c1c515410b85a20064085813d0bc20504313836b065d05062378bb8827b042c09e86270abe177caa4862c827b00643a5810b0abe052403282d10c56050418c817524665ab431092830afa1c1c7e28feb08ba04f218cc55f0bbe0916391801683ff21ec43c87a50f461cc4745876e8383005c3108605063a08da0a0c55f17521b041b1410b80ca0b4400c810b146a0ddc533410b803201942f0814905a2042c31383770281042e2158a31038228f4302850726ae28dc0ba810a8293178416880190292108c23d8318829305242af848900ca0b4400c81ff0c4e005c1d441ff8abe122415e414980ca0b4400c8331048a108419f8627029207fa19fca31038206043914245942a28a431382448663288451a8a67084205260c08148865f0074635431987062e820ffca6f0ace299a0e0c245147905061228a6e819b10340a040658bc20064066874b05a20194113936908561c1c0ff906d118e2324465880d0f461e9442f81c1051e189c316831918061be42a885a50bee2ff218cc6ef036e15347f985f717ed0a3e5c0850716f507fe211801905a223f43bf88c90f4a07fc31387a083ff2ea45bb86a5174506de360855d0ede3a2c3954065819a0b4400c806520da232c42f881f036d0706211826107d64c1c198837316ba0d3c1fa93a8836f0b4400c80cd00ca070483688cb0f4e231c42d880d036e0e0c05385f725aa596496981810c0a030c197939f2d16116c5bd854f09d21d9429441b7a0da231c3d1885b0b3e1c141f58b81160a0914302965880cb16b45d48b0b16ee1b0c1b1814d0aba2e8c0328ba08293189c14786308283046c19f40cd829213d400c8707019a06dc0ff821b0c4e1d2c0a08319278e1be41cc8f510b020984603431983fe189c2a6814883ff06dc0a482d103fe18945e1930716f907fe00c874b09ea1c1c2a681ff1786230446386f9278e216c2c08d2d0e1106de0a484f505a200640db86270a9a0c6463a93c7118e232c42d81f6819b0524168801906aa0e1410d8627019a15349e383990b022dba1ccd0d11182373c32e4385870a189496a8b12870b4b542a68b1686ab06dc31380cd0a9a2d4a0dbcba50c4a15345d440cd8c4e03320a4c1b726d200641aa814918da32649838bfe829300641c293690292) (q (ReplayFast.packedGroup 6 0x414408e834c81071b54048405f8016021a02cc01d00be020c02c4091801630745368c7705864ee4ace958318dd020e00e805f0016020c53687dd18ee31bc2848be8810710c40c6835b07e64bb202fc05f00cb002c0438a3b1d2a29da02fc00b18c63a545d3401d803a08c4005805f003a409462586d50eb20f842e981091825017e005801d06d2087c81290cd036a017c16f842b00ca1b540b294990e0e105cb0087591df501960058c8327721b54612405f8016409453b875907c201769e1906c803b058400e405382ea00ca013c2b728750076005801d18be41b42e988c70f461bec5ef401d801600740138bc520da174c46387a30df62dfa013c101004d00ce2c085d326ad009e013842b06d2166410f80590066188483b91e5246605c40c2841700a6162a019c00b06d200ca02cc34d120500ce3a5949920da1c1c4638e1110b652ec28896ac804f10dc314821b20da230446388cd202a201442d87a328ee091c0cf80270016322c5f985d30df5009e215841f0b32087c1fa9571104e0b0420b83610a225ab4109820f01b6095a00ec00b151a41b42e988c70f461bec5234019801607d2007c3451205002e00e8093001600740078017868a10a48f6872112ba334c07487c68017009c00c800b003a005c019805923da14bc5c28e6b0bde21e4b4684c1182e1d8c5e4813b034e0d0202cc00b002e00cc00c801d175217bc735968d10f231942608beb0682069c1924033802e00645378a310cf2293200bc01700322b245038ae9027a2aa2005c00b004f093400e400b871e05fc01380170015009e01987dd002e00cc00e86530276016402e8563004e189c0d8405d802e27fc50186272d46153cae785ba80b30d6455a400b80160a9a019c01d0066016402e8a8f156a27fca168aa480bb0164313836902c5016600e801700670b2c1a28429219647b4390895d24da334c860401d803a078402c809100be4da402e803301fa54fc5a98b0b086e15bc2f7867927ae2cb407f834b2d99017e02f801d071e00ca02fc05d01fa00740f0809100b2017c2c18ba90bde158c2378635170a21dc27d88590c4a019423a948c80cb17bc2b1968b1615017e5188a6f029a19e4145405d871e007602e91a700ba00cc0bf801c80bb007402f805d0106003c06a806501f9035600e805d0106003c09d805f012203540988083001e037c09d405d80be09d402f8091003a017409684fb01aa04c64748653155103563298ae880bb035402f809102622a5c554890b0bc20172098d06d1196217c90b81b681bf194c50340d580be024457495d71541017e00e805f001e04ec31281370fba035407e80df121d03563ee805f001e04ec3128131028223a4228856310f61e943ee84290ca60a3c98780d50dda2eac1af8ba28283175cb388bbf02825a0a098c7dd00be003c09d8625085209f4318887510ee21640c181d707ee0634828835f273204c4aff82f912561cec46195af0dda225452141d78ca6141c53441838c4a28f4543821b2d0616043844137803a04dc07e805f02ff003c1534137803a060c0bf805f001e04ec312842904762c5c329967b0bae2c2c43a887710f20fdc402886310b2405c3d185810efa40ec1ff83fb02ea04dc586875926b64d6432d83208307017c00e817f142a10dc02f800f0276194c50e83f7085259ec0c185d710ee287c788885906b608b20bfc05f06a6007209bc35b026e41e43858502805f05fc829401d846a005c00c862b003a0b442fe84ca803b08d400b801d15be2a54563942d234e281200ec235234e08d4019801703ae08d40198253002e00642d386ef1c860b0c460828d21ca158c00e802f0c12189438592d7153a1e343b18a98851b575c4fe4253802e2b54550948f234e284a11ac017046a020c0d8825315be2b1c09e8a048363020c00b8aa5156a06c44ff42538106005c00c835915d223a45034235846a094a13ac0fd2bae2a52129c017003206dc55441638b4e058a11ac0170032169c23d41d7abae2a4a041d369010506de17f8a8e82ff4b5c460414d89ae28c20a3c06b03ad05062b18559177d04e68a892af046904468d4960281271e1c041c05f00b2002c041862701260c64580814709da2b92049c05900be051c049865315c5024e02f81470106189c02c865315d25ac420c85a70a0e2ba2041c05f234e01640a38aa90016194c55840658ca62b6a02fc01700ca017c1a386de80db030c2a7815c80bf017c04980fd002e01b40328199069607fc1979051001a2ea45bb8b9f066203545d24065802e4d04032805f8c4e5b9402f40658106005c1a5842903fe11043698065177243bc5bc406587b6017c00b806d203a43349ef8111036a42dc1008065012e05742a7813920a6230446388110ffe1e8c18f8c7b17f20d4415f413998fe0a34649409385fe017a041c01726821b4c02f86bd002e0d2c828805f010601b45d4859f0aba3e2c0a6856f1745020e2f58017069610a422083db03fe017c04981390105035e14481bb1eb1020e02f841d0bd6005c1a5842908820f6c0ff8219036e44f41a8843320a6591c98888c1118e1d543ab817f04a6207440687a305924dc43bb8141010619d432740938bd6017c04980d702731b0496140d7973a4f7c62e40938c4a024c2ae890e81270a346264065989e0a34623405f802e0d2c2148065002e) (ReplayFast.packedGroup 6 0x55c03e8211015215cc01185c50b0e42ac0af8055061a050c3034055911a48d4082805482bf17142c385c9078a057c04b81bd2261057e2e483c50b8a183c93b86170c2a084408a87db279610b4822815f264901f6054857302ae0664105817705ea014408a807d004615cc14182e90e9648e40c242e987e640441658880850722349fc82e880a3025c012830d27fe01420bbc5730046003400a90a302ee1d2c44693f9030902a60ab80230506005405483050606054c29a8e810fee082c3f7428382ae0bd414182111abe1714025819b0c1e49da17ac4850a721b62141d239004615cc0ab828301520ba66898184850715cc08a8153239e06162408ef28153026c2b98157033202a401287e50096084491c874b01a502a6669809b0046161c054820b030a188c2e285310c3502a6851809b0ae6055c9db821106ca48e434680d28137055c011819902ba056c07180e7022a009466990a30662161c04d8283276e02a420582e9061e034a141c5870416188c3d441778b0e4edc054840b0615026e0ab815b0236057417a8307060a038c0cc8115004a0cc48d685872146334c073802301ee1b4c0bb86230552026c3cc41578332029c0ab90a3026f018c36984811d39034e2408f98813709d413d82532d3a1bb422e8fc31f8a1ce43a74023833204dc0ab80d30b120d2c04d836500464152069c3170696034c09b80a1062e03ac328828323964f321b0c40b07550a0e09b80a106c21944141809b069603ac0cc860f08520c242088441004708040114137869604da069c56f0dfa03ac0698528862f0d2c18b4361869603ac2b7815d033203ac1a59375022a15bc2168cd309d6029c050815706c239d499a85270c1e57e47a3910d2a090d862b780eb0a521f4c069d27301a505fe04d82a282cb120c0b28ae902fe2d4c0cb817b0e9638e20b2c48306c205945d4848914de12fca738449088a10a460f95a1188a0b0c1e988a918e112fe0b28ba906c240748f88646891305948d38ba882cb0594241c78f06c105960b28c1f06c205fc5a983d313be31c20b2c36102ca274c537400b80161e72031c00b00c5015e0058056854b002c152448180165b4223dc00b2c5911de00595f288eb002ca51446f801657a2235c00b2bf91196005949888c7002ca8544598016422222ac00b156511460058ad2889f002c53b444d8016298220ec00b182510660058b9a8827002c56e440180162a321ffc00b15090ff60058c4a87bb002c5ad43d18016318a1e7c00b18f90f2e0058c368767002c64843b180162f021d7c00b16d90ea60058c96874f002c64e43a580162eda1ccc00b16290e3e0058bbc870b002c5d7438380162e9a1bdc00b17890dde0058a3a86eb002c60e4373801631ba1b8c00b14d90dae0058ae686c7002c6394361801631da1acc00b15fd0d5e0058aec86ab002c581435380162a7a1a3c00b15e90d060058a54867f002c612432580162e3a190c00b18650c7e0058c3a8633002c4c042ff80162b0a16ac00b18090b460058be8859b002c5ef42c980162f4215fc00b16fd0ab60058bf2854f002c59b428f80162d8a146c00b16a10a2e0058a2684fb002c593427b8016300213ac00b1811095e0058a4684a7002c5fd42478016284211dc00b18ad08de0058b44846b002c62d422d8016317a104c00b1935081e0058b7083eb002c64541d7801632520dbc00b191906d60058a7e8363002c634418b801631420c1c00b185905960058c77218a1c2c3c7817f16a6060c60f9305188a2fac08083d3001631dc0968c71019219b4804854f02ca022428785f915d1060e0bf8b5327aa1f544029091188a10dc080914482ff002c0b08c7682e3002400a89e482cb29bc635855518e104fe6ac81e31c4902e605c813f2ba502f61f680bc82c742ac026868e829b19f4908414182822c640658b228283031c0648bcc827b01bc243413781d65c02098c6c52611047610d820682133a2c39640fd928a227a074c0a70da50306005906d183900b60168fa51f561dac7ff4093838a20aa02ac00b1a6a2fea00dc2ad059a006c16a84a31f91006e2578fbe8027002c3f8400f8cee005c09d843100260b2c007888b111e036c3a48055002e04ec2fa80e88027058400580fd012619dc00b813b0ec603143a5801b0f6a10c410f873d0e6a004c13d401b802e04ec3b181bb0cee10c410f85a307b6030413d801b0661030600581c30182027c1088e1702ea2fcc9958be881fb005c09d80e98bee03163a580c481bf070c104806f08ca08da06ac00b26ae29b2049c01702761d2c06a80c50bee1e040499156818b002c06240d58016005c09d878d12060fd40e283d7229a1e04062c6d32da23bca060c481013e1eba049c4310c1e161c3e1888a80cb002c8368a6c8067062c0c280c0803b002c5f986c30bd9005e00e824d00664efc00b870100c900ce0b08032812353bc0844033801600cc63b801d17d2174c361809118c60f943ac80c50cca22c45d3901706ea561460e4091801631dc5f486c30ba6116460e9585118e1e8ca3140338856005cb0f809100161d2c38394990066400c21f8f9c802f00742cc80168123188402992328067002ca4c87071f5e3d441b88032803b058400e4087846e05d4041c77d0ba60166880903a803b002c00e80590382017c5304059803a0164866901d0106))))) (q (q (q (ReplayFast.packedGroup 6 0x1400c843d01b24c1c1f78371012a091a06cc25707ca113a00cc01f27120062054c349068a0d042118257015210043bd88c711921e8c3d280b58d8604243b840a986920d14054409581b20b4a00fc43f00320d241a2843f08de0d0412b840107b60fdc8708246800b0d241a28005087e11bc200834104ae0f6c211801f07ee33ac123401f8682095c9838370800b0d14002915125564abc734809508de10f4b0f801f016a03cc18f820702ca031c0c080e481e74b1405a8e69255e4aac12f86ef054e0dd408b961b03020aec71940e59b6a36cc15d8d30816b09d437782c8803f02542378345000a45449c0843d255e39a4079801f2c3e4aac05a827d018e371a05acd531d660aec778401fa70233a473492af25560b242288801041e5594194801e812b0d141a4809501530d043778400812b00141a48257068a4b1473492af25564e0440095650652400c674843d01e6007c1078246800b097c1a48345000a017c20083410dde108c674809505161dfc464880305c60b8406182c106fe5ab204ac34900be10041a2834104ae0014793825f0dde506446488030f4a0b8cb1480c307fe14a42a787330d8a15ac0da400984420cacaa080b4800b017c1a281850d120b1c00283490dc6109c65b87bb04660a4c383824d272e002494d825705160ddc0019419012a102446080ff065a113c80a9477000e0a7c91a955a812b0b1c0c28005068610248d24051a54e4e049558e69100100560288237002a08b41a5841d0dde0b3482c88c90f4a0254385844a812b00541168051046e0d2c20e9059118e1e8c42d8095059a1bbc001842300c6109c05483fd2a02446c11a82c10a66097c28880e481531b0c1f2878d0ea61dc204ac051046e0054116834b083a1bbc166843f0d86416446487a50e5a1c2c77e8ef70cfa51a2028c01506961074211822d0dde018c166802b0e0e0384209805107b633aa028c2cd002a018c116834b083a1bbc015870701c2104c0388419084e025411981bf031202a41fe83e3034a396c658938300a102a600a8063084e0254119817504720b34116834b083a1bbc015870701c2104c11d800308120b04868803b118e097c42d80a9279e062c11a816902a205144534169863a203a04ac2cd002a018c116834b083a1bbc015870701c2104c11d8003084e030c04a835b21a2232440184151149025620e8423059a02541fe40e186964e641fb818d0e02052c07095ff00a35a547a28800802b1134237844d00be10fc0288237059a070400a83eb03023862025d0192831005621f82cd002a002401f804b00cf526c8619152802b070416683eb087e014411b819d083a10f422682cd00ce00543f9816902ce0bac17782ed034636f444a949b01925a5c713826b0475019e0cd8051833a10743ee821f087a10fc16680510342003c9cc818d00ce0d7c18082f92bfe51e483485a10561068622682cd0826022402f81c107d23acc6a3830102e243da0cec2d7069906163288e9682db18749ae415f82be305437c8c5882bf1bbc3768c0e82af1bb43778b8a829306845df4125834e06a45d8411fabae0dd2083c107048e003c1a0837108024c1c12b410786e2073c22740f184ae02561f18cea80e3025403893df05be015c9f18231234e113c12b83e3080205dc2f486c3016f4b043bc409580e233349ef842b025a43dc038823101e211bc21590cd0f3608cc09681c927be0b7c02b901d27c602dc083804b0e96047c2be85390a761e342dc8149012a1ca208fd47b012b10fc04a8eb682330f9c15640f1846211bc16f823108ca1c1c03893df05be015c666901d023e02dc07680f3024a03c2079c185087e3a7a077c3fd039e0702076c03f007a5ab2038d1a70276005c07790cd20ae01c40b6842b05be4654079823280e303bc8d3813b002e057c8d3813b002e1f7402b824d01de08c403894ab219a415c076844f089a531412b40ed81e608c407696ac80e3433421580ef0232469c09d80170fba015c1268231043e407403880ed04da393c0ab82fd05e21754a5590f704ae17f46bd416d81de469c09d801702bf076c8664119999a0462077d0cd234e04ec00b81c7039a413c8d3813b002e071c0e680ef00ae08c40b696ad04da45840af41859d66354c0f68e1e82bf17f40ee83f102bd05de20086ed07fd05b60e691a70276005c0e380ef00ae08c408f812502bd046608c823281e7407400890cc81db03cc06d80ed03ca04b409d801700ae017c0afc5fd0f5a11e20abc42b043e43340b6841682870b0c9d1413186b64e640c6924b085e0a72071c35b002e0634217813b05a64c4c0e28cf907ae083c2fb8f2c81a70f3c9b881b0804310b420b8e410042038c1b040c580be048c14540a98aa61bb4098407d804600ce1a5905480474d0401191fd03fe4c943c6402387ee008c05380c480470f6c011834b234e0fdc01981ff00f9026e1cc837b09760e3a03ec74b01a606ac36d82d5057e0b4415680ff2651014611686ed047500ce1a591a700461b4c2b98ca30cfe1a0c0ff815b01fe385c16a82bf033a0ab2011c023033200cc0e181c5040208140dc809706960cbc0ae815305ea046c02890b111021b4c082965f04a5014610081b9038607f40284033869600ca02ac6d309023bda019c09b02ae008c03e821100aa1214298853905ea00cc31187f680ab) (ReplayFast.packedGroup 6 0x168caeb820681db03dc1bd821b022e05940d5803101da0d5409882071206005c007800502760c7c080843708360b0c9d49501069e1c2c9474131822e575c0b240f7a04a03da08bc05f00620d6c0d580cd084e08b4076835503fe4094295813106f60e9c103846b086e4f0408b87e305565124a1e80ff033e15bca1096ec83570fd407bc35501db03b40b280bf017b017c01880912a7e081a048c22700e200ac1bd80bd012103b61f6831b04ea06ac13a81b9087e56cc103807106f610ac1b481e1019a549c116845920da230480a8327074e1d8c0de819101ce0a6c20896ad01ee0f6493d80ec837b0c7c23b87f483730da4237803100c64234ad98206835700c402f816502fa17a40fc92e90fa1068e0d181b9035606f46ca411b8692111c206811a833b2ddc0c08b04823703341a4811b0aea548c1c84135833a04d464040cd88be03320f5c6c307d61dc2066c349019a112406691ed260a0d24846876325920f14b1581eb047639a444d86d3233a19f426e82050f5a3e4a066d1ed06921e0c06683c50d9503368f683490f0603320e9c1fd06e9072e0e583ed07d60bfa0e5c2d107de0daa076c42b07ea0f0c0e581d3043a08cc3a5913701da385a11dc243255654da11ac6ef1d3a455474f4231832e1d2c0be8e20845309d423b8338841309843db420586d611441ce835483fb1bbc0b241ef83de1bbc3768bcc83df007c37c8bd283d70b2417f827d05a2588413a40f188ca5632065c07127c6032c9ef95d706a6073c1ee40cb81e20a349ef953f06d5032606480cb004d03c602f91a700e21ef49ef8247089e00c4145842501e1079e675825683cb1ad41b84061885a0c34030830883c74c1c16641cd8bd202da0e4c5dd0741071e7308da903c638d20dec1b9092a36820dcc1a3035612ac2498d96835712bc256826e83471ff47e984b109363f520d0c60f0c81047e08f8649217a23520cec135034a2eea0b4c1eb02d2078c0f78e4682d3353c0f38d3e82a30fec999411f8c92047c251848b1b2d047e6c784971f75045e212801f08ca0c7ca0c82c3019e232c11482e681230e9c04883f10ec64b24321409184ea0fbc10385e9084e078411e8b5d034a045c21f811f0d46024418f411f84ea109c11681bb0512047c07396ad03120e2c1c38e570e5232c4154411f88ca1c1c7ad411784ea4e6c39b822d0376119438382ce817b17540d3859903c208f42fe827507de02f423287071cbe3e8c1f881d8817b081c04c8737045a0fc43508b5c803f02f400f8164817b082408b901d01fe43340cf91590ea611643c5870b084e02fc45d84451806321462c83db2c39007e104816116d6007c02b925d0fb2203405e838d190902f61048117219a067c0b08b6b003e015c06c80bd1931045e104816116d645643a9801f00ae2efc08b816524ba1f544089517190a036464c81a70179045e00f8057041205845b58bbf084a116405f87b31909007e104801f277a059200fc20902a20da408f801f022d05460b08b6a823f05941f58c02803f0fd400f41178d6a3212072c17d02c900c620080e52bae00c205ec5dd017903960b08a2881bb1d4c8ac40d98f1e4352018c165006228f4200878f017e036453c4031880245643a9878f0f161c2c9de8a13084e433480e88bb033e02fc07f8a6314f2292414495fb006103662008161277a28a450984250f6502562128cea80bb4ccc3d588ae804f0a9c0138b07044243343c790c522b24074356833700ba2cb49de80bf084e2a4c5978db91176105c3178445163217a4595837d0b720a247b8405d854e009c58391590ea6107c04a805d27be4ccc549405d966a025415391590ea6017204ac027160e0fb41f08a93204a2cba013c2a70f1e009c54982a71672025459993bd0e0e1bb41b3409587a60a9a013c2a716724314385802716621b042f880951432158406c9543116d0366153948b22b1025659c8b310d820a9c3c7857b16661c1c37686d31ff9009e01385e9054e1e3c7774027854e45643a9878f0be62cd431481a72072219480b877d07f6416c3a98788803f0c6c0b240198d86005675b95bd1d61001600a83450692007c00c80d9012a001418f8451004e0dd420f80e5002e030409d88c70f461b0c1f586fb28761c142e6832103061cf406e40e5868a001408f82a6804f017c00c4005812a007c0028349068a017c211815102ca0dac377942d051a005c072813b11921e94ab682a50bee1cf406e870706e6045c0138eb282a3007c0029062822f11943838e72821305d49954095803e00141a483450212045c237843d00be025404481e107de1b0c7338d471d62098c13280b121ee03b4715806f1d1a135473f8eab0cce4a24754411781120784237843d063e0fbc3618e671a8e3ac402f80b121ee03b4715806f1d1a13541ba8e7f1d56199c1338ea88213017c04a810906ea56cc153410980be50b4079409583c211ec04a40f3840e4c1c14640e59c86059206cc0150032007c1a280d905fe017c16882c904ea1bbc1f695cc81b300541a282c904ea006400f834901b2108c3778319002e0b54ac288c111921e9428682530bee1cf406e827b0ab6032c45492f928763dfc3748407058a1c2c35d87170c161e3444b875310da196206cd42d04f902a61f2833e812b017c23b8e66803300540548349068a0d0412b8401003e)) (q (ReplayFast.packedGroup 6 0x4dc04c9369036a017c0078139020e240c0a7c795000904e604c8621246605d49b49345054904de04c9369036a094c1a380890162017c15286210fba04e46a08261030503864599030813305840118161036e04dc1b482a50dda02640a7834b03061c1c129842301c20d1c0ebc3ef19d5053e0b08071074a04dc1b482a508564ac408381d70082039c0cc83472d5a053c0d2811502a635dc71e41d7836e1bb4ac6409982c206dc09b8369054a1bb404c83492b1904de0b081b103ae04dc0da41d782c206dc37690e711921e942ad930f04a5074637686ef1851073e80090050ece3fe20e4ca1d01922d320dec457286106e609586e5146d04c60b48056825f04bc1a9818106d504be0be817b0519042e098828f02162c3c80e812f03c21e3c862853b0c190026004832b2cba076a097c28f025e2d2c9de8a9a825f04c45b0812f0a322a6a097c41f02162c3c0988b61204a041c3be92cb0521042e0988b61051e06e4083943f0fc6405c097810b277a2d949638b4b2bb22d7a097c28f047a04c45b081b9020e1e3c09741b9851e1e3cada828f035b1e3c05f4143a4e659d2098c28f028617d454d85cd02622c3c8ac80d90ea6041c21a81a500bb0f9c02e877282f310fcada4143851e1e3c980828f258e04c414790c50e162d945108b0f16be117c33d8b3e82630a3c866861f2039042e2fa8e9516c1041e085810718f20f3c0b089d316aa277c610410b879e042c0b08b5482171094538810718f2376c3ef88cd097631fa083c4b5079d03be1138273280503b601180ed082601040f1841c81db0da40778023020e03b42094107883e0fb467582cc81db0da4002804107ea107410482cc81b71bbc7c3407d820e0312020c10b008204c409480db00fa03b40a180230d863a74ade8ea282870314002843f068a050c1c194e907a1050e01183eb0031042e02081310252036c03e83f50782042ca80813b0286001406281790d7206b41f5801482f303140bc83eb035b0a34a78838282f359f40114143818a008c0bc814303571b0c1f58f848287050c0624179ab7a09640a1c28d070653c40e0410b81da04a409883f50f06008c000810b0d721b4c86f95bd0d0600543b58eeb1cee137415a8d5482171b0c3a58ef2808340940a1834501da10fc09894ab096e03e405280410215050e09880ed08521b74220901d2c2e07c4084413181b604a413e95d705a104a606d807d01bf017c06240db80fa19dc0768429001e005c0c69399205a0fdc09d80db0c22428c3a480250a4a083c06f8069071103b60769637275e003a076c46f00fa031614580ed089e0314226812906e20954ae780068253031400280ed2562113a062c28b018a575c1b840c581da113c1ad83f1084e0c5406281752626190a076c28b03ca0a2c01c8377084a03b418a839f0f66091c1fb81178622095a084c43f0ce103b601882570d8600140768235068103b6226839f0495016621384f680730a2c01c824702f60934226828b021200e41238023219a067c02c83f1089e095c36181c901d90166084828b0072091c08b844f0f7a001c2ee8059244d045e1458039048e042408b878d0ea610941f39332822f11340118117089e52ac1f38257006b0a2401a4117884e11143c1864282130a2c01c824706e205e41f6905326222304995840708062014866901d089e074407f8129000e11342ee93870ea6545201cd025089e4f7c003802302120dc41fb9051000a0c54a55803904ad04263ac9053118e1e8c0f5825681ef0014809402199a60082076c0cb000d02461c180710519008e04880ed03ea008c0e78354812302440b240bd8f161e2438587530d2e13ca048c02306aa03b40fa83e700460d5404880f70ea602f43c4409180be00c40118355084a108c103831f012258da07bc02326660d52011c023006211bc08b83f7087e10ec07b800f2c3e11dc3a58f2481ef03b40fa811707ee05941a883db2b2e081a011c0ed03ea04c40b2835100c6042410384250432050c07b802305320dec21a833d05822074adf413187ee045a084c1170262045c1ed8109083e03b40fa835106d2045c1ed936908ee119442441438e42008a098c3f702c9008e8d380ed03ea08b408b83f702ca107c1a8843307b60dec10d8023063e11dc0a140f781da06ec076811701ee07d4968837b086a0a1c1ed81310ea60fdc0b28351076a204c405901701da07d40b28351083e414c1148713040d04c616e90b523a21e243c685cb08760cd41fb888a81ef0a1c1d38131022e0f6c07681f50eb20ee440983f7202e03da098c0ed03ea067c0d693e506f5045e08b8131006203b41a481bb01da07d408b80052a3e09d2098c117000a03b40fa827507ca03b40fa827505120c5473f94bf295604041bd410981da07d40738431021208ca08bc0ed03ea168c1038425022e00c4019905102ca0d4482988c7101a08a208bc5a3040e086421280ed03ea04b4828816506a2414c46388cb119a20343d39371022e097c09d93df06f610d49ea93fd104e0c7c06182c10a45045e2d1820720a2059482988c1102203b40fa8117026210cc116413181da07d43ac835107c24c449c383b702ea1734a20411781da07d43ac85a3040e404c0b2835107c2409c988938706f605d42e685db042e075c05281e881ef41b40b240ed822e059407681ab00c6) (q (ReplayFast.packedGroup 6 0xeb47b78f6310fa3dea01ac0050586008c211877f1192200ca6a825f043610dc460881d069e33a4213936d0e161e2c0dd878d087e0ac48e195888057008c1a580b50dde00ac0028063004e04a41fb82c90dc60c5411c877d118e216c3d180a102ea40f41e5852b01520cfc0dd803481430c541a582c90d86018c2b780a1042e1734b42876f02420cfa050c0630696052c87f80a701423cfc29441298dde54fc22840b5869600ac11c877f118e232446587a30f4a1e9c05a802702525544228412986960b2403183f70d864c3c396854f0e1646ec3c68145022a043c3a9818726e61dba05ac34b005600148d380b5086610dc0988384816b00141a5802b04721dfc16188cb0f4e23048d3846b00c620741a78129031e02d49b6418f84fa554417f40b580c600ac1a58239000a1dfc46088c90f4a200ca6a825f084e469c23582c3103a0d3c00184170e16231c3d18315261e153c3c587f9087e46ec3c680b5072a05148d491c3102d04a6213877f1192200c9af80c329aa097c3d2831507ee0e4c1ca818f084e04b48b88ce9082e091c294854f025212043994247a2d21a2c3cb87470487198ca2c402b8056018a11dc68100c508e62128423004d08d62b894cc843b10a4951420183fa1e3c0fe8201041a44e2100c20d040207f410e822fa18a143c23685370a3908760fe820d258e07f43c7820d07ee3c3c36981b90e961b4c8b181ce822f03ec08b41b9843a3b4477281b91d8508b611681f1040a3b62116cec103463afa114c1391db5087e7778ecb040a3bda10ec21d03ca081475e421d9d9e06f47604211ad0e15c44534209833e06345c041fd841a082400780a707ee018c3a581fd1f21025e1a5809681830104060420987ee579421f846e80ab129c02a420789520152102c4a500a90236046805483ff155402a41fd8bca01520fcc56100a907d6251805483e3128402a41eb895a01520f4c49d00a9079e24d805483cb126402a41e3892e01520e8c49500a907262488054837b123c02a41b9891a01520dbc48b00a906d62588054836312bc02a41a3895601520cfc6c700a9063636080548317213c0fb403b80e200ea0b8c43102e1060e268808482ef0ae432541738cc60af20abc41f1091052621185328273127c02a41378bce0152099cd511db604cc6ff40b788de003a04ac2bf0082115436183ef012a0e642f480b70dda1f741c74095808211541f7809482630e640118325285a003c82c81310706232440180cd0832535412f957300b104c61928023260e0afa094c5790aee003a08fc2cb0852105a045c08b00a9045e38381b91b8e055c0a4410b837a0722083c21703ba015a082c2110261025e04b81728037006c274805481ef154c02a40bd817a3a72040cf8d01023a7a077c055104a3b2a071c68721f903569a4805f044e07840979402818b139c0d180548127138c08f805480fb041402a406580be003e007806507e20314071807d02760314007806507e210bc10f911b21aa1d8ca8092b90c8501f6062807106ee091c2ee800f00ca0fc41ad842f043e01f442b88c1207605d499c93132b4642ec47080932b0a0d02049d02f296501f60d38629202a218c193903929de1132032c44f001e031403e80230126091c1f38065087e095c36185e919d602dc21186e302ee514c1a0406580ca0c5408b844e8127113c062807106ee10d410d800f085e04a41fb818d1c2a0d04032939902ee108cac282c301860b9a03ec00f018a01f412383f726dd01f63c48753089e03140388377086a069402ec5e900b9019607b800f8046031406a813b00e20ddc03e83712a02019438588c1100a03bc123800f12060fd40498341000a0a1c21b963081df107c1f681e681ab0dc406280170b02174c123817d01a900ee192803b000a168c82882bf07b6438422a403b864a00ec1c282bf08460f9467583810cd6115201dd2b1064a0b0c18a842b043e0d34380936908aa0e3c232803b21a2097c46388c900b2216c401884d02ea1d7c45293cf00aa030c1d8857308fa08e489688a7066e1022069d2c70b9a10943be8581118e232c42d87a70b1e08bc22d907a817b3a643938ea080ab034c09c8054813312d402b4055817a04dc02a809901de042a05ec0d300aa060c05e858d00ad02f6069878f0306034c05f810707ce062c0d289d301a6060c05f8107023615ec3838efd03a207bc62980bd185d060e0c58099021604dca018175084e034c0c1810706b60fc4989915883070264085813727fa030c0698055033e015c5059159218a4f5474a86ad159a060c579419f8132042c09b940683071d6c0c1418b826e015404c810b280e2ab20c1c6fd22cd04e680e90cd0c3e43143c780550b36183209bc7df119a0264913810a81a7026408580552a7e0d1a02ac055277a034cada405580aa034e069878f0132042c21293df026e041c0118139234e0ecc3779059018a230446480c71022200c9af82e5000a10142039051219a06c40cf89ac81a704dc0838099021610943c78023074a04e421a86ef20b250b487a88c1118e06d440680d307ee4d8c0c5831104a5034e0838099021608640d880d306a20b6209cc041030504de3c78099021601040c184210432008c82c942d0dde409446088c9036a25841d28803019a05d40c584370586535440e825f06da01640d8409982c2) (ReplayFast.packedGroup 6 0x10acaf281390fba02dc0208057087e00540e5808910ce351a00cc70708ca3be200ad0cd087e001418a802300c6003c1a680650fba01040e580570176005400e8019057d007608081a71bee04ec41588cf2a0100560e58227062a06ec04881a5003a0052048c2bf070a52f404840f781ee07040184055836a01547e741318262368a09cc063029d033e02b80cf084a10a4007915903ca1d4c1ed9332819f00c406e86ed044e003c00b80fb0e0e033c3c78dec81bb037451b818914d204e4511800f277a015c21281ad0f6629ca0c4c00f031205845114189801e0624539841f0efa231c42d95c901b2001a0c4c00f06a20f840b09597144503760f98a7327c6001c06e8a690312015c007807114460fb42ee821083e70374534818900ae0f7c1a8807125d6288a06ec18900ae003c0388a23084a06b406e8a728313003c9ef810d14464094539813b277a07cc53440278092057200bc017000e0624516800f004e036452741c5838a44da013c00f02c2009c11c87b314064ef435a8a4c8313003c03893e327be08e45278a0301bb0f9c06e9332802f005c526800f02c24ef401381891405005e10f8a03002e086a10fc3ed0bba003c0b091590456009a10dc255004d08461159158840b10d4a2141ff8ba61c420fbc2bf05fe1ecc15641e58f1e1112014c2112c1200a20d6c1ad001d075e17f836b04c211420e0c1f903fe007a0dfc5bd2cd506de21b92fe8367529c204418f826e353a0c5d2710bfd04e60b0800e81fb04e407e8d4903e2354207ec1b11d8607d407e4189847202820afc4870d661e12083c1072156006a0aac1672849052e0f48d4c827303f46a6412f82f605f4585412382f6009a088cff103623f9a079c0f31f9a3f9c0fa8da281e703cc7e381eb1b2103ce09c80551b3d037e09b8eee81371b4c77b40879dc607d46ac4051a5063c3c0ae4039843e18ec116809a8057021c0158ec3036e3b42015c1f103a23af2006c05107ba0034007802b0222009c0798237049a0e6406f828d26c60d4c0d283e7024610d480a8811047e03fc8f680392791037e088836901be009a091c8c12b090446006800f01e64d0411b40f380460c5402883dd001a003c01594ed04f9032e019800e80731d4ca42400d80be0a3400680390196010418a800500a20f741a8835307be0b2c1cc9099118241b201cc00d062a001402f80390045032e126800c8073571c013400d80be026409680cb073200e4079843f087a008c110805f051a014402080270dde03e480e800d02463acc1638110824701441f083dc81e708dc065839900a20f74a55902904f9032e0118237020208f402f828d025a01441ee846f07c203cc013804106a6032c05d955f1bea10fc6fb40f3883e40c416194911181037e079827c80a301440118123025a11bc032828d07da037c21f801904f9048e007802b01bf048c13e80510046107c0eb405186a6008c02080270dde09f402880df01e50146020802707ea00ac066905100a257bc1464123a5620a3206ad1a7019605ec8d3812301970f740d28398818f03541464099825e065c3a58e20810f3b3475f81bd1db5020e8d3800e80a7032c30e84eb044216cc8664047808e10a404c835900ae014c9b491a706a611542128e9504aa020c1ab836b02ea03341f8839706b6563c843864280a70264023835900ca0dac02b825506a6014ca464047813211440638413010e015c9b48353234e11542b78359029241640a288c1118e030c80a885b008e57241b5404780c64ac40ac804706ad031e043878700ad021e04c835908a2031c228842b00ae18842118086818f0264007835906a6031c34e80df06d500e6038846f0071052604c8022828b0b0c26141319b5208146c841299b4636a40f28d9882430004a11876b0ed23b92086c017027503f676d82071d7d02a60548d491aa206f46a540ed81da070205ac1b9009a09c2054c0a91d86072476840a983d2081c75e409b9d8608a47724077a682003a031c07700c61bbc04d802b218a1c2c36180fd0e59018e0158575069602a4013809b00ee1b0c8ac850f0ea61734031922681530584015409b869600ac3c7809b03de267203bc09b003e01dc01580b50f1e02a205ac02b0f1e00ac98085cd06962f4c8ac81610ea6009c9c383db07d61114213816481531be416190d12b16052446080c3019e201440892a9165209848ac90c502ca1d4c38580bf28b62d72050c17b0105026e2c6802a80ef00ac3c7802b07a60d241a5870702be3bf2031d2cb0edd00ee79381b30f76421201ac57108fa137a015c063006a00ac1a5802308ca469c01d8321064a0d241f882c90c861b0c3bc87632612232c0c583ca80770d2c01584650046469c031803508461dfc46388c91196216c401809b00ee0014a6a825f007601640ba852b014240f41d440a18f8209f41d781f702a9026e0028063069600ac23284230efe2324401802329aa097c18a8057118e216c01a805902ea4f3c11d81d705a900d60158063069600148d380350077008c01d809b071e0e64192810d119100d61a5802b069211943838005006a0b2419f828903763df421f80a91ec500d6002843704360d2c0158349004611943838063084e108c161877f1182232440e8803114a030c01a82ad04f61f0413e81bb04664e640df818900ae0f9c0d2805d0bd2)))) (q (q (ReplayFast.packedGroup 6 0x1207fc58d000903de8f5800481e3046c00240d981b20012076c1a1000903ae97e800481d3143c00240e782c6001206dc3bb0009035e142800481ab198400240d188be0012066c68f0009032e14b8004818f0b6c00240c38a020012060d159000902f6484800481770f4c00240b793620012059d6870009029e96c800481475004002409da77a001204cd3850009025e8bc8004812b44ac0024091a29e0012047d0c50009020e3f48004810317d4002407d8be6001203bc5f9000901b63c7800480d715dc00240658ae20012030c56d0009017e3208004809718fc00240458c7a0012020c63b000900de31c8004806718dc002402f8c3a0012014c0e9000a44bc0538063002a1904028803880474b1c0024021a2ce001200cc00525b20fc466440158aea0012009c029000900463228004801f070407b80dc801b139403e400b82c2001600c8011001a00bc00581e1000a003c03180e7019a168cb56819102e24bcc20880130ec6540470383d9038a00fc4c180448027001400581e1001e018c2fe87ad1f2100460178005001e00cc006800b03c20fe2006c021006e00bc0098023000a003c031804b256202dc9c180110186039c00680652bce09ea008c04b0016078400a8005001e018c958915b00420104017805f00c2004484f806b02a5017e002800f00c600bc669801500964ac405b800b03c207648ad842d04f249d41bc817329ae023c127871b0f19012e002800f00c600bc005806d01ce4ac4025805e80db00140078063002a008c0178095006e10b495880b700da08cc97983870376002c0098005001e018c87882ad034a3922036c005001e018c958804b0016017e06a80ba804300bc05b8005001e00bc03195d1000a003c9b4800d00be00bc2b7806300da01dc01b932701d6334c02080130f06056408a8021082243c413c827701a2443493a825d04a101de00581e1002a10940fb406d8026008c002800f00c602f202fc005001e15bc031802f19a600dc21680130046114c1f8835b29ae190c3c180b30dfe0202025c00b03c2118c08c4041805e00140cc800e806f00bc0028076805f0014007806300324da40784019801a54fc005c00b000a003c9b4805700c64144002800b001e4da402b80410e960062005c0050016008c0178013001e018c17f86c3263500be0058057000a008c007806325620bfc361878705fe0d5c0098005001e018c06b841280170014007806320a2003400a846b000a003c020802f019a002c192833f06ea1094060843506a200dc460400b805e001400780cd001a0104009802300c6002c1e881d320b223243d282d10d860f94987872d1f2a3e142a7870b030a4e040fe815b0e7e0ccc6ae400b805e001400780cd0046002c98382ac801700bc1a883e1001a008c377815720b223042108005001e010400a846b001610d401bc473103900be0068037000a03b402080130046003c031802f067e0b2414486c31eb23e643a682a0805f00140768023001e004c03182c321de0b4401782ac806f0014006800f0082008c03183f5006e012c361810901b5012e00280ed0082008c007801300c63e1408486ef00960d747ca818502fd00de0098023000a003c03182c903560dd2009c005001e004c35586d3006e4b3408991a4806f004c3558005001e033415186d300c612ca009c6f7006e004c02f8005001e018c02092b1013100de0098041085200dc00a8005001e018c01986d300f20fe426480a3013a025c03685870eca17142e1909f23864b9a036c015008e11d40ec87ad1c8d017e002800f00c610c407387dd0e51004e009803700be4a7400a8005001e018c369809d00da428484f8ca30cfe020c1fc85a30131020e213839a80db00dc36984dd09aa132426d91550026017c002800f00c601b42328e9e80db0054002800f00c620dc2e28475008e1eb472c4013806e017c94e806d0da6132426e8015000a003c03196ed1cca004c0eb8091099a020a048c1a70bba3962041c005001e018c16a83cb2bde0d8a036c005001e00dc02f80630da60c7426d84c901461374ade806d03fe3e42036c005001e1d8c3df85c3021e489202fc00501d2003a01bc05f018e00dc002800f26d20f6c35c802304f6020c376806d07ee073402b406dab7a3be201bc05f023a01b4020800d002a00140078063084a0afc36982ff2b660b4495882ad0122230446590150f4e08149fe80ff006d02460118005001e1dfca1b86e30196024413d406d801a0b3435c82c90097008c002800f00c61bbc0a2806d00950476002800f00c61c8436540c7816e455402f8005001e018c06380cb0212110421395bd1f5d0426002800f00c6005415f8023016e0b24220842705a20f8408e82ad019a0b32065c0050046003c37686ef04f65a4c16440c7800a003c03180b70882109c95540b7800a032a041c88d10e1017e002800f00c6017c08480828123018c2bc815d01d65222041ce7d1d260abc6a2402f884a08640174065a1e2334c1e4405f800a003c013c0631d4d00760318043004d00560418005800a0034aeb805f002a0dac0208375004650b4002800c802b00140f0805f0462031a002c161025a019400e809100e20afc011812d016e0b4420f87dd04f61bb4a1b88c1202a04e400281b7002904e63ee8e9f25663a8a048c0230272571c164401d825a) (q (ReplayFast.packedGroup 6 0x604547402581ca0522010c0130bfd005601280152346018401780210972017a010c013004a0054016806109d600bc02f80210bfe49cc67b926e804301bc0214015804a018401790dd002a01bc01e8081098e017a00ac021005a005469a402180c200bc01080250d5219f4368805e804b032c009802500421e4c03b40258026031c05d802d004601a440a8049004a32a421f8d5a804b031c009802300d201840248815004a00b42758d6b1aba1ee401d82f31ac50126011881500c200bc9028049018e004c0118069005a01ec8e5809d009e5a846ad409d8176008c063801300d200b421f965e80f7031c009802300d202ec016806108c2030c6ad843f1ab901a6030802f04b6038c902402580c200bc06380030dc64814111822500420124012805f00d200b464f8cd1029632ec15984d108c23c3474e4077818e018401790dd04b6024a027c013005a018401792050042096c2688d6a8073020c25c80cc805b00e4016920300f6466c8f6402d807200b48d1802d00721adc010867d0da2008a016c077009e00b4030802f007201ec02190dd007a004c01184c7015d010e25e80430103004c05740778072504400a402d805a399415a82b71af9013e01c920300f601848a6832d237500b60168e648073031c46780ca805b57046bc402b832e007e1208e20803b14ec074401b8016004c02b812d00da006c6ac80892bed006e02b952503260e8c712401580421eec04140138026006c03b801f002a01b400e802d00c6080c86680630da654ac015813d0d5e03fa016c01d00da006c03b802d1d1a027c077402d805a006c03b801d013e02a2016c1530035007600d80770da6006c03b804f005a01b400e809d0e960204052840f007102960168118807304e410781150071027621381428103006c027806101d9013e00d807700da078405d804e80c71b4c07e404f830603b409080b4805b0fdc3a5804f0501005600a801a803f006c009801f021a029c1058244803f007c030802c80733bcc76981e91ab100b600f8029805e026200fc01f00da03c200fc01f068a02da00fc01b00ee003c38380fb00523b746e094830192007c0c68edf02063b6a014c01b008a424200dc01b01d100762058444803700b400e8013003600a4086820100da023c084809d02323954746802f085200a407d87071cd200e41588141023900e644a81ee805b00b4009801b00520804011808f018203a404e81190e323a34a3a84290e06520c056402d8026006c014800700da042404e821d005e1d2c38394830071007600d82010039006e00d8063005a0fd49588903042e055410a402d8182008c00d801328ea01b40878466803701b4016801b2c0a0032031c01300c604340168023010202cc032810f0c26006c062843f08fe085c10a8167009a03e40cd81df035e1022040c0810026008c01685d10036027e29b808e8103004c011802d018a003408480410a3e164423380e7042e0fd4a3a81ce8073174c7f9402d81d2019436940138026058c369401382c600b4040801308e200e2040c09f1e1e133c052402d805a0fdcaf2802d07ee05e2027c43f1e0900b6016804f005e041c075404f8102085c10a81c3005a061c11281632c9e013c02a402d8102085410b809f0e96058c855802d0019041e04080230102085c10a81c3030e08940b1804fac9e041c027800c82c7019405240b5816a058a0a5c6d3018e032c05a8edb0296425a05ac0b503c606c4768416b884a44920b1cecd02963b6a0b0c1f503e236a20afcd9103623f3a0aecd070271056e0bd8b0a824b049464481a51785048e07286ef024505669f68114802300bc00840ffa436004205acd5103a2352a03ac0ff016a01d40f18da881ff3fa47eb81e91b3d01d60e880b480a301bc36b4015802a018c00ec06d089100560318077002a03fc028820d02b60204369809300ea150c00e815e82af024c2a1808e82a701dc369414f8016065a0a2c1ed1f6104e601990ab009a145428592790c36195409c816b0102162a09cc04d02d622f4b314021805e01849ae400580c20014275802f24de0082098c0610b21041603091e92156041207bc5af01ed008601080f70092472c32a86510dd6162a090c0570102174208dc04501750456019915f0a6205ba076c4d31e1d030e9398683012502d67ef81b11b31015609880551fe2081c7e6407f9dae01fc0de81e91b2101fe6d481c91f9d01ce03f80730362071a00ec04500c600742a5815b24261e3200ec045016a1b4c0158045003a11a205ac03700c602d4669853e816b045492d878c815b1d2c4d440a5810203a204fc0810045013e02085bc807302040dc40138102027c009804f01da00e408d84c90b86470c76940398102027c009804f00be1b4c01c409f809e0204037809f0da606e2009c0810402004c01f8213014a02b42e086d3024102b605286d30402029404080b48027013c0408029015a136c009404f809e0204014813904023aaa027c36f010200a409c8ed10eda020401481390086013c71681fb0b8a03b426791691fb5013e04080290272010c1008175299e030c0278fda8273010c03796aa823b37a46f2876d1bd5046e0408012805b1704016400582da001208cc1e5000900d601a8004807300e4002403b80760012089c22f0009043e11a8004821311b400240d381a6) (ReplayFast.packedGroup 6 0x6c3dc841705e2020c00c401b8e96002c053801d03c2005e70b802a801f00240088ccd002e003c1a2801b087e02ec00c401b803a019c00d401f87de006a007c01100121d2c005801d001e0c4c6aa81ed1c41006e3a5800b014e007a007cccd27c6433480e822103c210e472791bd001d005e0048011199a43349f1901d0442078400b84391c9e105c17b832b001d005e005801d03ba008400b82f905f61ee4a25801980be006200bc00b014e407404f914300be020c00d400980224f8c866901d0442002c0f0842707e201641ad92b108120024124824320f1004600892b1002200a401780050016029c00e8b05002e34e2008c0050016029c00e8011005200bc58b8b050d86005c69e95bd1a7500be00280290bd2002c00e8e1d1a6e022c00b807d16ee09545be4029800a00a2008c02f00160074213839707e20d6cad1931307aa248c00894b3002e3294854402f87de0046002800b014e54fc582400b80da07840a7800b00224e2405283f10066078465390b7219a0154017806b013100ce01080de805b1b4c1048d50802300d4016926901be022c00e86d30066367c03f8073002100d601680df006a1b4c1df85b9002100d6016808b003a0f6c3698da90063022c09b818d033e05ac594402d803a078401687eb01b500b600e802d009a036a016c1e12cc601ba014c00b025d0076060801d006a00e4053803100760784027802d00f200a403680051c724004361819c805300a401c803b003a0784027802d009600d405280a7084e0e5c04b806d0e8209a40558d0900a900b601a80a5014e0074014802d072e01b405e8054805b0014053801d0bd200d40f0802c8077001401c80a7003a17a401a802903c201f401d802d805a38c201dc02900fa007401a803903c2021c1cb8cb1022500e60f08087007e002c0ca4035818200a401c91c30e7258bc01a4039818200ec3a5842700725bb41f8806d011e3954221403981821d2c213803b0e7200741e6929f078e41e2018c005003a1f9a014c1e10079006e038870711fa02bc6e3401980e2059400d805d00321bb414a8b1c803b433480e807103c201b406080150b720084048802f0172017c03a80bf078e422c036807101021c1c47e80af1bd90056047801d203900160058031000a0054022803900ca08f405281a700520784036805f1dc6393400c81d9017e2d32022c0d7002a00c401cc0b3000f07840034015800a004c02b8015152100c60188013029100c6002800b0072078411e80d100da030406c80d7168e04dc00880310b720224707403980d217740d380d101822d1c3a9843721650016002953f0026015a002c0b700c208f40098023018600e43698045018e0144063802300c2018c03b80b10a4206340508004808b02142a180b48073008c27580610196028c022809d0071030e39091ed0196028c35985b5024d02de06b80d30149000e0018d4e8143327c045814880a30284028808280071f2c001401b8036000a013c027022d02ce0fc8002816304cc001408d811a000a045c08b000502be013810a815b04ac00140ab804e55da054c02703a90296013813a8143009c055409f804e521a04ec0272c79026eb0c8002812751ec0014089804e557a043c0272a49021601394f480ef34cc0014075804e585202ed587000501160138d2e807b009c05840318202000a00cc55b0005005e0448002801f009c1a640078006009c04580b11ab23534022818e8007009c036800f01ea02040608763000e002c3c58017269a053434480270102037401886ed0026015c00c86c3000601dc0424019804e01d450b4017804e00c404080dd0dda01b4007801705ae004c02b80c10ec6001c2ee800b1fea00840328fed007a3f4427e8ded289a0cec6eb8e371b5600640a2403d810203b493f84b9102a36ac7a98fe102ee3ff200bc0270102004c02b80c1001e1d8c00385dd0ea6002c0368031002e520c38380fb01c237b40d6810a801f009c036878b0e1603043a9800b0102004c02b80dd006200f41f3805d031a003c09b86ed004e021c018405d804e0204009800b007a015c06b80070352009c060875300160204009805700ba00f2043c3230e55021601380131992004c3a581971c65020603680ba80bb0f9c02e400d801a011404940558b32015203dc065037d01de1f881b280eb1094050407380260562037c07d2aa501a60058b6e8097004c025405d82a2017202fc3690e9601b47824055804e3934092813503520ef40d39587161900b6016815a809f009ca9281468097009c26380b0804f01b401340478046015a019c16102bd004601380130162011c00980110096026c02380110066004c2e686b9009e01fc655818a809f081c06a404b82ba012408d8056809304fc7264011808e004435c80751ab2004c35c820703623f1c69080490026012a024c0f70bfd00460248da9002202140438d9080933b8c024804f03ea3b2a027c011010901260fa801302be0124025c057215601ca024c047002617fc69580f700e9011e02380f30092012c0278fe903d636a2027c1b50346367a025c0f3009204446d14049809600bc04240478da601540248ff1008e368c0f481051fb901263698049009e04a40da81e71fbd013e082805480931b4c02a80478262073a021c013008d00f60678a1e80771ce404b402d82fa))) (q (ReplayFast.packedGroup 3 0x3542003c0650a9e001a006c06d001a002c00e8048801b0014001800903c2076403e808b003a00b2001c0050012002c053801d03c205a400a8023015217a400180ad1b85000e00a800d0bd20074005800902d20784053802301520d140448002801b002c053800903c2005400e8169004602a4669800d0136022402d811e801b001400580a7002a008c01340098012003400f8312801b0064007801100121d2c86682210016029c00e81e10786005c3a5800b014e00740f087b922a209fc9c092ab012619440068e39004a048c9c78240801b0034020807a8033003c004801127c63334866822103c210a422083c31c9e) (q (ReplayFast.packedGroup 2 0x1400080130292010c001807d031a02cc551803d0da602346ce40038002004c0234001800e002c001800100fa002404c8037018251d488f400b801a407400e8157001a433400481e10006000403e81db01320254a3a80c08003000c010800d219a000c2dc800b014e1b4c000800f0ed200c2007c08b003a) (ReplayFast.packedGroup 0 0x2004c021805700a60004009805700c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37260 : (runProg 6 (evenMask 217) (s37260,get4 s37260 0) p37260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h60 h62 h64 h80 h84 h96 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u96 (R u93 Z1583 93) 96) 127)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s37260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,(R (R Z7841 u58 58) u64 64),(R u1 Z3 1)⟩,⟨Z599,(R Z4735 u84 84),Z599,Z599⟩,⟨(R u29 Z1471 29),(R Z5385 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2293 u124 124),(R (R Z7077 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z146,Z3764,Z146,Z146⟩,⟨(R Z932 u84 84),(R Z4864 u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1800,Z5674,Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z308,Z4051,Z308,Z308⟩,⟨Z1137,(R Z5043 u120 120),Z1137,Z1137⟩,⟨Z1943,Z6406,Z1943,Z1943⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4293 u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1342,(R (R Z5204 u84 84) u120 120),Z1342,Z1342⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6828 u24 24) u64 64),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7635 u24 24),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4758,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z5444,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),(R (R (R Z7199 u16 16) u58 58) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z178,Z3828,Z178,Z178⟩,⟨(R Z984 u84 84),(R Z4917 u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1830,Z5974,Z1830,Z1830⟩,⟨(R u49 Z2590 49),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4123,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1170 u24 24),(R Z5078 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1969,(R Z6626 u64 64),Z1969,Z1969⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7506 u24 24),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z513,Z4352,Z513,Z513⟩,⟨Z1362,Z5237,Z1362,Z1362⟩,⟨Z2199,Z6863,Z2199,Z2199⟩,⟨Z3331,Z7707,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z746 u16 16),(R Z4789 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z5515,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7297 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z244,Z3873,Z244,Z244⟩,⟨Z1042,(R Z4946 u84 84),Z1042,Z1042⟩,⟨Z1850,Z6182,Z1850,Z1850⟩,⟨(R u60 Z2645 60),(R (R Z7446 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z382,Z4156,Z382,Z382⟩,⟨(R Z1199 u95 95),Z5106,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u103 Z2019 103),(R (R Z6779 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2934 113),Z7533,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z546,Z4451,Z546,Z546⟩,⟨Z1390,Z5298,Z1390,Z1390⟩,⟨Z2235,(R (R Z6938 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3392,Z7742,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z894,Z4821,Z894,Z894⟩,⟨Z1750,Z5589,Z1750,Z1750⟩,⟨(R u113 Z2514 113),(R Z7387 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z284,(R Z3988 u84 84),Z284,Z284⟩,⟨(R Z1117 u24 24),Z4981,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1866,(R (R Z6321 u16 16) u80 80),Z1866,Z1866⟩,⟨(R Z2731 u125 125),(R (R Z7466 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u1 Z408 1),Z4216,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),Z5151,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2049,Z6799,Z2049,Z2049⟩,⟨(R u127 Z3043 127),Z7582,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z565,Z4602,Z565,Z565⟩,⟨(R u60 Z1417 60),(R (R Z5336 u84 84) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u42 Z2254 42) 60),Z6966,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨Z3460,(R Z7790 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z606,Z4739,Z606,Z606⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5408 u84 84) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2305 45),Z7122,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z158,Z3774,Z158,Z158⟩,⟨Z941,Z4889,Z941,Z941⟩,⟨Z1818,(R Z5694 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4062,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1142,Z5059,Z1142,Z1142⟩,⟨(R Z1949 u46 46),Z6434,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7489 u24 24),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z491,(R (R Z4298 u84 84) u120 120),Z491,Z491⟩,⟨Z1348,Z5212,Z1348,Z1348⟩,⟨(R u109 Z2128 109),Z6839,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R (R Z7640 u24 24) u58 58),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z692 u16 16),(R Z4764 u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5464,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u45 Z2395 45),Z7208,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3833,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z991,Z4924,Z991,Z991⟩,⟨Z1834,(R Z6018 u58 58),Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4130,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1175,(R (R Z5084 u84 84) u120 120),Z1175,Z1175⟩,⟨Z1973,Z6666,Z1973,Z1973⟩,⟨Z2852,(R (R Z7511 u24 24) u64 64),Z2852,Z2852⟩⟩,⟨⟨Z522,(R Z4356 u120 120),Z522,Z522⟩,⟨Z1370,(R Z5243 u120 120),Z1370,Z1370⟩,⟨Z2211,(R Z6873 u64 64),Z2211,Z2211⟩,⟨Z3339,Z7718,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z4795 u84 84) u120 120),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),Z5523,(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨(R u49 Z2490 49),(R (R (R Z7304 u16 16) u58 58) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z262,Z3877,Z262,Z262⟩,⟨(R u29 Z1057 29),Z4953,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1854,(R (R Z6234 u16 16) u80 80),Z1854,Z1854⟩,⟨Z2651,(R (R Z7451 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z389,Z4171,Z389,Z389⟩,⟨(R u96 Z1235 96),Z5115,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z6783 u16 16) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7551 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z551,Z4496,Z551,Z551⟩,⟨Z1400,(R Z5314 u84 84),Z1400,Z1400⟩,⟨(R Z2240 u111 111),(R (R (R Z6943 u16 16) u58 58) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3408,Z7748,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z898,Z4829,Z898,Z898⟩,⟨(R Z1760 u106 106),Z5612,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2518 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z288,Z4012,Z288,Z288⟩,⟨(R Z1121 u24 24),(R Z4987 u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1870,(R (R Z6330 u16 16) u80 80),Z1870,Z1870⟩,⟨Z2744,(R (R Z7470 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z440 65),Z4232,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R Z2055 u39 39),(R Z6805 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u60 Z3061 60),Z7592,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z573,(R Z4607 u120 120),Z573,Z573⟩,⟨Z1427,(R Z5347 u84 84),Z1427,Z1427⟩,⟨(R u60 (R u42 Z2258 42) 60),(R Z7021 u64 64),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨Z3467,(R Z7807 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z613 u80 80),Z4746,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),Z5425,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z7164 u58 58),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z163,Z3800,Z163,Z163⟩,⟨Z953,(R Z4905 u84 84),Z953,Z953⟩,⟨Z1822,Z5774,Z1822,Z1822⟩,⟨Z2574,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z331,Z4086,Z331,Z331⟩,⟨Z1146,Z5064,Z1146,Z1146⟩,⟨Z1961,Z6506,Z1961,Z1961⟩,⟨(R (R Z2808 u39 39) u63 63),Z7494,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z502,Z4322,Z502,Z502⟩,⟨Z1353,(R Z5218 u120 120),Z1353,Z1353⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z6847 u64 64),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨Z3317,(R (R Z7670 u24 24) u58 58),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z714,Z4771,Z714,Z714⟩,⟨(R u93 Z1534 93),Z5475,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z7275 u58 58),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z192 u84 84),Z3859,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z998,Z4931,Z998,Z998⟩,⟨Z1838,Z6078,Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z357,Z4136,Z357,Z357⟩,⟨Z1184,Z5092,Z1184,Z1184⟩,⟨(R u103 Z2004 103),Z6714,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7519 u58 58),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z536,Z4384,Z536,Z536⟩,⟨Z1380,(R Z5254 u120 120),Z1380,Z1380⟩,⟨Z2218,Z6903,Z2218,Z2218⟩,⟨Z3357,(R Z7726 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3689,Z87,Z87⟩,⟨(R u49 (R u1 Z846 1) 49),Z4804,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5546,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z7309,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z269,Z3973,Z269,Z269⟩,⟨(R u93 Z1082 93),Z4960,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,(R (R Z6298 u16 16) u80 80),Z1858,Z1858⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7455 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z398,(R Z4176 u120 120),Z398,Z398⟩,⟨(R u29 Z1255 29),Z5122,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,(R (R Z6787 u16 16) u80 80),Z2041,Z2041⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7558 u58 58),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z557,Z4567,Z557,Z557⟩,⟨(R Z1407 u95 95),(R Z5322 u84 84),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u42 Z2244 42),Z6949,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3433,(R Z7762 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z906,Z4839,Z906,Z906⟩,⟨Z1765,(R Z5621 u120 120),Z1765,Z1765⟩,⟨(R u49 Z2523 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z292,Z4027,Z292,Z292⟩,⟨Z1127,Z5012,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6342 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2750,(R (R Z7474 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z452 65),(R Z4240 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1321,(R Z5183 u120 120),Z1321,Z1321⟩,⟨(R u103 Z2061 103),Z6812,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R Z7615 u58 58),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨Z581,(R Z4679 u120 120),Z581,Z581⟩,⟨(R u96 Z1440 96),(R Z5357 u84 84),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u60 Z2262 60),(R (R Z7068 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3495,(R Z7822 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4753,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5434,Z1500,Z1500⟩,⟨(R u109 Z2326 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z167,Z3821,Z167,Z167⟩,⟨Z960,Z4909,Z960,Z960⟩,⟨Z1826,(R Z5803 u120 120),Z1826,Z1826⟩,⟨(R u49 Z2579 49),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4103,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1161,(R Z5073 u84 84),Z1161,Z1161⟩,⟨Z1965,Z6537,Z1965,Z1965⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z7500 u64 64),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R Z509 u106 106),Z4336,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1357,Z5229,Z1357,Z1357⟩,⟨Z2189,(R Z6855 u64 64),Z2189,Z2189⟩,⟨Z3321,(R (R Z7675 u24 24) u58 58),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z721 u80 80),Z4778,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u96 Z1643 96),(R Z5495 u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2473,(R (R Z7291 u58 58) u64 64),Z2473,Z2473⟩⟩,⟨⟨(R u65 Z221 65),Z3863,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1005,(R Z4939 u84 84),Z1005,Z1005⟩,⟨Z1846,Z6126,Z1846,Z1846⟩,⟨Z2628,(R (R Z7442 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4151,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1193,(R Z5098 u120 120),Z1193,Z1193⟩,⟨(R u103 Z2010 103),(R Z6752 u24 24),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2921 113),Z7524,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,(R Z4406 u120 120),Z542,Z542⟩,⟨Z1384,(R Z5273 u120 120),Z1384,Z1384⟩,⟨Z2225,(R (R Z6932 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3375,Z7734,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4813,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5555 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7336 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z277,Z3980,Z277,Z277⟩,⟨Z1101,Z4970,Z1101,Z1101⟩,⟨Z1862,(R (R Z6310 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u49 Z2682 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z403 u80 80),Z4196,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u29 Z1267 29),Z5132,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2045,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2045,Z2045⟩,⟨(R u60 Z3009 60),(R Z7572 u24 24),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z561,(R Z4575 u120 120),Z561,Z561⟩,⟨(R Z1412 u95 95),(R Z5330 u84 84),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2249,Z6954,Z2249,Z2249⟩,⟨Z3454,Z7776,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z927,(R Z4845 u120 120),Z927,Z927⟩,⟨Z1789,Z5663,Z1789,Z1789⟩,⟨(R u49 Z2529 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,(R Z4034 u120 120),Z296,Z296⟩,⟨Z1133,Z5023,Z1133,Z1133⟩,⟨Z1930,Z6362,Z1930,Z1930⟩,⟨(R u62 Z2754 62),(R (R (R Z7480 u16 16) u58 58) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z471,(R Z4260 u84 84),Z471,Z471⟩,⟨Z1335,(R Z5198 u84 84),Z1335,Z1335⟩,⟨Z2069,(R Z6818 u24 24),Z2069,Z2069⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7622 u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4695 u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5376 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2286,(R (R Z7073 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3503,(R (R Z7831 u58 58) u64 64),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R (R Z7847 u58 58) u64 64),(R u1 Z4 1)⟩,⟨Z600,Z4736,Z600,Z600⟩,⟨(R u29 Z1473 29),(R (R Z5386 u84 84) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7080 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z147,Z3765,Z147,Z147⟩,⟨(R Z933 u84 84),Z4870,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1808 103),Z5675,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z314,Z4052,Z314,Z314⟩,⟨Z1139,(R Z5047 u120 120),Z1139,Z1139⟩,⟨(R Z1945 u46 46),Z6410,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z7486 u16 16) u58 58) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u42 Z479 42),(R Z4294 u84 84),(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z1344,Z5208,Z1344,Z1344⟩,⟨(R u45 (R u42 Z2089 42) 45),Z6833,(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨(R u127 Z3242 127),(R Z7636 u24 24),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4759,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5445,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z7200 u16 16) u80 80),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z180,Z3829,Z180,Z180⟩,⟨(R Z985 u84 84),(R Z4921 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1831,Z5978,Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7431 u16 16) u24 24) u58 58) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z343,Z4124,Z343,Z343⟩,⟨(R Z1171 u24 24),(R Z5079 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1970,Z6630,Z1970,Z1970⟩,⟨Z2841,(R Z7507 u24 24),Z2841,Z2841⟩⟩,⟨⟨Z516,(R Z4353 u120 120),Z516,Z516⟩,⟨Z1365,Z5238,Z1365,Z1365⟩,⟨Z2203,(R Z6868 u64 64),Z2203,Z2203⟩,⟨Z3333,Z7713,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3653,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z747 u16 16),(R Z4790 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 (R Z1654 u95 95) 96),Z5516,(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7298 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R u29 Z1044 29),(R Z4947 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,(R Z6186 u24 24),Z1851,Z1851⟩,⟨(R u60 Z2646 60),(R (R Z7447 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z383,Z4167,Z383,Z383⟩,⟨(R Z1200 u95 95),Z5109,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u103 Z2022 103),(R (R Z6780 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2939 113),Z7546,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z547,Z4452,Z547,Z547⟩,⟨Z1394,(R Z5299 u120 120),Z1394,Z1394⟩,⟨(R Z2236 u111 111),(R (R Z6939 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3393,Z7743,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z895,(R Z4822 u120 120),Z895,Z895⟩,⟨Z1751,Z5593,Z1751,Z1751⟩,⟨(R u113 Z2515 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z285,Z3991,Z285,Z285⟩,⟨(R Z1118 u24 24),Z4982,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1867,(R (R Z6322 u16 16) u80 80),Z1867,Z1867⟩,⟨Z2734,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z420 1),Z4219,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1293 93),Z5152,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2050,Z6800,Z2050,Z2050⟩,⟨(R u127 Z3044 127),Z7583,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z567,Z4603,Z567,Z567⟩,⟨Z1421,(R Z5340 u84 84),Z1421,Z1421⟩,⟨(R u42 Z2255 42),Z6987,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3462,Z7797,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z607,Z4741,Z607,Z607⟩,⟨(R u93 Z1485 93),Z5418,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z7124,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z159,Z3793,Z159,Z159⟩,⟨Z943,(R Z4890 u120 120),Z943,Z943⟩,⟨Z1819,(R Z5698 u120 120),Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4069,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1143,Z5060,Z1143,Z1143⟩,⟨Z1951,(R Z6458 u24 24),Z1951,Z1951⟩,⟨Z2787,Z7490,Z2787,Z2787⟩⟩,⟨⟨Z496,(R (R Z4300 u84 84) u120 120),Z496,Z496⟩,⟨Z1349,Z5213,Z1349,Z1349⟩,⟨(R Z2133 u106 106),Z6840,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R Z7661 u24 24),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z4768 u84 84),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5467,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨Z2435,Z7209,Z2435,Z2435⟩⟩,⟨⟨Z189,Z3841,Z189,Z189⟩,⟨Z992,Z4925,Z992,Z992⟩,⟨Z1835,(R Z6026 u64 64),Z1835,Z1835⟩,⟨(R u113 Z2605 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z347,Z4132,Z347,Z347⟩,⟨Z1177,Z5088,Z1177,Z1177⟩,⟨Z1974,(R Z6670 u64 64),Z1974,Z1974⟩,⟨(R Z2861 u64 64),Z7515,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z530,Z4369,Z530,Z530⟩,⟨Z1374,Z5249,Z1374,Z1374⟩,⟨Z2212,(R Z6877 u64 64),Z2212,Z2212⟩,⟨Z3341,(R Z7720 u58 58),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3674,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z4799,(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5527,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z263,Z3878,Z263,Z263⟩,⟨(R u93 Z1070 93),Z4954,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1855,Z6238,Z1855,Z1855⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z391,Z4172,Z391,Z391⟩,⟨(R u96 Z1241 96),Z5117,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6784 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7552,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z554,(R Z4498 u120 120),Z554,Z554⟩,⟨Z1401,(R Z5315 u84 84),Z1401,Z1401⟩,⟨(R Z2241 u111 111),(R (R Z6944 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3422,(R Z7751 u58 58),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z900,Z4832,Z900,Z900⟩,⟨Z1761,(R Z5613 u120 120),Z1761,Z1761⟩,⟨(R u113 Z2519 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z289,Z4015,Z289,Z289⟩,⟨Z1122,Z4993,Z1122,Z1122⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6334 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2746,(R (R (R Z7471 u16 16) u58 58) u80 80),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z441 65),Z4235,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1309,(R Z5161 u120 120),Z1309,Z1309⟩,⟨(R u103 Z2057 103),(R Z6806 u24 24),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u60 Z3062 60),Z7607,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z574,(R Z4608 u120 120),Z574,Z574⟩,⟨(R u60 Z1428 60),(R (R Z5348 u84 84) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2259 60),(R Z7026 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3488,(R Z7809 u58 58),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z614 u80 80),(R Z4747 u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1494 93),Z5426,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z164,Z3813,Z164,Z164⟩,⟨Z954,Z4906,Z954,Z954⟩,⟨Z1823,(R Z5775 u120 120),Z1823,Z1823⟩,⟨(R u49 Z2576 49),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z332,Z4087,Z332,Z332⟩,⟨Z1147,Z5067,Z1147,Z1147⟩,⟨Z1962,Z6510,Z1962,Z1962⟩,⟨(R Z2810 u39 39),Z7495,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z506,Z4331,Z506,Z506⟩,⟨Z1354,Z5222,Z1354,Z1354⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6848,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨Z3318,(R (R Z7672 u24 24) u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z718 u80 80),Z4772,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),Z5476,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z7280 u58 58),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z193 u84 84),Z3860,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z999,Z4932,Z999,Z999⟩,⟨Z1839,(R (R Z6110 u16 16) u80 80),Z1839,Z1839⟩,⟨(R u113 Z2615 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z360,Z4139,Z360,Z360⟩,⟨Z1186,Z5093,Z1186,Z1186⟩,⟨(R u103 Z2006 103),(R (R Z6716 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7520,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z538,Z4388,Z538,Z538⟩,⟨Z1381,Z5268,Z1381,Z1381⟩,⟨Z2219,Z6906,Z2219,Z2219⟩,⟨Z3359,(R Z7730 u58 58),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨(R u49 (R u1 Z849 1) 49),Z4807,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5547 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z7314,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z270,Z3975,Z270,Z270⟩,⟨(R u93 Z1083 93),Z4961,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1859,Z1859⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z7458 u16 16) u58 58) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4190 u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1260 29),(R Z5123 u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2042,(R (R Z6788 u16 16) u80 80),Z2042,Z2042⟩,⟨Z2999,(R Z7560 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z558,Z4568,Z558,Z558⟩,⟨(R Z1408 u95 95),(R (R Z5323 u84 84) u120 120),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u60 (R u42 Z2245 42) 60),Z6950,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨Z3434,Z7769,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z907,Z4840,Z907,Z907⟩,⟨(R Z1786 u39 39),Z5638,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2525 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z293,Z4028,Z293,Z293⟩,⟨Z1128,Z5015,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2751 62),(R (R (R Z7476 u16 16) u58 58) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z455,(R Z4254 u84 84),Z455,Z455⟩,⟨(R Z1329 u58 58),(R Z5193 u84 84),(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u103 Z2063 103),Z6813,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R Z7617 u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨Z585,(R Z4680 u120 120),Z585,Z585⟩,⟨Z1442,(R Z5358 u84 84),Z1442,Z1442⟩,⟨Z2273,(R (R Z7069 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3496,(R Z7824 u58 58),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4754,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z5437,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7194 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z172,Z3823,Z172,Z172⟩,⟨Z962,Z4911,Z962,Z962⟩,⟨Z1827,(R Z5807 u120 120),Z1827,Z1827⟩,⟨(R u49 Z2587 49),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4104,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1165,(R Z5074 u84 84),Z1165,Z1165⟩,⟨Z1966,Z6546,Z1966,Z1966⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z7501 u24 24),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4345,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1358,Z5230,Z1358,Z1358⟩,⟨Z2191,Z6856,Z2191,Z2191⟩,⟨Z3325,(R (R Z7677 u24 24) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z722,Z4779,Z722,Z722⟩,⟨(R u96 Z1645 96),(R Z5499 u120 120),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2475,(R (R Z7293 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z226 65),Z3864,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1009,(R Z4940 u84 84),Z1009,Z1009⟩,⟨Z1847,Z6146,Z1847,Z1847⟩,⟨(R u60 Z2633 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4152,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1195 u95 95),Z5102,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u103 Z2013 103),Z6758,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2927 113),Z7525,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z543,(R Z4408 u120 120),Z543,Z543⟩,⟨Z1385,Z5279,Z1385,Z1385⟩,⟨Z2229,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2229,Z2229⟩,⟨Z3382,Z7735,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4814,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5572,Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z7348,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z3983,Z281,Z281⟩,⟨Z1102,Z4973,Z1102,Z1102⟩,⟨Z1863,(R (R Z6313 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4203,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1281 93),Z5133,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,Z6793,Z2046,Z2046⟩,⟨(R u127 Z3037 127),(R Z7573 u24 24),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z562,(R Z4576 u120 120),Z562,Z562⟩,⟨Z1413,(R Z5331 u84 84),Z1413,Z1413⟩,⟨(R u60 Z2250 60),Z6955,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3455,(R Z7779 u58 58),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z928,Z4859,Z928,Z928⟩,⟨(R Z1791 u39 39),Z5666,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z297,(R Z4035 u120 120),Z297,Z297⟩,⟨Z1134,Z5024,Z1134,Z1134⟩,⟨Z1936,Z6374,Z1936,Z1936⟩,⟨Z2757,(R (R Z7481 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u42 Z472 42),(R Z4275 u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1336,(R Z5199 u84 84),Z1336,Z1336⟩,⟨Z2071,(R Z6822 u24 24),Z2071,Z2071⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7624 u58 58),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z593,(R Z4696 u120 120),Z593,Z593⟩,⟨(R u29 Z1468 29),(R Z5377 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7074 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3505,(R Z7834 u58 58),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3536,(R (R Z7852 u58 58) u64 64),(R u1 Z12 1)⟩,⟨Z601,Z4737,Z601,Z601⟩,⟨(R u29 Z1474 29),(R Z5403 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z148,Z3767,Z148,Z148⟩,⟨Z934,Z4871,Z934,Z934⟩,⟨(R u103 Z1809 103),(R Z5676 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z317,Z4055,Z317,Z317⟩,⟨Z1140,(R Z5057 u84 84),Z1140,Z1140⟩,⟨(R Z1946 u46 46),Z6422,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2783 u120 120),(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z486,(R Z4295 u84 84),Z486,Z486⟩,⟨Z1345,Z5209,Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z6834,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7637 u24 24),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4762,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5449,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2383 45),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z182,Z3830,Z182,Z182⟩,⟨(R Z986 u84 84),Z4922,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1832,Z5986,Z1832,Z1832⟩,⟨(R u113 Z2602 113),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4126 u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1172 u24 24),(R Z5082 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1971,Z6658,Z1971,Z1971⟩,⟨Z2843,(R (R Z7509 u24 24) u58 58),Z2843,Z2843⟩⟩,⟨⟨Z518,(R Z4354 u120 120),Z518,Z518⟩,⟨Z1368,Z5241,Z1368,Z1368⟩,⟨Z2209,Z6869,Z2209,Z2209⟩,⟨Z3335,(R Z7715 u58 58),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z748 u16 16),(R Z4793 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z5517 u120 120),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7299 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z255,Z3875,Z255,Z255⟩,⟨(R u29 Z1051 29),(R (R Z4948 u84 84) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1852,Z6190,Z1852,Z1852⟩,⟨Z2647,(R (R Z7448 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z385,Z4168,Z385,Z385⟩,⟨(R u96 Z1229 96),Z5110,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z2942 u125 125),Z7548,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z548,Z4477,Z548,Z548⟩,⟨Z1395,(R Z5303 u120 120),Z1395,Z1395⟩,⟨(R Z2237 u111 111),(R (R Z6940 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3395,(R Z7745 u58 58),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z896,Z4826,Z896,Z896⟩,⟨Z1754,(R Z5594 u120 120),Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z286,Z3998,Z286,Z286⟩,⟨(R Z1119 u24 24),Z4985,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1868,(R (R Z6326 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u62 Z2742 62),(R (R Z7468 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z429,Z4220,Z429,Z429⟩,⟨(R u93 Z1299 93),(R Z5153 u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2053 u39 39),Z6801,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z3049 u124 124),(R Z7585 u58 58),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z568,Z4604,Z568,Z568⟩,⟨(R u60 Z1422 60),(R Z5343 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 (R u42 Z2256 42) 60),(R Z6991 u64 64),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨Z3463,(R Z7800 u58 58),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z611,Z4742,Z611,Z611⟩,⟨(R u93 Z1486 93),Z5419,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z7125 u58 58),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨Z160,Z3794,Z160,Z160⟩,⟨Z944,(R Z4894 u120 120),Z944,Z944⟩,⟨Z1820,Z5756,Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R (R (R Z7420 u16 16) u58 58) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,Z4083,Z328,Z328⟩,⟨Z1144,Z5061,Z1144,Z1144⟩,⟨Z1956,(R Z6466 u24 24),Z1956,Z1956⟩,⟨Z2791,Z7491,Z2791,Z2791⟩⟩,⟨⟨Z497,Z4314,Z497,Z497⟩,⟨Z1350,Z5216,Z1350,Z1350⟩,⟨(R u42 Z2151 42),Z6841,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R Z7662 u24 24),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z4769,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1531 93),Z5468,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z7258,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z3854,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z993,Z4927,Z993,Z993⟩,⟨Z1836,(R (R Z6042 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2612 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,Z4133,Z353,Z353⟩,⟨Z1180,Z5089,Z1180,Z1180⟩,⟨Z1975,(R Z6677 u58 58),Z1975,Z1975⟩,⟨(R (R Z2862 u24 24) u64 64),Z7516,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z531,Z4370,Z531,Z531⟩,⟨Z1375,Z5252,Z1375,Z1375⟩,⟨Z2213,(R (R Z6886 u16 16) u80 80),Z2213,Z2213⟩,⟨Z3351,(R Z7722 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z4800,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5528 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z265,Z3879,Z265,Z265⟩,⟨(R u93 Z1076 93),Z4956,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,Z6270,Z1856,Z1856⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7453 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z392,(R Z4174 u120 120),Z392,Z392⟩,⟨(R (R Z1250 u84 84) u120 120),Z5118,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6785 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7554 u58 58),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z555,Z4555,Z555,Z555⟩,⟨Z1402,(R Z5318 u84 84),Z1402,Z1402⟩,⟨Z2242,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2242,Z2242⟩,⟨Z3424,(R Z7753 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z901,Z4833,Z901,Z901⟩,⟨(R Z1762 u106 106),Z5619,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2521 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z290,Z4016,Z290,Z290⟩,⟨Z1124,Z4997,Z1124,Z1124⟩,⟨(R u109 Z1905 109),(R (R (R Z6338 u16 16) u58 58) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2748 62),(R (R Z7472 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4238 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,Z5178,Z1315,Z1315⟩,⟨(R u103 Z2058 103),Z6807,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u60 Z3072 60),Z7612,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z579,Z4675,Z579,Z579⟩,⟨(R u60 Z1429 60),(R Z5353 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2260,(R Z7030 u64 64),Z2260,Z2260⟩,⟨Z3489,(R Z7811 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z616 u80 80),Z4751,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5427 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z165,Z3818,Z165,Z165⟩,⟨Z957,Z4907,Z957,Z957⟩,⟨Z1824,(R Z5779 u120 120),Z1824,Z1824⟩,⟨(R u49 Z2577 49),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4088,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1148,Z5068,Z1148,Z1148⟩,⟨Z1963,Z6518,Z1963,Z1963⟩,⟨(R (R Z2812 u39 39) u63 63),Z7496,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4332,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1355,Z5225,Z1355,Z1355⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6849,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨Z3319,(R Z7673 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z719 u80 80),Z4774,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5477 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z7282 u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨Z1003,(R Z4933 u120 120),Z1003,Z1003⟩,⟨Z1840,Z6114,Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z366,Z4143,Z366,Z366⟩,⟨Z1187,Z5096,Z1187,Z1187⟩,⟨(R u103 Z2007 103),(R (R Z6733 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2893,(R Z7521 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z539,Z4402,Z539,Z539⟩,⟨Z1382,Z5271,Z1382,Z1382⟩,⟨Z2223,Z6911,Z2223,Z2223⟩,⟨Z3372,(R (R Z7731 u58 58) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4808,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5553,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z7318,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z275,Z3976,Z275,Z275⟩,⟨Z1091,(R Z4962 u120 120),Z1091,Z1091⟩,⟨Z1860,(R (R Z6306 u16 16) u80 80),Z1860,Z1860⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7459 u16 16) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4192 u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1261 29),Z5128,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2043,(R (R (R Z6790 u16 16) u58 58) u80 80),Z2043,Z2043⟩,⟨(R u60 Z3003 60),(R Z7567 u24 24),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z559,Z4571,Z559,Z559⟩,⟨(R Z1409 u95 95),(R Z5327 u84 84),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u42 Z2246 42),Z6952,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3451,Z7770,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z908,Z4843,Z908,Z908⟩,⟨(R Z1787 u39 39),(R Z5639 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2526 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z294,Z4031,Z294,Z294⟩,⟨Z1131,Z5016,Z1131,Z1131⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨(R u62 Z2752 62),(R (R Z7477 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z459,(R Z4256 u84 84),Z459,Z459⟩,⟨(R Z1330 u58 58),(R Z5194 u84 84),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u103 Z2065 103),(R Z6815 u58 58),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7618,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4693 u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u96 Z1445 96),(R (R Z5359 u84 84) u120 120),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2275,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2275,Z2275⟩,⟨Z3498,(R Z7826 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4755,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1506 29),Z5438,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z174,Z3826,Z174,Z174⟩,⟨Z979,Z4915,Z979,Z979⟩,⟨Z1828,(R Z5853 u120 120),Z1828,Z1828⟩,⟨(R u49 Z2588 49),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,(R Z4107 u120 120),Z340,Z340⟩,⟨Z1167,(R Z5075 u84 84),Z1167,Z1167⟩,⟨Z1967,Z6578,Z1967,Z1967⟩,⟨(R u127 Z2831 127),(R Z7503 u24 24),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z511 u106 106),Z4350,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1359,(R Z5231 u120 120),Z1359,Z1359⟩,⟨Z2197,Z6857,Z2197,Z2197⟩,⟨Z3327,(R (R Z7679 u24 24) u58 58),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z724,(R Z4780 u120 120),Z724,Z724⟩,⟨(R u96 Z1647 96),Z5509,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2478,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1011 u24 24),(R Z4942 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1848,(R (R Z6174 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u60 Z2637 60),(R (R Z7444 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4154,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1196 u95 95),Z5103,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u103 Z2015 103),(R Z6761 u58 58),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2928 113),Z7526,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z544,Z4436,Z544,Z544⟩,⟨Z1388,Z5280,Z1388,Z1388⟩,⟨Z2230,(R (R Z6935 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3384,(R Z7738 u58 58),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3712,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4817,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u42 Z1723 42),(R Z5573 u120 120),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2512 113),(R Z7376 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z282,Z3984,Z282,Z282⟩,⟨Z1113,Z4974,Z1113,Z1113⟩,⟨Z1864,(R (R Z6314 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2714 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4213,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1286 93),(R Z5134 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,(R Z6794 u24 24),Z2047,Z2047⟩,⟨(R u127 Z3038 127),(R (R Z7575 u24 24) u58 58),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z563,Z4599,Z563,Z563⟩,⟨Z1415,(R Z5334 u84 84),Z1415,Z1415⟩,⟨(R u60 Z2252 60),(R Z6956 u58 58),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3456,(R Z7781 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨(R Z930 u84 84),Z4862,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1796 103),Z5667,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z299,(R Z4036 u120 120),Z299,Z299⟩,⟨Z1135,(R Z5025 u120 120),Z1135,Z1135⟩,⟨Z1937,Z6378,Z1937,Z1937⟩,⟨Z2770,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u42 Z475 42),(R Z4278 u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1337,(R Z5202 u84 84),Z1337,Z1337⟩,⟨(R Z2082 u120 120),(R Z6823 u24 24),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7626 u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z594,Z4733,Z594,Z594⟩,⟨(R u29 Z1469 29),(R (R Z5378 u84 84) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7075 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3506,(R Z7836 u64 64),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3538,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z605,Z4738,Z605,Z605⟩,⟨(R u29 Z1477 29),(R (R Z5404 u84 84) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),Z7088,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z152,Z3773,Z152,Z152⟩,⟨Z936,(R Z4872 u120 120),Z936,Z936⟩,⟨Z1815,Z5693,Z1815,Z1815⟩,⟨(R u113 Z2554 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4056,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1141,Z5058,Z1141,Z1141⟩,⟨(R Z1948 u46 46),Z6426,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z488,(R Z4296 u84 84),Z488,Z488⟩,⟨Z1347,Z5210,Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R Z6838 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R (R Z3259 u95 95) u125 125) 127),(R Z7638 u24 24),(R u127 (R (R Z3259 u95 95) u125 125) 127),(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨Z671,Z4763,Z671,Z671⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5450 u120 120),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u45 Z2386 45),Z7205,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z185,Z3832,Z185,Z185⟩,⟨Z988,Z4923,Z988,Z988⟩,⟨Z1833,Z6006,Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4128 u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1173 u24 24),(R Z5083 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1972,(R Z6662 u58 58),Z1972,Z1972⟩,⟨Z2846,(R Z7510 u24 24),Z2846,Z2846⟩⟩,⟨⟨Z519,(R Z4355 u120 120),Z519,Z519⟩,⟨Z1369,Z5242,Z1369,Z1369⟩,⟨Z2210,(R Z6871 u58 58),Z2210,Z2210⟩,⟨Z3337,(R Z7717 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z750,(R Z4794 u84 84),Z750,Z750⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),Z5522,(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7300 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z261,Z3876,Z261,Z261⟩,⟨(R u29 Z1056 29),Z4952,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1853,Z6210,Z1853,Z1853⟩,⟨(R u60 Z2648 60),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z386,Z4170,Z386,Z386⟩,⟨Z1230,(R Z5111 u120 120),Z1230,Z1230⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z6782 u16 16) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7550,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z550,Z4494,Z550,Z550⟩,⟨Z1396,(R Z5313 u84 84),Z1396,Z1396⟩,⟨(R Z2238 u111 111),(R (R Z6941 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3399,(R Z7747 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z897,Z4828,Z897,Z897⟩,⟨(R Z1759 u106 106),Z5608,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2517 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z287,Z4011,Z287,Z287⟩,⟨Z1120,Z4986,Z1120,Z1120⟩,⟨Z1869,(R (R Z6329 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u62 Z2743 62),(R (R Z7469 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4231,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,Z5159,Z1304,Z1304⟩,⟨(R Z2054 u39 39),(R Z6803 u58 58),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u60 Z3060 60),(R Z7587 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z569,(R Z4606 u120 120),Z569,Z569⟩,⟨(R u60 Z1423 60),(R Z5346 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u42 Z2257 42),(R Z7019 u58 58),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3464,(R Z7802 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z612 u80 80),Z4745,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),Z5422,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R Z7157 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z162,Z3799,Z162,Z162⟩,⟨Z945,Z4904,Z945,Z945⟩,⟨Z1821,(R Z5757 u120 120),Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4084,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1145,Z5063,Z1145,Z1145⟩,⟨Z1960,Z6494,Z1960,Z1960⟩,⟨Z2794,Z7492,Z2794,Z2794⟩⟩,⟨⟨Z499,Z4318,Z499,Z499⟩,⟨Z1351,Z5217,Z1351,Z1351⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6842,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7663 u24 24),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4770,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1532 93),(R Z5469 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z7271 u64 64),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨(R Z191 u84 84),Z3858,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z997,Z4928,Z997,Z997⟩,⟨Z1837,(R Z6054 u24 24),Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,Z4134,Z354,Z354⟩,⟨Z1181,Z5090,Z1181,Z1181⟩,⟨Z1976,(R Z6690 u58 58),Z1976,Z1976⟩,⟨(R (R Z2864 u24 24) u64 64),Z7517,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z533,Z4381,Z533,Z533⟩,⟨Z1376,Z5253,Z1376,Z1376⟩,⟨Z2217,(R (R Z6902 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3352,(R Z7724 u58 58),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4801,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5545,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),(R Z7308 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨(R u93 Z1077 93),Z4957,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,(R (R Z6294 u16 16) u80 80),Z1857,Z1857⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7454 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z395,(R Z4175 u120 120),Z395,Z395⟩,⟨Z1254,Z5121,Z1254,Z1254⟩,⟨Z2030,(R (R Z6786 u16 16) u80 80),Z2030,Z2030⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7556 u64 64),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z556,Z4556,Z556,Z556⟩,⟨Z1406,(R Z5321 u84 84),Z1406,Z1406⟩,⟨(R u42 Z2243 42),Z6946,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3427,(R Z7758 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z904,(R Z4834 u120 120),Z904,Z904⟩,⟨(R Z1763 u106 106),Z5620,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2522,(R (R Z7404 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z291,Z4025,Z291,Z291⟩,⟨Z1125,(R Z4998 u120 120),Z1125,Z1125⟩,⟨(R u109 Z1906 109),(R (R Z6341 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2749 62),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4239 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1318,(R Z5179 u120 120),Z1318,Z1318⟩,⟨(R u103 Z2060 103),Z6811,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),Z7613,(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨Z580,Z4676,Z580,Z580⟩,⟨(R u60 Z1433 60),(R Z5354 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2261 60),(R (R Z7053 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3491,(R Z7820 u58 58),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z617 u80 80),(R Z4752 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z5431,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R u109 Z2324 109),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z166,Z3820,Z166,Z166⟩,⟨Z959,Z4908,Z959,Z959⟩,⟨Z1825,Z5802,Z1825,Z1825⟩,⟨(R u49 Z2578 49),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z334,Z4099,Z334,Z334⟩,⟨Z1160,(R Z5069 u120 120),Z1160,Z1160⟩,⟨Z1964,Z6533,Z1964,Z1964⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z7498 u58 58),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R Z508 u106 106),Z4334,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1356,Z5226,Z1356,Z1356⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6850,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨Z3320,(R Z7674 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z720 u80 80),Z4775,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),Z5494,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2472,(R Z7286 u64 64),Z2472,Z2472⟩⟩,⟨⟨(R u1 Z195 1),Z3862,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1004,(R Z4938 u84 84),Z1004,Z1004⟩,⟨Z1845,(R Z6122 u24 24),Z1845,Z1845⟩,⟨(R u113 Z2617 113),(R (R (R Z7441 u16 16) u58 58) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4144,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1190,Z5097,Z1190,Z1190⟩,⟨(R u103 Z2009 103),(R (R Z6749 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2916 u58 58) u61 61),Z7522,(R (R Z2916 u58 58) u61 61),(R (R Z2916 u58 58) u61 61)⟩⟩,⟨⟨Z541,Z4404,Z541,Z541⟩,⟨Z1383,Z5272,Z1383,Z1383⟩,⟨Z2224,Z6918,Z2224,Z2224⟩,⟨Z3373,Z7733,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4809 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5554,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7329 u58 58),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z276,Z3979,Z276,Z276⟩,⟨Z1095,Z4966,Z1095,Z1095⟩,⟨Z1861,(R (R Z6309 u16 16) u80 80),Z1861,Z1861⟩,⟨Z2681,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z402,Z4195,Z402,Z402⟩,⟨(R u29 Z1266 29),Z5129,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2044,(R (R Z6791 u16 16) u80 80),Z2044,Z2044⟩,⟨(R u60 Z3008 60),(R Z7571 u24 24),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z560,Z4572,Z560,Z560⟩,⟨(R Z1411 u95 95),(R Z5328 u84 84),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u60 Z2248 60),Z6953,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3452,(R Z7775 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z926,Z4844,Z926,Z926⟩,⟨(R Z1788 u39 39),(R Z5643 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2528 49),(R (R (R Z7408 u16 16) u58 58) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z295,Z4032,Z295,Z295⟩,⟨Z1132,(R Z5017 u120 120),Z1132,Z1132⟩,⟨Z1925,Z6358,Z1925,Z1925⟩,⟨Z2753,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u42 Z469 42),(R Z4258 u84 84),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R Z1333 u58 58),(R Z5195 u84 84),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2067,(R Z6817 u64 64),Z2067,Z2067⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R Z7620 u58 58),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4694 u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 Z1451 96),(R Z5373 u84 84),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2277,(R (R Z7071 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3500,(R Z7830 u58 58),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3591,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4756,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5439 u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2359 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z176,Z3827,Z176,Z176⟩,⟨(R Z983 u84 84),Z4916,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1829,(R (R Z5970 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u49 Z2589 49),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4108 u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1169 u24 24),(R Z5076 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1968,Z6606,Z1968,Z1968⟩,⟨(R u103 Z2832 103),(R Z7505 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z512,Z4351,Z512,Z512⟩,⟨Z1360,Z5235,Z1360,Z1360⟩,⟨Z2198,(R Z6862 u64 64),Z2198,Z2198⟩,⟨Z3328,Z7692,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z745 u16 16),(R Z4786 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 Z1650 96),Z5512,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2482 u111 111),(R (R Z7296 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1014 u24 24),(R Z4943 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1849,Z6178,Z1849,Z1849⟩,⟨(R u60 Z2639 60),(R (R Z7445 u16 16) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z380,Z4155,Z380,Z380⟩,⟨(R Z1198 u95 95),Z5105,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u103 Z2016 103),(R (R Z6764 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2933 113),Z7532,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z545,Z4447,Z545,Z545⟩,⟨Z1389,(R Z5281 u120 120),Z1389,Z1389⟩,⟨Z2231,(R (R Z6937 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3385,Z7741,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z883,Z4820,Z883,Z883⟩,⟨Z1735,(R Z5577 u120 120),Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z7378,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z283,(R Z3986 u84 84),Z283,Z283⟩,⟨Z1114,(R Z4975 u120 120),Z1114,Z1114⟩,⟨Z1865,(R (R Z6318 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u113 Z2720 113),(R (R (R Z7465 u16 16) u58 58) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,Z4215,Z406,Z406⟩,⟨(R u93 Z1287 93),Z5148,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,Z6795,Z2048,Z2048⟩,⟨(R u127 Z3042 127),(R (R Z7577 u24 24) u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z564,Z4600,Z564,Z564⟩,⟨Z1416,(R Z5335 u84 84),Z1416,Z1416⟩,⟨(R u42 Z2253 42),(R Z6958 u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3458,(R Z7786 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R Z931 u84 84),Z4863,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1798 103),(R Z5668 u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2550 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z4050,Z300,Z300⟩,⟨Z1136,Z5042,Z1136,Z1136⟩,⟨Z1940,Z6386,Z1940,Z1940⟩,⟨Z2779,(R (R Z7484 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z476,(R Z4280 u84 84),Z476,Z476⟩,⟨Z1341,(R Z5203 u84 84),Z1341,Z1341⟩,⟨Z2083,(R (R Z6826 u24 24) u58 58),Z2083,Z2083⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7631 u58 58) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z595,Z4734,Z595,Z595⟩,⟨(R u29 Z1470 29),(R Z5384 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7076 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3510,(R Z7840 u58 58),Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37260 ok37260)
