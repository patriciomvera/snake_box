import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s17477 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543363628) (lf 90117) (lf 90117)) (node (lf 1450033) (lf 129753513033766) (lf 1450033) (lf 1450033)) (lf 14832804045) (lf 3293511)) (node (node (lf 900799099506311300) (lf 116561923440716) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8389107741) (lf 1153022670817132582) (lf 8389107741) (lf 8389107741)) (lf 16443613413) (lf 963849490866397200)) (node (node (lf 14161207443) (lf 936856483759947784) (lf 14161207443) (lf 14161207443)) (node (lf 128107132035209) (lf 140753461969006) (lf 128107132035209) (lf 128107132035209)) (lf 135256306770130) (lf 13423370312)) (node (node (lf 10773348923200854310916) (lf 936849887092736014) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12544308434414017740820) (lf 3293449) (lf 10469228572))) (node (node (node (lf 7158066364012550996100) (lf 1008918473160097838) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638464533) (lf 13960151096) (lf 31339638464533) (lf 31339638464533)) (lf 1843297) (lf 3539287)) (node (node (lf 95118293049483) (lf 1704059) (lf 95118293049483) (lf 95118293049483)) (node (lf 42336097181701) (lf 1153029268558086192) (lf 42336097181701) (lf 42336097181701)) (lf 15638257863) (lf 94568939094046)) (node (node (lf 954862087049461892) (lf 1153052355618258952) (lf 954862087049461892) (lf 954862087049461892)) (lf 114912724082829) (lf 1135041811574325428) (lf 14228676692)) (node (node (lf 12416589991) (lf 127553281785876) (lf 12416589991) (lf 12416589991)) (lf 12617996332616565440534) (lf 3522845) (lf 1008892084880932892))) (node (node (node (lf 10000375941) (lf 116560312827956) (lf 10000375941) (lf 10000375941)) (node (lf 31339772698647) (lf 129755660517446) (lf 31339772698647) (lf 31339772698647)) (lf 843843) (lf 3211625)) (node (node (lf 43433863553039) (lf 6124994647185017716744) (lf 43433863553039) (lf 43433863553039)) (node (lf 47834057990151) (lf 1071971072872398904) (lf 47834057990151) (lf 47834057990151)) (lf 16040943819) (lf 11544059948)) (node (node (lf 1543675913) (lf 7231862344203410636812) (lf 1543675913) (lf 1543675913)) (lf 8707854107422429315212) (lf 14020088513050675347548) (lf 85771570872336)) (node (node (lf 828759099600830600) (lf 107762206408726) (lf 828759099600830600) (lf 828759099600830600)) (lf 123159665344712) (lf 3326247) (lf 116553870065694))) (node (node (node (lf 9597689991) (lf 13422362688) (lf 9597689991) (lf 9597689991)) (node (lf 1515700) (lf 135255768875116) (lf 1515700) (lf 1515700)) (lf 8929278100447367282850) (lf 3424633)) (node (node (lf 1225005488064790536) (lf 17180983304) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 13490512069) (lf 1044949476047650886) (lf 13490512069) (lf 13490512069)) (lf 139104127590573) (lf 1135006073083625524)) (node (node (lf 10537304204) (lf 91268994875406) (lf 10537304204) (lf 10537304204)) (lf 1008921229187940496) (lf 140753999085790) (lf 79170072133648)) (node (node (lf 130304007577741) (lf 140751448227862) (lf 130304007577741) (lf 130304007577741)) (lf 122060556353738) (lf 3375425) (lf 1008918473160097822)))) (node (node (node (node (lf 1204357) (lf 9298122878036193493036) (lf 1204357) (lf 1204357)) (node (lf 35737416605713) (lf 101166881374256) (lf 35737416605713) (lf 35737416605713)) (lf 14832738461) (lf 3457357)) (node (node (lf 9597722763) (lf 14227767374) (lf 9597722763) (lf 9597722763)) (node (lf 175926223011888) (lf 1153030367398641702) (lf 175926223011888) (lf 175926223011888)) (lf 15369543845) (lf 10939924496)) (node (node (lf 1946329093) (lf 9002902895471056437256) (lf 1946329093) (lf 1946329093)) (node (lf 5302214667) (lf 1153052362329145452) (lf 5302214667) (lf 5302214667)) (lf 8389566549) (lf 963882483530252364)) (node (node (lf 12148056197) (lf 1062963870799069198) (lf 12148056197) (lf 12148056197)) (lf 14295916693) (lf 3162383) (lf 85766202310684))) (node (node (node (lf 2483101701) (lf 639022) (lf 2483101701) (lf 2483101701)) (node (lf 93089501971846011145191444) (lf 134152767569976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 23623114846) (lf 3473755)) (node (node (lf 112710479126669) (lf 8707493781512778776584) (lf 112710479126669) (lf 112710479126669)) (node (lf 97926681115941660810297348) (lf 1071971072335527984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781959) (lf 5235040286)) (node (node (lf 5838725143) (lf 1152999579327774732) (lf 5838725143) (lf 5838725143)) (lf 121510062301381) (lf 7986667575) (lf 14362001475)) (node (node (lf 15637880999) (lf 17181081620) (lf 15637880999) (lf 15637880999)) (lf 16577650899) (lf 3473695) (lf 7896125283639350624284))) (node (node (node (lf 13221666949) (lf 112155286831158) (lf 13221666949) (lf 13221666949)) (node (lf 11437512781245968695318) (lf 17181491270) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1990885) (lf 3195245)) (node (node (lf 79174434898054) (lf 1153003977105915912) (lf 79174434898054) (lf 79174434898054)) (node (lf 127008023044231) (lf 1153051259327840312) (lf 127008023044231) (lf 127008023044231)) (lf 59930564993069) (lf 112161125400622)) (node (node (lf 153935386165268) (lf 1153012773467504652) (lf 153935386165268) (lf 153935386165268)) (lf 61029271330887) (lf 141304224719085) (lf 9663922192)) (node (node (lf 3154485291) (lf 134150485868566) (lf 3154485291) (lf 3154485291)) (lf 15034122440) (lf 3178801) (lf 12080021534))) (node (node (node (lf 10134610055) (lf 639040) (lf 10134610055) (lf 10134610055)) (node (lf 1007677) (lf 135256305746036) (lf 1007677) (lf 1007677)) (lf 7047258181) (lf 3391869)) (node (node (lf 114910844559503) (lf 8781388844198808289288) (lf 114910844559503) (lf 114910844559503)) (node (lf 128107132035271) (lf 1107999870830952518) (lf 128107132035271) (lf 128107132035271)) (lf 1067481769849749676) (lf 117660831105078)) (node (node (lf 1288046537603203086) (lf 108861181181966) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 14430150867) (lf 3187075) (lf 109960827043856)) (node (node (lf 129754184654988) (lf 108862657576996) (lf 129754184654988) (lf 129754184654988)) (lf 8389402717) (lf 3506497) (lf 639006)))) (node (node (node (node (lf 1204359) (lf 112155286749230) (lf 1204359) (lf 1204359)) (node (lf 11879678096) (lf 127555160834096) (lf 11879678096) (lf 11879678096)) (lf 6510338127) (lf 3277139)) (node (node (lf 24740957888523) (lf 117661971955796) (lf 24740957888523) (lf 24740957888523)) (node (lf 581699) (lf 1107999868683468838) (lf 581699) (lf 581699)) (lf 7047274535) (lf 810737553593761820)) (node (node (lf 99516339626131) (lf 1071971069651173384) (lf 99516339626131) (lf 99516339626131)) (lf 1679437) (lf 139104664576181) (lf 13691805772)) (node (node (lf 10847144907794593103878) (lf 1153052356020912142) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16443416773) (lf 3522833) (lf 810733700068573212))) (node (node (node (lf 4630618117) (lf 98960341909556) (lf 4630618117) (lf 4630618117)) (node (lf 134702591025317) (lf 13960249412) (lf 134702591025317) (lf 134702591025317)) (lf 141302345490641) (lf 3408225)) (node (node (lf 6346382602072256233604) (lf 81372987424776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8412670172896167502018) (lf 1153049059767681072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1621353597059760200) (lf 1335326)) (node (node (lf 47830836371475) (lf 96766418878476) (lf 47830836371475) (lf 47830836371475)) (lf 130306155323533) (lf 7986913385) (lf 15033983072)) (node (node (lf 15637815461) (lf 1153030366190682132) (lf 15637815461) (lf 15637815461)) (lf 16577650887) (lf 3227941) (lf 116558702215196))) (node (node (node (lf 2617319431) (lf 13422362678) (lf 2617319431) (lf 2617319431)) (node (lf 3825655861) (lf 16376266868) (lf 3825655861) (lf 3825655861)) (lf 1990887) (lf 3285391)) (node (node (lf 9664848006) (lf 101164197019656) (lf 9664848006) (lf 9664848006)) (node (lf 8486466154191170060422) (lf 1062963874422947908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13429720636300764741676) (lf 1335342)) (node (node (lf 253979) (lf 936857583540027404) (lf 253979) (lf 253979)) (lf 123709085556937) (lf 140754468896988) (lf 7822194185559232315408)) (node (node (lf 59926403964965) (lf 936845489583030294) (lf 59926403964965) (lf 59926403964965)) (lf 761883) (lf 3359031) (lf 112155286831134))) (node (node (node (lf 13356032135) (lf 14362001472) (lf 13356032135) (lf 13356032135)) (node (lf 4362575917) (lf 1153029267752779812) (lf 4362575917) (lf 4362575917)) (lf 7315693605) (lf 3539325)) (node (node (lf 792713258540826760) (lf 936839991085285384) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 14027399365) (lf 1153055658313941062) (lf 14027399365) (lf 14027399365)) (lf 1648378493627318318) (lf 116561319460928)) (node (node (lf 303139) (lf 130851414065166) (lf 303139) (lf 303139)) (lf 14430134419) (lf 3293443) (lf 116557896908816)) (node (node (lf 26941189349391) (lf 130852890460196) (lf 26941189349391) (lf 26941189349391)) (lf 6241820701) (lf 3195205) (lf 16912449566)))) (node (node (node (node (lf 1335435) (lf 116553870213166) (lf 1335435) (lf 1335435)) (node (lf 1482805) (lf 135251742343216) (lf 1482805) (lf 1482805)) (lf 6375989279) (lf 3359063)) (node (node (lf 42334217805837) (lf 138552827412566) (lf 42334217805837) (lf 42334217805837)) (node (lf 1630403) (lf 1153052357631524902) (lf 1630403) (lf 1630403)) (lf 7986798631) (lf 963856087936163868)) (node (node (lf 117110136283269) (lf 8781713103371979554824) (lf 117110136283269) (lf 117110136283269)) (lf 12249124504285601153036) (lf 1135041812513980628) (lf 1597518)) (node (node (lf 126455045701766) (lf 90169885884436) (lf 126455045701766) (lf 126455045701766)) (lf 9003002017000365523092) (lf 3391773) (lf 1008892084880850972))) (node (node (node (lf 9463472261) (lf 12080119860) (lf 9463472261) (lf 9463472261)) (node (lf 134152768102548) (lf 135253084520516) (lf 134152768102548) (lf 134152768102548)) (lf 17248821457) (lf 3539297)) (node (node (lf 7527046286980976582788) (lf 936830095480487944) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8412670172895966150788) (lf 1153029269094957112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449976939) (lf 918841537910636588)) (node (node (lf 14362534034) (lf 127552744914956) (lf 14362534034) (lf 14362534034)) (lf 8707854109071898132676) (lf 206716105818168) (lf 702640708720492560)) (node (node (lf 12416589961) (lf 140751448211476) (lf 12416589961) (lf 12416589961)) (lf 15101255893) (lf 3162407) (lf 94562295316510))) (node (node (node (lf 4764852231) (lf 14227767350) (lf 4764852231) (lf 4764852231)) (node (lf 4362543157) (lf 130857453863016) (lf 4362543157) (lf 4362543157)) (lf 1925315) (lf 3277173)) (node (node (lf 26939175854093) (lf 127552476479496) (lf 26939175854093) (lf 26939175854093)) (node (lf 40136939708425) (lf 140751448604740) (lf 40136939708425) (lf 40136939708425)) (lf 139104127639757) (lf 954862087988478004)) (node (node (lf 10478020865789331144716) (lf 1062963870664851468) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 123159329734856) (lf 17249001695) (lf 810727101388193808)) (node (node (lf 59926672416781) (lf 936856484699471894) (lf 59926672416781) (lf 59926672416781)) (lf 1827037) (lf 3391803) (lf 123151745286174))) (node (node (node (lf 9740205138888510980100) (lf 116561655005256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4094074909) (lf 1153051257985663012) (lf 4094074909) (lf 4094074909)) (lf 15906709733) (lf 878287698908119056)) (node (node (lf 1204243) (lf 936845488643506184) (lf 1204243) (lf 1204243)) (node (lf 13490495625) (lf 1071986467645800556) (lf 13490495625) (lf 13490495625)) (lf 7986913395) (lf 548928)) (node (node (lf 1351843) (lf 936839991487938574) (lf 1351843) (lf 1351843)) (lf 64327135043605) (lf 3514795) (lf 85765531090972)) (node (node (lf 25841409253391) (lf 107763280150566) (lf 25841409253391) (lf 25841409253391)) (lf 15101305045) (lf 3342661) (lf 11543167020))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116559775957036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416622125) (lf 130853024677926) (lf 35737416622125) (lf 35737416622125)) (lf 16980353237) (lf 3342663)) (node (node (lf 1006739467) (lf 117661435084876) (lf 1006739467) (lf 1006739467)) (node (lf 1441187618913452080) (lf 936856485773213734) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 15906676933) (lf 963877532305375248)) (node (node (lf 115458788458643) (lf 1153029265873731592) (lf 115458788458643) (lf 115458788458643)) (node (lf 8560226109437932765320) (lf 140753864622196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2007157) (lf 112163272900684)) (node (node (lf 10773348927598900822020) (lf 1153022669206519822) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 12544308438262509764628) (lf 3326217) (lf 1134992876326076444))) (node (node (node (lf 1089541) (lf 13690830894) (lf 1089541) (lf 1089541)) (node (lf 64325255864357) (lf 127555697705016) (lf 64325255864357) (lf 64325255864357)) (lf 193520556818524) (lf 3359067)) (node (node (lf 95117487743109) (lf 16509747227) (lf 95117487743109) (lf 95117487743109)) (node (lf 97926681115943860034904130) (lf 936857585955946544) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15638257831) (lf 10939121694)) (node (node (lf 954862087519248516) (lf 1153055654153191432) (lf 954862087519248516) (lf 954862087519248516)) (lf 130305886871749) (lf 2023543) (lf 1135023665269669972)) (node (node (lf 11879637129) (lf 129752305074196) (lf 11879637129) (lf 11879637129)) (lf 12618104422856248672278) (lf 3359007) (lf 10469507100))) (node (node (node (lf 11074117765) (lf 117659824472116) (lf 11074117765) (lf 11074117765)) (node (lf 65424767508519) (lf 130855172161606) (lf 65424767508519) (lf 65424767508519)) (lf 106994141370981130044981282) (lf 3309929)) (node (node (lf 43433863667727) (lf 7305586267904576503816) (lf 43433863667727) (lf 43433863667727)) (node (lf 98531217785703672605851654) (lf 1098992670636671032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130857723322570) (lf 1135001672419401772)) (node (node (lf 3825393685) (lf 9002749775282748817420) (lf 3825393685) (lf 3825393685)) (lf 8707854109071898083468) (lf 14020088513050675347516) (lf 774698303697960976)) (node (node (lf 1044936280432230564) (lf 108861718052886) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 15034138836) (lf 3391789) (lf 123151745138718))) (node (node (node (lf 10134560903) (lf 112155421147200) (lf 10134560903) (lf 10134560903)) (node (lf 499763) (lf 17181802604) (lf 499763) (lf 499763)) (lf 1876069) (lf 3449251)) (node (node (lf 79724190736521) (lf 6125057697579801018376) (lf 79724190736521) (lf 79724190736521)) (node (lf 128106595147973) (lf 1062963874557165638) (lf 128106595147973) (lf 128106595147973)) (lf 139104127393965) (lf 1135006070465912884)) (node (node (lf 14765236372) (lf 96766553096206) (lf 14765236372) (lf 14765236372)) (lf 5839167571) (lf 17249050849) (lf 9664118800)) (node (node (lf 130303739076749) (lf 96768029491236) (lf 130303739076749) (lf 130303739076749)) (lf 1810525) (lf 3408193) (lf 13690830878)))) (node (node (node (node (lf 1335429) (lf 123156845821996) (lf 1335429) (lf 1335429)) (node (lf 1369129474381430828) (lf 107763951239216) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 16980353181) (lf 3359055)) (node (node (lf 13624254603) (lf 14362001486) (lf 13624254603) (lf 13624254603)) (node (lf 175926222979120) (lf 1062963872409681958) (lf 175926222979120) (lf 175926222979120)) (lf 1892455) (lf 1135014318145765392)) (node (node (lf 3557007381) (lf 1153030365385375752) (lf 3557007381) (lf 3557007381)) (node (lf 15772262603) (lf 1153055660864077932) (lf 15772262603) (lf 15772262603)) (lf 8389566517) (lf 1008918477656555596)) (node (node (lf 8412526040113556504708) (lf 1071971070053826574) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14832804037) (lf 3244303) (lf 85767141834780))) (node (node (node (lf 4630585349) (lf 14227767342) (lf 4630585349) (lf 4630585349)) (node (lf 93091568025198314593337380) (lf 135252279214136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 23623114844) (lf 3490139)) (node (node (lf 112711552868493) (lf 78074452492296) (lf 112711552868493) (lf 112711552868493)) (node (lf 97926681115943859833552900) (lf 1098992670099800112) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15503777959) (lf 13086867486)) (node (node (lf 5838659591) (lf 81373255860236) (lf 5838659591) (lf 5838659591)) (lf 130306155323589) (lf 16577880279) (lf 1135024762163740739)) (node (node (lf 15637733513) (lf 8707601874500905631764) (lf 15637733513) (lf 15637733513)) (lf 14430134423) (lf 3522847) (lf 112160655638556))) (node (node (node (lf 13221798021) (lf 117653516058678) (lf 13221798021) (lf 13221798021)) (node (lf 1515577) (lf 15570960488) (lf 1515577) (lf 1515577)) (lf 1876163) (lf 3244397)) (node (node (lf 79174434898054) (lf 90169080578056) (lf 79174434898054) (lf 79174434898054)) (node (lf 1035945575462789314) (lf 936857587298123844) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 59930162339885) (lf 10939383854)) (node (node (lf 153935386165256) (lf 936845488911941644) (lf 153935386165256) (lf 153935386165256)) (lf 52232104501263) (lf 141304224719069) (lf 774698304369164304)) (node (node (lf 3154468875) (lf 135249997512726) (lf 3154468875) (lf 3154468875)) (lf 778333) (lf 3244337) (lf 4295409694))) (node (node (node (lf 11208351879) (lf 963886874261880896) (lf 11208351879) (lf 11208351879)) (node (lf 417835) (lf 17181884534) (lf 417835) (lf 417835)) (lf 7047258149) (lf 3416479)) (node (node (lf 114908697043081) (lf 9002749773083725561864) (lf 114908697043081) (lf 114908697043081)) (node (lf 114912455614601) (lf 140751448621126) (lf 114912455614601) (lf 114912455614601)) (lf 1135037413930401964) (lf 123156241842230)) (node (node (lf 10551960965571011592206) (lf 13959806990) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 16309199059) (lf 3195139) (lf 7822338300747308433424)) (node (node (lf 129753983254668) (lf 13959987236) (lf 129753983254668) (lf 129753983254668)) (lf 6510321693) (lf 3522881) (lf 14227767326)))) (node (node (node (node (lf 1335431) (lf 442414) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 129754184122416) (lf 3691421747) (lf 3691421747)) (lf 6510338079) (lf 3375445)) (node (node (lf 42333143932939) (lf 123159530176596) (lf 42333143932939) (lf 42333143932939)) (node (lf 614467) (lf 140751448358950) (lf 614467) (lf 614467)) (lf 7449927751) (lf 89620667088924)) (node (node (lf 117110136283283) (lf 1098992667415445512) (lf 117110136283283) (lf 117110136283283)) (lf 59928551710733) (lf 139104664461525) (lf 1135019264605519939)) (node (node (lf 10847144912192639614982) (lf 82473304375316) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14295802005) (lf 3408153) (lf 98966515908636))) (node (node (node (lf 2483200005) (lf 918833285130797108) (lf 2483200005) (lf 2483200005)) (node (lf 134702591025301) (lf 127556503011396) (lf 134702591025301) (lf 134702591025301)) (lf 15101305041) (lf 3440993)) (node (node (lf 7526974222789667537028) (lf 6051198663690790535176) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7822338331541218279556) (lf 1153051258790969392) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257865) (lf 548894)) (node (node (lf 47832447049751) (lf 107761535320076) (lf 47832447049751) (lf 47832447049751)) (lf 130306960629957) (lf 7986913337) (lf 16912769148)) (node (node (lf 12416491657) (lf 1062963871201722388) (lf 12416491657) (lf 12416491657)) (lf 14430036119) (lf 3260709) (lf 117658213859356))) (node (node (node (lf 4764803079) (lf 963882476215304246) (lf 4764803079) (lf 4764803079)) (node (lf 4362543159) (lf 16510484598) (lf 4362543159) (lf 4362543159)) (lf 1892547) (lf 3342703)) (node (node (lf 9597698182) (lf 107761266884616) (lf 9597698182) (lf 9597698182)) (node (lf 1035945575395639430) (lf 1071971073677705284) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13429788191944845393964) (lf 1597486)) (node (node (lf 221195) (lf 9002902897670079692812) (lf 221195) (lf 221195)) (lf 114912724066449) (lf 140754468831452) (lf 94567664025616)) (node (node (lf 59926403964941) (lf 936849887629606934) (lf 59926403964941) (lf 59926403964941)) (lf 1007711) (lf 3408183) (lf 5235015710))) (node (node (node (lf 1122313) (lf 15033172032) (lf 1122313) (lf 1122313)) (node (lf 4362575901) (lf 9002902910864219226148) (lf 4362575901) (lf 4362575901)) (lf 7852564549) (lf 3383707)) (node (node (lf 936845489248256140) (lf 8707610875103090622472) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 128107132035269) (lf 1062977069367787624) (lf 128107132035269) (lf 128107132035269)) (lf 13503516619794991923246) (lf 117653516083264)) (node (node (lf 319523) (lf 135249460641806) (lf 319523) (lf 319523)) (lf 8929188018558074372242) (lf 3350935) (lf 117657408552976)) (node (node (lf 26941189316623) (lf 135250937036836) (lf 26941189316623) (lf 26941189316623)) (lf 8389369933) (lf 3227973) (lf 11543101484)))) (node (node (node (node (lf 1597579) (lf 123151745286190) (lf 1597579) (lf 1597579)) (node (lf 31339638579237) (lf 17181311024) (lf 31339638579237) (lf 31339638579237)) (lf 15101321431) (lf 3408215)) (node (node (lf 81000834017446539126980612) (lf 138553498501216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1663171) (lf 936849889374437424) (lf 1663171) (lf 1663171)) (lf 6912794663) (lf 10940022812)) (node (node (lf 810733704834072708) (lf 9003074032256896827400) (lf 810733704834072708) (lf 810733704834072708)) (lf 100344827939107644646129676) (lf 1135041812513980596) (lf 963886874261880899)) (node (node (lf 12416508069) (lf 101165002326036) (lf 12416508069) (lf 12416508069)) (lf 1761367) (lf 3440925) (lf 10469425180))) (node (node (node (lf 10000343173) (lf 109963242962996) (lf 10000343173) (lf 10000343173)) (node (lf 134152566636692) (lf 17181474884) (lf 134152566636692) (lf 134152566636692)) (lf 1153045214564942032) (lf 3162467)) (node (node (lf 1171471) (lf 8707529810309797806088) (lf 1171471) (lf 1171471)) (node (lf 1630279) (lf 936857586492817464) (lf 1630279) (lf 1630279)) (lf 7315742763) (lf 963864884029186092)) (node (node (lf 117657878806662) (lf 129751768203276) (lf 117657878806662) (lf 117657878806662)) (lf 8117504253868195217548) (lf 1024123) (lf 6346382602065745772560)) (node (node (lf 15637881009) (lf 1153049057888632852) (lf 15637881009) (lf 15637881009)) (lf 14430150857) (lf 3211559) (lf 11543085086))) (node (node (node (lf 2617434119) (lf 14362001462) (lf 2617434119) (lf 2617434119)) (node (lf 4362543157) (lf 135255500439656) (lf 4362543157) (lf 4362543157)) (lf 1925283) (lf 3252619)) (node (node (lf 26939175854089) (lf 129751499767816) (lf 26939175854089) (lf 26939175854089)) (node (lf 57729259986953) (lf 1153051260133146692) (lf 57729259986953) (lf 57729259986953)) (lf 139104127639725) (lf 1008905283517022260)) (node (node (lf 10478164980977407000588) (lf 82472901722126) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 114912656949392) (lf 2105591) (lf 810727102059282448)) (node (node (lf 59926403915789) (lf 936857584211116054) (lf 59926403915789) (lf 59926403915789)) (lf 1810643) (lf 3506491) (lf 524318))) (node (node (node (lf 9731907719) (lf 117661166649416) (lf 9731907719) (lf 9731907719)) (node (lf 8389107765) (lf 936845490656772134) (lf 8389107765) (lf 8389107765)) (lf 16443580645) (lf 107212047630352)) (node (node (lf 1543675923) (lf 1153018270757289992) (lf 1543675923) (lf 1543675923)) (node (lf 128106595131529) (lf 1099008065410072684) (lf 128106595131529) (lf 128106595131529)) (lf 111830139851395719213236274) (lf 1597504)) (node (node (lf 1368227) (lf 1153012773601722382) (lf 1368227) (lf 1368227)) (lf 12544308438262509879364) (lf 3547567) (lf 85766202179612)) (node (node (lf 61026049777679) (lf 108862791794726) (lf 61026049777679) (lf 61026049777679)) (lf 15101305037) (lf 3162439) (lf 963864884029161516))))) (node (node (node (node (node (lf 1106053) (lf 9298113870836938735660) (lf 1106053) (lf 1106053)) (node (lf 26941189365777) (lf 135251071254566) (lf 26941189365777) (lf 26941189365777)) (lf 14832803997) (lf 3391821)) (node (node (lf 5033271307) (lf 123158993305676) (lf 5033271307) (lf 5033271307)) (node (lf 1441187618913452080) (lf 1153029267886997542) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 15906676901) (lf 1008895936393117712)) (node (node (lf 1220629) (lf 936857583271591944) (lf 1220629) (lf 1220629)) (node (lf 5302231115) (lf 140753998839926) (lf 5302231115) (lf 5302231115)) (lf 8389566579) (lf 954875284275494988)) (node (node (lf 88255274414894044026257412) (lf 936857583674245134) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 14295916741) (lf 3522827) (lf 94568469331996))) (node (node (node (lf 872488965) (lf 117653516173358) (lf 872488965) (lf 872488965)) (node (lf 64325255864341) (lf 129754720993336) (lf 64325255864341) (lf 64325255864341)) (lf 193520556818524) (lf 3391835)) (node (node (lf 112709673787525) (lf 16509788278) (lf 112709673787525) (lf 112709673787525)) (node (lf 97926090784102505085681668) (lf 1153030368069730352) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911047) (lf 13086670878)) (node (node (lf 1237015) (lf 936826797213990924) (lf 1237015) (lf 1237015)) (lf 112713566560397) (lf 7986896983) (lf 1135023662652096579)) (node (node (lf 15637815463) (lf 134150351650836) (lf 15637815463) (lf 15637815463)) (lf 12618104422856248573974) (lf 3408159) (lf 1134992876326354972))) (node (node (node (lf 13221601413) (lf 123157382692916) (lf 13221601413) (lf 13221601413)) (node (lf 65424633159703) (lf 134153707094086) (lf 65424633159703) (lf 65424633159703)) (lf 1892581) (lf 3342697)) (node (node (lf 81604190059559036492267526) (lf 936831194992132104) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 98531217821732469624815622) (lf 1107999869891428408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941613) (lf 10939187246)) (node (node (lf 3825393673) (lf 1153011673955860492) (lf 3825393673) (lf 3825393673)) (lf 61028197556295) (lf 14020088513050675216444) (lf 79168461324304)) (node (node (lf 1044931881714614408) (lf 13959872534) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14363033800) (lf 3457325) (lf 376862))) (node (node (node (lf 11208302727) (lf 963882476215304256) (lf 11208302727) (lf 11208302727)) (node (lf 499755) (lf 135255903092846) (lf 499755) (lf 499755)) (lf 7315726437) (lf 3187075)) (node (node (lf 114908697059469) (lf 7305649318299359805448) (lf 114908697059469) (lf 114908697059469)) (node (lf 110514274869385) (lf 1071971073811923014) (lf 110514274869385) (lf 110514274869385)) (lf 1135037413930598604) (lf 13086752822)) (node (node (lf 14765236364) (lf 101164599672846) (lf 14765236364) (lf 14765236364)) (lf 7718215763) (lf 17249042656) (lf 79170072215568)) (node (node (lf 96768634421388) (lf 101166076067876) (lf 96768634421388) (lf 96768634421388)) (lf 6510321749) (lf 3440961) (lf 117653516173342)))) (node (node (node (node (lf 1597573) (lf 138550008840236) (lf 1597573) (lf 1597573)) (node (lf 1369121227842879504) (lf 108863462883376) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1826911) (lf 3457359)) (node (node (lf 13624270987) (lf 15033172046) (lf 13624270987) (lf 13624270987)) (node (lf 1597507) (lf 1071971071664439334) (lf 1597507) (lf 1597507)) (lf 7449944167) (lf 89620666892316)) (node (node (lf 5704491029) (lf 1044949471886901256) (lf 5704491029) (lf 5704491029)) (lf 13758980235) (lf 7852433461) (lf 1008918479804039244)) (node (node (lf 1368103) (lf 140751448162318) (lf 1368103) (lf 1368103)) (lf 16443482325) (lf 3326223) (lf 1008892084880785436))) (node (node (node (lf 1409392645) (lf 14362001454) (lf 1409392645) (lf 1409392645)) (node (lf 93091568025198314593337364) (lf 17181376568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15101321425) (lf 3318163)) (node (node (lf 112710479093893) (lf 936826796945555464) (lf 112710479093893) (lf 112710479093893)) (node (lf 117111747322053) (lf 1107999869354557488) (lf 117111747322053) (lf 117111747322053)) (lf 9076870068535266164902) (lf 117660831105054)) (node (node (lf 5838921751) (lf 936831195260567564) (lf 5838921751) (lf 5838921751)) (lf 114912724033677) (lf 16577781975) (lf 15033720928)) (node (node (lf 12416589989) (lf 936839991890591764) (lf 12416589989) (lf 12416589989)) (lf 14967038151) (lf 3178789) (lf 10469621788))) (node (node (node (lf 1006706695) (lf 123151745286198) (lf 1006706695) (lf 1006706695)) (node (lf 35737953558581) (lf 15839395948) (lf 35737953558581) (lf 35737953558581)) (lf 1876131) (lf 3162479)) (node (node (lf 79174434898054) (lf 91268592222216) (lf 79174434898054) (lf 79174434898054)) (node (lf 963880284776317062) (lf 1153030369411907652) (lf 963880284776317062) (lf 963880284776317062)) (lf 68726792233005) (lf 117653516083246)) (node (node (lf 153935386148872) (lf 9002803818478277361676) (lf 153935386148872) (lf 153935386148872)) (lf 61028197523471) (lf 1153060609204256988) (lf 774698305040252944)) (node (node (lf 1417261) (lf 17181098006) (lf 1417261) (lf 1417261)) (lf 761939) (lf 3309875) (lf 112155286749214))) (node (node (node (lf 13355835527) (lf 1008922871206674496) (lf 13355835527) (lf 13355835527)) (node (lf 11585104750432842235930) (lf 1153012775078117412) (lf 11585104750432842235930) (lf 11585104750432842235930)) (lf 7852630117) (lf 3441021)) (node (node (lf 114910844559501) (lf 1153011673687425032) (lf 114910844559501) (lf 114910844559501)) (node (lf 15638012103) (lf 1153049061244076102) (lf 15638012103) (lf 15638012103)) (lf 1135037413527748780) (lf 112163272884288)) (node (node (lf 1288081172555055126) (lf 127552879132686) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 14295916691) (lf 3219847) (lf 112159850332176)) (node (node (lf 1062946280693858444) (lf 127554355527716) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6241820749) (lf 3547567) (lf 14362001438)))) (node (node (node (node (lf 1597575) (lf 112155286831150) (lf 1597575) (lf 1597575)) (node (lf 7717953587) (lf 130853695766576) (lf 7717953587) (lf 7717953587)) (lf 6376054863) (lf 3391829)) (node (node (lf 24740957921293) (lf 138552693194836) (lf 24740957921293) (lf 24740957921293)) (node (lf 680003) (lf 1153049059096592422) (lf 680003) (lf 680003)) (lf 7449927719) (lf 107212853215260)) (node (node (lf 99516339626117) (lf 1107999866670202888) (lf 99516339626117) (lf 99516339626117)) (lf 59928551661581) (lf 139104664461493) (lf 117653516173379)) (node (node (lf 88859811120685952352403462) (lf 936831195797438484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16443416725) (lf 3424537) (lf 85766202376220))) (node (node (node (lf 4630683653) (lf 12080037940) (lf 4630683653) (lf 4630683653)) (node (lf 134702322458773) (lf 129755526299716) (lf 134702322458773) (lf 134702322458773)) (lf 17248821469) (lf 3490145)) (node (node (lf 7527046280383705464964) (lf 6124985639985762959368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8412634141899923931268) (lf 1153052358302613552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638241481) (lf 1597470)) (node (node (lf 10134634630) (lf 108861046964236) (lf 10134634630) (lf 10134634630)) (lf 121509793800333) (lf 7986815033) (lf 16912449603)) (node (node (lf 15637880997) (lf 1098992668220751892) (lf 15637880997) (lf 15637880997)) (lf 16577650839) (lf 3309861) (lf 123155772080156))) (node (node (node (lf 1543626759) (lf 13690830902) (lf 1543626759) (lf 1543626759)) (node (lf 4362543159) (lf 2097360) (lf 4362543159) (lf 4362543159)) (lf 1892515) (lf 3482023)) (node (node (lf 1187857) (lf 108860778528776) (lf 1187857) (lf 1187857)) (node (lf 1646665) (lf 1098992671441977412) (lf 1646665) (lf 1646665)) (lf 110016824868412175078228012) (lf 107214463828020)) (node (node (lf 1286173) (lf 1153030365653811212) (lf 1286173) (lf 1286173)) (lf 123709085556881) (lf 139104597410012) (lf 79168461455376)) (node (node (lf 26941055082509) (lf 9002839852772854530070) (lf 26941055082509) (lf 26941055082509)) (lf 680011) (lf 3424567) (lf 116553870213150))) (node (node (node (lf 4899020807) (lf 16912449600) (lf 4899020807) (lf 4899020807)) (node (lf 8389140541) (lf 1153030367264423972) (lf 8389140541) (lf 8389140541)) (lf 7852564517) (lf 112163272884259)) (node (node (lf 936845489248256136) (lf 9002758780282980319240) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 114912455598217) (lf 1099005866386817128) (lf 114912455598217) (lf 114912455598217)) (lf 16040935654) (lf 123156241842240)) (node (node (lf 352291) (lf 17181032462) (lf 352291) (lf 352291)) (lf 1744981) (lf 3449251) (lf 123154966773776)) (node (node (lf 61026184060967) (lf 17181212708) (lf 61026184060967) (lf 61026184060967)) (lf 6241755165) (lf 3260741) (lf 810742495222071340)))) (node (node (node (node (lf 1335443) (lf 524334) (lf 1335443) (lf 1335443)) (node (lf 64324987412517) (lf 107764488110136) (lf 64324987412517) (lf 64324987412517)) (lf 1843423) (lf 3424599)) (node (node (lf 95117487743115) (lf 9530466318) (lf 95117487743115) (lf 95117487743115)) (node (lf 1728707) (lf 1153022671488221232) (lf 1728707) (lf 1728707)) (lf 16040927463) (lf 10469531676)) (node (node (lf 954848892909928580) (lf 1153051256106614792) (lf 954848892909928580) (lf 954848892909928580)) (lf 114912724082885) (lf 1135041812513849524) (lf 14228414548)) (node (node (lf 11208532105) (lf 107762072190996) (lf 11208532105) (lf 11208532105)) (lf 47834326425623) (lf 3473693) (lf 85767141982236))) (node (node (node (lf 11074084997) (lf 7896125296833490157620) (lf 11074084997) (lf 11074084997)) (node (lf 1098979476296204436) (lf 13960265798) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 876645) (lf 3342691)) (node (node (lf 25840603766799) (lf 8781316786604770230280) (lf 25840603766799) (lf 25840603766799)) (node (lf 47834058006599) (lf 1153030368606601272) (lf 47834058006599) (lf 47834058006599)) (lf 16040960235) (lf 1008900885470511148)) (node (node (lf 14362534022) (lf 135249326424076) (lf 14362534022) (lf 14362534022)) (lf 8707800064226900869260) (lf 1007731) (lf 6641530507245635469328)) (node (node (lf 15637815433) (lf 96767089967126) (lf 15637815433) (lf 15637815433)) (lf 15101255881) (lf 3227943) (lf 1135001672419213342))) (node (node (node (lf 4764917767) (lf 15033172022) (lf 4764917767) (lf 4764917767)) (node (lf 466997) (lf 17181769832) (lf 466997) (lf 466997)) (lf 1990851) (lf 3375481)) (node (node (lf 26939175837705) (lf 130851011411976) (lf 26939175837705) (lf 26939175837705)) (node (lf 57729259970569) (lf 1153052359644790852) (lf 57729259970569) (lf 57729259970569)) (lf 130307900154029) (lf 1008913530995081268)) (node (node (lf 10478164998020038606868) (lf 936831195394785294) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 123159329734800) (lf 2105583) (lf 98965710602256)) (node (node (lf 90673421238059478307651620) (lf 1062963871335940118) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1810635) (lf 3522875) (lf 13422362654))) (node (node (node (lf 9731907717) (lf 138551887888456) (lf 9731907717) (lf 9731907717)) (node (lf 4094009373) (lf 1153018272770555942) (lf 4094009373) (lf 4094009373)) (lf 15638241477) (lf 107212047908880)) (node (node (lf 10134659219) (lf 936849886690082824) (lf 10134659219) (lf 10134659219)) (node (lf 15638077641) (lf 140753327751276) (lf 15638077641) (lf 15638077641)) (lf 16577896691) (lf 138546787147840)) (node (node (lf 1351717) (lf 936845489046159374) (lf 1351717) (lf 1351717)) (lf 12544200348022960848916) (lf 3178761) (lf 918820090991067164)) (node (node (lf 11142049619144025096206) (lf 13960003622) (lf 11142049619144025096206) (lf 11142049619144025096206)) (lf 16980386013) (lf 3211591) (lf 11543248940))))) (node (node (node (node (node (lf 1138821) (lf 117659287601196) (lf 1138821) (lf 1138821)) (node (lf 35737416622097) (lf 17181229094) (lf 35737416622097) (lf 35737416622097)) (lf 16980353229) (lf 3440973)) (node (node (lf 80396297311661228071944203) (lf 138552156323916) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 175926223011896) (lf 936857585284857894) (lf 175926223011896) (lf 175926223011896)) (lf 16443547845) (lf 1008913528579162128)) (node (node (lf 1946329107) (lf 8707754990291166740488) (lf 1946329107) (lf 1946329107)) (node (lf 5167996939) (lf 1153055660595642472) (lf 5167996939) (lf 5167996939)) (lf 64329148440629) (lf 963882476215304259)) (node (node (lf 12148121765) (lf 1153030365788028942) (lf 12148121765) (lf 12148121765)) (lf 16443416787) (lf 3244301) (lf 9297933718055750565916))) (node (node (node (lf 1409359877) (lf 123151745400878) (lf 1409359877) (lf 1409359877)) (node (lf 64324987297813) (lf 130854232637496) (lf 64324987297813) (lf 64324987297813)) (lf 193520556818524) (lf 3440987)) (node (node (lf 95118293082253) (lf 936825697433911304) (lf 95118293082253) (lf 95118293082253)) (node (lf 97926681079912863791333380) (lf 1062963873080770608) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015) (lf 112161125400606)) (node (node (lf 3691241495) (lf 9002650696090946486284) (lf 3691241495) (lf 3691241495)) (lf 130305886871693) (lf 7986798679) (lf 14362632278)) (node (node (lf 12416508041) (lf 135249863294996) (lf 12416508041) (lf 12416508041)) (lf 14430134471) (lf 3440927) (lf 109961632350236))) (node (node (node (lf 11074183301) (lf 138550545711156) (lf 11074183301) (lf 11074183301)) (node (lf 11437233557518980268054) (lf 135253218738246) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1925349) (lf 3178861)) (node (node (lf 81605370723237347941498886) (lf 8707538817509052563464) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 118210990497927) (lf 140751448506424) (lf 118210990497927) (lf 118210990497927)) (lf 68726792478765) (lf 10939269166)) (node (node (lf 3825377289) (lf 9002758782482003574796) (lf 3825377289) (lf 3825377289)) (lf 43435743043599) (lf 14020088513050138345532) (lf 79170071937040)) (node (node (lf 1044936280432230536) (lf 127553416003606) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 15034138824) (lf 3457327) (lf 918833285130780702))) (node (node (node (lf 13355786375) (lf 13690830912) (lf 13355786375) (lf 13355786375)) (node (lf 499739) (lf 17181818990) (lf 499739) (lf 499739)) (lf 7852597349) (lf 3219847)) (node (node (lf 114908697059465) (lf 8707601867903835865096) (lf 114908697059465) (lf 114908697059465)) (node (lf 14027399367) (lf 1098992671576195142) (lf 14027399367) (lf 14027399367)) (lf 1135037413930598572) (lf 117653516083254)) (node (node (lf 120956816359564) (lf 107761669537806) (lf 120956816359564) (lf 120956816359564)) (lf 102158438002440724053245970) (lf 3162371) (lf 9664200720)) (node (node (lf 129754184655012) (lf 107763145932836) (lf 129754184655012) (lf 129754184655012)) (lf 6510321741) (lf 3473729) (lf 123151745400862)))) (node (node (node (node (lf 1138823) (lf 12080021550) (lf 1138823) (lf 1138823)) (node (lf 11879686289) (lf 13960085552) (lf 11879686289) (lf 11879686289)) (lf 6510338135) (lf 3539279)) (node (node (lf 1155085) (lf 16912449614) (lf 1155085) (lf 1155085)) (node (lf 565315) (lf 1098992669428711462) (lf 565315) (lf 565315)) (lf 7047274567) (lf 89620667023388)) (node (node (lf 5704687637) (lf 1062963870396416008) (lf 5704687637) (lf 5704687637)) (lf 1053954476615417994) (lf 112434676543674628493180980) (lf 13691543628)) (node (node (lf 10846928735012479320070) (lf 1153049057485979662) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14832803989) (lf 3457297) (lf 10469359644))) (node (node (node (lf 2483134469) (lf 15033172014) (lf 2483134469) (lf 2483134469)) (node (lf 101716973625493) (lf 108864805060676) (lf 101716973625493) (lf 101716973625493)) (lf 17248821471) (lf 3375457)) (node (node (lf 112711552966797) (lf 1152999579059339272) (lf 112711552966797) (lf 112711552966797)) (node (lf 125908377247941) (lf 140751448440880) (lf 125908377247941) (lf 125908377247941)) (lf 1908841) (lf 123156241842206)) (node (node (lf 30238650327059) (lf 90169349013516) (lf 30238650327059) (lf 30238650327059)) (lf 121510062301325) (lf 135805928259798) (lf 15033172035)) (node (node (lf 11879620745) (lf 936856484565254164) (lf 11879620745) (lf 11879620745)) (lf 14967038103) (lf 3195173) (lf 8265096193911231774748))) (node (node (node (lf 1543577607) (lf 524342) (lf 1543577607) (lf 1543577607)) (node (lf 3825655861) (lf 15973613678) (lf 3825655861) (lf 3825655861)) (lf 1925351) (lf 3244399)) (node (node (lf 9664848010) (lf 96766150443016) (lf 9664848010) (lf 9664848010)) (node (lf 1035937878814244998) (lf 1044949475913433156) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13429788191944845590572) (lf 123156241842222)) (node (node (lf 237595) (lf 1153018271025725452) (lf 237595) (lf 237595)) (lf 12322920488879339945998) (lf 140754468897004) (lf 774698305979777040)) (node (node (lf 24741897609229) (lf 7305658333195195957270) (lf 24741897609229) (lf 24741897609229)) (lf 1007709) (lf 3391797) (lf 442398))) (node (node (node (lf 13355901063) (lf 14227767360) (lf 13355901063) (lf 13355901063)) (node (lf 4362575925) (lf 1153022670682914852) (lf 4362575925) (lf 4362575925)) (lf 7315693637) (lf 3506557)) (node (node (lf 114910844559497) (lf 7305658325498614562824) (lf 114910844559497) (lf 114910844559497)) (node (lf 13490512009) (lf 1153051260267364422) (lf 13490512009) (lf 13490512009)) (lf 1957999) (lf 13086867520)) (node (node (lf 1288081172555055118) (lf 129751902421006) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 16309215443) (lf 3260675) (lf 9664315408)) (node (node (lf 26941189349415) (lf 129753378816036) (lf 26941189349415) (lf 26941189349415)) (lf 8389369941) (lf 3178821) (lf 15033171998)))) (node (node (node (node (lf 1204363) (lf 5235015726) (lf 1204363) (lf 1204363)) (node (lf 92487031301390908245950482) (lf 134152230699056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 6376054815) (lf 3424597)) (node (node (lf 42333143965709) (lf 123159664394326) (lf 42333143965709) (lf 42333143965709)) (node (lf 1614019) (lf 1153051258119880742) (lf 1614019) (lf 1614019)) (lf 7986798663) (lf 954852741669879836)) (node (node (lf 117110136348821) (lf 140751448113160) (lf 117110136348821) (lf 117110136348821)) (lf 12249124504285601153092) (lf 139104664330421) (lf 1335374)) (node (node (lf 15503515783) (lf 8707538824106122330132) (lf 15503515783) (lf 15503515783)) (lf 134704470204565) (lf 3490073) (lf 918820090991263772))) (node (node (node (lf 4630814725) (lf 98961281515572) (lf 4630814725) (lf 4630814725)) (node (lf 134152768102564) (lf 130855037943876) (lf 134152768102564) (lf 134152768102564)) (lf 141302345474257) (lf 3514795)) (node (node (lf 7527046286980976582794) (lf 7305577260705321746440) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8412670170696942895236) (lf 936856486981173304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108541542600) (lf 107213926957100)) (node (node (lf 117657878806662) (lf 13959790604) (lf 117657878806662) (lf 117657878806662)) (lf 130305886822541) (lf 7852597305) (lf 16913031292)) (node (node (lf 15637717129) (lf 1107999867475509268) (lf 15637717129) (lf 15637717129)) (lf 9076798001593970114710) (lf 3326245) (lf 138548935098396))) (node (node (node (lf 2617368583) (lf 639030) (lf 2617368583) (lf 2617368583)) (node (lf 466999) (lf 129757942218856) (lf 466999) (lf 466999)) (lf 1990891) (lf 3539315)) (node (node (lf 9346855575561) (lf 13959757832) (lf 9346855575561) (lf 9346855575561)) (node (lf 57729259987013) (lf 1107999870696734788) (lf 57729259987013) (lf 57729259987013)) (lf 13429788191944442740780) (lf 918841538447507508)) (node (node (lf 51129237020685) (lf 1044949472155336716) (lf 51129237020685) (lf 51129237020685)) (lf 123709085524113) (lf 17249001711) (lf 9664053264)) (node (node (lf 59926672416805) (lf 9076626829067826954262) (lf 59926672416805) (lf 59926672416805)) (lf 104576584825608356753915930) (lf 3359035) (lf 117653516058654))) (node (node (node (lf 4899086345) (lf 13422411848) (lf 4899086345) (lf 4899086345)) (node (lf 4094074925) (lf 1153049058962374692) (lf 4094074925) (lf 4094074925)) (lf 6778560549) (lf 123158389325859)) (node (node (lf 936845489248239752) (lf 1153012773199069192) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 15638012101) (lf 140753059315816) (lf 15638012101) (lf 15638012101)) (lf 1990771) (lf 1335360)) (node (node (lf 417827) (lf 1153011674090078222) (lf 417827) (lf 417827)) (lf 64327135158341) (lf 3482023) (lf 138548129792016)) (node (node (lf 61026184060943) (lf 96768163708966) (lf 61026184060943) (lf 61026184060943)) (lf 8389369885) (lf 3293509) (lf 98967589650476)))) (node (node (node (node (lf 1597587) (lf 13422362670) (lf 1597587) (lf 1597587)) (node (lf 33538930286629) (lf 108863999754296) (lf 33538930286629) (lf 33538930286629)) (lf 1827031) (lf 3490135)) (node (node (lf 112709673787531) (lf 1703963) (lf 112709673787531) (lf 112709673787531)) (node (lf 46734412161093) (lf 936856486444302384) (lf 46734412161093) (lf 46734412161093)) (lf 16577798375) (lf 13087506460)) (node (node (lf 954862087519248530) (lf 9003083039456151584776) (lf 954862087519248530) (lf 954862087519248530)) (lf 130306155323595) (lf 1103514964915290292) (lf 14227767363)) (node (node (lf 15637733541) (lf 13959856148) (lf 15637733541) (lf 15637733541)) (lf 52232641372183) (lf 3490077) (lf 963856087936139292))) (node (node (node (lf 13221568645) (lf 12080234548) (lf 13221568645) (lf 13221568645)) (node (lf 31339772796967) (lf 127556637229126) (lf 31339772796967) (lf 31339772796967)) (lf 876647) (lf 3178857)) (node (node (lf 43432789811215) (lf 82472499068936) (lf 43432789811215) (lf 43432789811215)) (node (lf 56630151028807) (lf 1062963873617641528) (lf 56630151028807) (lf 56630151028807)) (lf 15906726091) (lf 1008913530458210348)) (node (node (lf 117657878806662) (lf 17181016076) (lf 117657878806662) (lf 117657878806662)) (lf 8707854109071898132620) (lf 2072701) (lf 702640711002193936)) (node (node (lf 15637880969) (lf 101165136543766) (lf 15637880969) (lf 15637880969)) (lf 15101239497) (lf 3309863) (lf 4295344158))) (node (node (node (lf 4765048839) (lf 16912449590) (lf 4765048839) (lf 4765048839)) (node (lf 532537) (lf 134156257230956) (lf 532537) (lf 532537)) (lf 1990819) (lf 3408249)) (node (node (lf 1225005488064806924) (lf 135249057988616) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 114912455614661) (lf 1153055658179723332) (lf 114912455614661) (lf 114912455614661)) (lf 139104127590605) (lf 12080930868)) (node (node (lf 10478164998020038606860) (lf 90169483231246) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 123159329702032) (lf 2105567) (lf 79169132609552)) (node (node (lf 90673421238059478307651596) (lf 1098992668354969622) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1728715) (lf 3350935) (lf 963882476215304222))) (node (node (node (lf 13490069641) (lf 8265096220299510841420) (lf 13490069641) (lf 13490069641)) (node (lf 8389107757) (lf 936849888703348774) (lf 8389107757) (lf 8389107757)) (lf 15638241445) (lf 954870333050617872)) (node (node (lf 14161191059) (lf 1153022668803866632) (lf 14161191059) (lf 14161191059)) (node (lf 14027399305) (lf 1108016364176457838) (lf 14027399305) (lf 14027399305)) (lf 16443662547) (lf 138551552344128)) (node (node (lf 10773348927599370608674) (lf 1153018271159943182) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 12544308438262509879316) (lf 3211529) (lf 1008892084880654364)) (node (node (lf 11142328842871013457934) (lf 127554489745446) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 15101304989) (lf 3227975) (lf 109962706092076))))))
set_option maxRecDepth 524288 in
private def p17477 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188c1eb456f8c4a0f5a1b3c61106cd09b62ec826c842f173410b40878b0a021a001c56f0005159e2b380028ae315c40014bcf8a9212045e74bf5894a0b2a5efc05917e92f0e02f8bde976b0a645e1418188e20602080c29d02012e0e02f8bb489830a6c2604b7588322e0a2b6c2970ad92d9614b8b7496bb01bc5ae430f85360c3a0c5c17903150ace14b82b285730a5c15c42d185320b421b9c29d06e52c761408b1c856b0a5c15a42b1852e0ac259cc29716c918ae2038b3885df0cb415a42cd80c60a6417783b30599176e1eb826d0bb618aa60bc067182b12945ac4bcd85de0a641d88bcc97db120c5f645db8c6e176a609c219024117062ef85c0975305cc0fa8ba898232e9c258461d87ae18741d14c0f800e0332290c4a90a4118563358614981b2cc41414c0b82e607ec0c842a9851e0aa20c9c17303252fbe0b9849117dd302623484b097b305cc5fa81fb17b1301e06b807897a305cc5e8466387260f12313c3d70c3b18743318626980b12445ed42d380da0b4a601c469177f12342584667977e160a09bc06f026d0e261c483e08cb71284167c29900ce0b3a279c4b909e5192633386488b1319942c4464f8cb6193a600c1d908de0c545e44bff8b7208325fec01701a52fee1c883c497bb11f41c98bdc8baf19cc2eb826c85c712841714bdb82e62f6a5fcc0af02392fde23c8be697eb124c1a682c297e709045ef4bf1807602022ffc39507910ade14b82b68b17031c2c585fe8b93111c27a45b98b9216e25f7c24103252fb614b804517d92ee60b98bb8979312e4268413789420a641768bc8819704dc06543af875e18025f6c33705692fae19a832507c10b8e23e82e297d305cc0288bb989322ee25f3c4bd09d10b8e17184b697cb0a3c01582a897c712f427a4bdd852e2f725aacb5509c92eb62cc85a48be32eb42f84be182e61264122819297bb01245ee4bdf82e6126c0c94bdd85ee0ada5edc1f303212f6630083af03212f5e31f84b097ab001400a848707220ada322c5830bbe19142584bd3969e17f21d7c62d0b7d0eae1d783ab07c12f460fa8190979f139c5aac4570a3101c60388b5485f3121c1c882f896330a5c58c4bc5848a2f122c0c62d0b012f36254806705a12e260b88b88978b05cc5e24bcb82e607cc0c880c50b7a162e32d858a97930ecc1684bc78012001409a4bc58922016c0c942cb85320b2a5e1c06d059d14861d882ca827b0bcc23e84b6827304f400881388a3b104c5bf44ed8a42112428e44eb89da111c2754bc186a20fec1a145c58caa171228dc4fd0a352efe2ef8644830305c401781db03012ef604480b48bbb09b42f685dc8bab198c2ea436b86d614025ddc08901952e960298ba49773090c0c94bb7802611825dac49b05870a441614bb38522017c162490980a2017c48446598ca219625d8c17b094e11825d7c0d10af9040608083ab06e516be03c85af175b199c2bf45cb8cb6172a5d5c38507c12ea62588191174f034431f45c98cca17225d2c291058601e42fdc5fb0cca15f25d1c011002e032a5d0c37b173f19b430bc6630c2d0be614b82f9007e0ada5a3c257145506160b88b4703092e7613982868cc319b429c85758aea1982153c28f054d2e6e33285fa973305c40c04b978c8212c22a1c53b0a852e560318080972705044cd4b918282272a2a0c53b0a812e3e24e84b6971b161c2d84b8b89fe0f825c4c22108d600cc0c14b878a2e154205cc0fd023902de05b800701712e160a8812702d92e0e0a880c302dd2e0613f84cd0a8d2dfe213828916fb18d431b85e888470f942114b7b87462d2c2d34b79880e154a091c5510aa613f42408460823f047c00481228adb0124159456b800615b42b544c189820c3a5bbc08b064202d22cac6630b292dd623e82b096e711ac0c04b5d85322d725b8c275051104de00b813696df07341084b6d81fa04ea5b5c2e716b12da61b483e096cf0b8c5af464d8cca19325b2c48900960ad22fbc62d0bed2d8e33385ae96c30ba45afc4a116b12d761d982e705a1011e0238235024116de1d8852e8ae715cc2db4b5b85320b325acc299059d2d5614c8b588af716ac213857b0c71168e5aa85a28aef15dc2d44b5989560b3a0ccc17b03312d5e1ff816496ab19cc31742d385320b4a5a6cb4d084d161e32d858696a722142b188868c1719cc305464b8cb6192a19dc3fb06752d461fe8552969f199c2f846198ce61862306c5990c6115de2bb860c8b8719ac2e14b4d8cd218c230fc6370c3d2d2e2ba861c969310240b24b478bee18b42da459f8812167a5a2c40b02c92d0e285827b0a892d0618f83e0967f127c25b4b3d8af219ba59bc66904f22cda59dc30d07c12ce62718554963b14ec58e4b378a760fdc2858544966b2c841434b338aee163c06f4b318bc616663358598965f2c841424b2d830e07922e7c66b0b9d2cae14d829d07c12ca61b1837e964f0d8c1d14b25829e0fdc0ae4b238a76096c28582850a862c8633485e2963f084c1244b1d87ee151258dc47b096d2c6624382b68c7716b4068c6650b71033e067800f01a117ae2bd85ea8ad315a431d84428b8f19542e34b1781fa0082334c66b0cd12c562f08b138ce6168a588c4430c7e199431d459f815e05922bcc5790b3d2c3e2088426961b053c1f5827302b910ae0a8841302d910a621583cb0851) (ReplayFast.packedGroup 6 0x5dc10b41538a7a13ea043c153010d326e13e8c9a96f30a045bc4c37806e30da5fec05f17f9316e2028c5a8c6f01bc31b452185321482591c275164513ce1a6849303ee13ca669c48519a52f4e205855085f70bec5e94c9b87ea326a66ec3eb0c1b09e4212860d1931319614083f70b3219a40ae8c65163902b61588409015909ae1fa826a99b7049c2154635881e18d25bdcb7b02d9336610781e699af105c094816c99ab09d462f4b7987ee057a2bbc4e316f109ae04b815e847f10642b084ef0aee05ba0fec26b050608fc0fe4cd38086078c0c5433386460ccc1f044f1897213c2335c0510cd50d0e5a78b630685196e17d865a99a300dc23b82a896db018c5b64ccf844e060a666cbd516b132ce2418cb2847306b411c4c1198220642665c0ab09c9189602f862496ab00dc23b8c3705520c441ba8b54999300dc23b8b98976f00545db4cb18926036c658422188ee0882174c4a108f20ba425b4cc781b601e2662c469054d188e24d862299630d345d24cab85be32aa5a6cb4d0a8d0cae1958b388b13129c5f14441890e32c20c7c63b173104be16c82c2818b05cc2c480d10322063c0628441025e159a661c00501a5330623284b0997f0fdc1408546997b2c541434cbb87ee151a2e2c5c50bcd2ffe0fa8bff17a132962528be285eb120c01f82f51949304e6098c48854b17c41524cb185e232c265cc7570ece32de1018752971b2e3404d4cb58c760642659c2f1065632c61c882b0988b014c6224caf80be18a22c5c34d0b1532b602982c4976312f45d84cab89063292654c44f09d1329e24182f1194b0cac15a4ca38106036404d464580a6119416d848f0c892dae2528b6a827b127409e4ae188262b82650c05117a1327e0fb80d90419327608385708b7307d424a8051041a16e40c846678cce30220b5c12902d52e1e2018b86993702640af4c9987d6318264bcb450082322264ac3b706d20f22588c5110a2a1182265c4cb09922c42649c451088a147a648c60d084d323e05f816f191b168c21440ad890e0e5c15b80ad02cd2b862bd816e959f09f404a815e921b2b3c48682d915c12c4658884b09917102c2a94c898816058a0efc271040607240ef4c8788fe062a642c0a91689320e1fe841d0ac610ea640cb4506622de263fc0a902cd31960828c648ba709b42e98246969302a45a4460587e6181263ec41b087531ee2408be698f30e541e24c5d8ce23172051c0a3013a008263bc483056d31d659785448cdb0fbc29c866d0a890cfe1ef833e862f0c1418b4c738ac61542638c5d50b4d31be334854498db0ffc4614c6b968a102c0f0855298d3061c11b4c67814e2d12632c5030471318e03080d283d302ac0f445778aee0d3a630c10b02b9317e1f785090a8931762848b1c98b7045c0b14c5990560a7c40f4c57870e0f8262ac3ff02c5314e09682488cdb15d433649cf84f617b4085866f0af20572477c30f07c1230e0538164918301bc5ad405d939e230c02f805d1181230e4e788ef00b6230a4e7c04f00a2014c4e74c5188ee308a58bc069162d2ff624d81908b5f308c06e85ae833301ac0cc4047872a011a09fc06917fa04fa627c46b096131360368c1498871224621434388ee0d0a625c045056531262358c22988f122402582b8988b123c16d802908d61912603c457088e147a5dfc46b177d0096012804d180d18de1d982e10c6d310e02582b68c8b191403c4c41875a0e9c1f04c3f872615b261ec48905e20bba61dc47d05e60bba1cbc049072d0bbe02282ee87af0c642ec83d697a312545e84c35844630d261cc06f16bd30de23b82a6985b12846164c3588ea060a185c30b098530ce2508bb4986312540c84c2f80f22ebc0c84c2d85d22ed2615c0e9019930a602b863b17b5309e03080e31775309603080e30101308e01781d51731088601a82210305308602d82410325307e21c835e983b017c24d8bd0972f2e5c3044c1388d62e5e5b18b9687bb0c441ad4343806e0aa40c1837518250cf619e83dd06850666253819887130e3c1c44bdf884a15bc318458b80b22f7c0fb858a9837113c2724c19893a2f8a602c421078515361fe854c97e716645864bef80b62fba5ecc12d05892f4e01f8bcb88fa0ad2332c2410cc92ea6204816696332f4c1624397872e2c625d3c06716b52e062b885be96e719046044b43974e3022339c057180919ae24881908ccb2e0c1d7c3af1785194602c849b03e619445c1465789060ad232ac3ff02cd194630185c1032118f621083c68c6f12ac168463587d61092316c057179518a62488ba88c4b124c5ec42ef852e0bba311c05117b5184602f8bf28c1305c45b946058a762e020aec14f02b905a60a8816882df05440b7417f82e205fa0c1c1710305057e0a7815e82b3053c0ac415b829e056a151c28f05450a9614782a485570a3c155416d82a205b20b5c15102d506560b98194831f05cc0c742c585220b120c8c173032117b629d8b428a8b14ec2a245478a76151a043c5ed010d16ae2f685aa8b4317b42d045918bda16422efc6370c69165e31b85968b1b177c2c645838bbe160a2b8c62d0ae1180631686008bb31954304458f8caa163a2b7c66b0add09b6335826c8ba319ac30245858ce616122e6c6730ba10d9e32883668acf19942b344fb8cae13ea221c63d08850f5e31483d68b0b)) (q (ReplayFast.packedGroup 6 0x17826c5c10d0e16349a6c4c0bf15c1361e0938b85049e1c326c2c02b08de0aa20c2c4770309360e27d8ca30b0e16f26c0c061010135fe01480789afb014403c4bb389362eca6bdc22315a935e640184cd110106160c282aa9aef27ac5818223158d33de0088cf69aeb049c2bd4bad830e08ea330cb25175a05b22a2c6610a8935ce1438d7196fa10a26b7c4a10595144e1f5874089bf137c28985549a2b09bc68a4d1f87ea347a630c03318c1326613c8c989adb00a44f540c580aa03125aac48116a935a61398d689ac70ecc6b14d6b84fa057a215c4d3085535a6598815e9acf02f45704d65817a05ba453c9a301b603644534d6380de0b42648c413192135862058c89046a155215cc3370571315e62b896a9abf10a45be828a9abb03fc08e4d5b82f2079a6acc40b0aa904460888162847b08f45de476b87ce0f943b5495983ae07544ac4d5788fa0ada6aacb150fcd354e58885549aa305e46a840a5814a008262bca0f01b6235a1c6c38d18ad35460bd81c08907120c15842b989060ae23c3c27304e209d43c340d792d624dc06b88d68af7104c2bd816c9a9f103c21244d39626134a6a6cb131709352e03380f49a9307dc0f98a029a73335413a8b34816b022401c80b483f305440fc4c0d981a17b263dcbd318f6322a65dc2810b3219a45bc8cbb011e34e2123c1290e1a335a0fccb130b9a175c0b481f9048d351e12b814a9a8b10140b24ba397461eba6a1c2611459279600389e49a8304344d44a7d83f629f269fc1e10421151e13a854683df07bc123431987da0c622e1c007002e048210ecc89192e04820eec5c304da08740ee4c539136314c4054b3784f22cda69ec0190026032269dc5290a7134e626281ec8457084c1154d3785d6020269acaf70a6e2c0a684c2731a1134ce12c8b310a7934c60bc817b03852e061488b8082d702fc0b54b8180be2e045fe470b8e16166a59bcb370bc6345612d8286939f0fdc4e74d1388fe07b2688c5e3050d31c60998417049231c40b64d018032002c0594239847208ea67bc005023933a600780050169339e28b84030aa93386200834107be0e62426c257109931ae62d83c298bb0b5461b484d9a022132629c4cd110930361e683a28a8707442a1445788ae113c297423d8082010c11e4b6984223452513c40116d1279600280cc934723e44be80d71295077e0ef87e6933314a4629486d86e20f823f3c27105111c362d3870b8b2a05221eac70b0e1a008208ac11507aa035410880d50fcd0f5667483d510351f0e13f8c5e8f5f01a409a47a196422c723ccc3f1021a0e0a26ac10d18b90f56102880a84d704940a4411599ee04544398ce704d6035443687e684d731a467b811504d60f5221ecc6b14350f564398d010f85037e06080de84d708cc64441158f6a21cc1398cf707aa18ac673843d04960a2c2f085e310ba2c4c2cc826b022a33843f0443d98d20f563da8cf7087a138c4398ce70f5d0c6618c83d506fd10f621e8ce71a2613542f0878d0f322c4c69844d599ee061c6068d11087b061c606831119ee145c29f81cd04321e8426a823313462664238817f0b62192c21e44d589aa095c42644d599ee061c60685770a7e08644f28a2509aa12e42ae8a269a6333843bf4b3196620a1a606c87319ee145c6738c0c8f5f33dc28b87ae981b1ed43d7c25f04e630343d74d2d8a5234ae1b18b7b882e2dea436cc89046634aa3d0c86d0f41349e1f88d268f5f09cc69683f10f5d34be2058c8904661552436c10d10d934b61398d270f5d34ae2058b4503c21552694c3f104e6349e086815c9a4b0d745074d23821a2ca2690c00d003e04722a7c51509c2153a68fc09702b52c961408b249a3b0b5c4824d0f85020fdc6874a1593ee258c0fd8a148a832e7c2a04d1b80720202667c405199d31761408b250b423172031c0630275346601d823c99cb10146724d1784a60a1a68ac5651435344e145828904e6094c3cc4cf78aca135a2a2c2750a89135e06a8cf689a71784145443d89ae10f4269426584ca0a0a2e2c0bf1665077e2e281de9a13342413548279656048a26ac1cd0622138c512847102fe209c26a4d1199ce09cc14485e30b3218ac271851703d6023c0af83f111251f0e06a87c2996b016c65a4d0d8b3208246864d0f8a8e2cf45bc4cfb84ea33ec1444ba9815e2ea2686c5e305112cce59985a88cdb14243364965817a05aa3e1c0cf0f86259208ac78d04d62082088c111022a0082685c5190479342659882889a0f2c541444d0584be340e65e8cd697f32c540b745c9888a172235fc04117f1032e03480ca8d7b1af435f84608b2f165c2f44d0184a6217267fc7310e5a118267ec503047533ee2f1866919a9337e598828a90ff082466f47af8f5e09ac43f4cf9889211142974cf7819e1f0c4ba48278c9616c23f3c0cf12c61f0e3f38827017e1f0a3f3c0bd01821f9a67accbd170933ce03480cc99e32c5414142b9808a0ae2677c40914aa0cc40b24ced86ba2952675c0bf083205ba674c2091015339e103882e99cb045c0b34ce38bd60a1a670c0bd024e05a266fc2750c0a19c42f5828886730f7c19c4ccf822e02bc0b34cc187ee2b3a65bc4911981323e2088c8e815b121c0564c6188ea333a5edc207196d04be029812e82d7105c0b5453d84f2318227dc05717b50d9e14a8366842f) (ReplayFast.packedGroup 6 0x3408e8001010a006c378867d021a0f0c20f8b2b044a02cc3768097125504ae5f98630809f168c66b4015883a1582000c4310002108400a86b9078e131c2b2841f05350056380800180fe04ac0008015009e007c00682970ab215942d08135143a2cac201854b023a28a42c3899a826b097c12b86e4802b000400f8015051a237c5158135053305144e5428d803e005409a800109260a6414689bf05fa14d44e3429985320a7433844938002235c4e2805d828a2882000c001009f0b5406a839905320a5c5338a3b14922384015805300f2160452a864305fa300c52e4001803e005409a8299052e00043988357133a0c0a000c24b05aa03541cc8299052e10842b2805d0352066c18183530d5610a43178639162617ac3128001148627a44e18a3f145e00a402789a080030b5406a86b50da6124c1a686ef174a0a2c000858a8da703541cc89f1188a296235ac16f0d6918961cc829911aa237435a87190e220d34229c3e715c1017612582d507320a6414b805d133a0c0c1a984290c6218e42cc85eb13ce114c39086d311aa237431288aa8da71c8414c805d13ce0e6414b86d3148625a451f8a2f03f611a460844538402083c076828b168a114a369c29900ba279c1cc872113da1c0c36949ed87320a5c4b8896712b625b46cb8c0293cf03541cc829713f2233450189ff0056268603c85810c86300a4cec1bb05fa03d4390c0150036034a381c0bb0e051c264bf8a7d15691c165028a6503f625ca381cd4914291ba605381e48dbb0d344b546d783b60754553469598f21542313c627164d035e04080d688b333c466b4437886e3262229c6950d6e326c376439988b2114c27a429b85360a5c14e8389071a0e62352c10d1a3d0a3614686e902521a9228ec3eb04e61472263c297098e28ea35ec2db12011ae616a83c88d5b2df414346ab8822104c35546759692319c33a45ed84b609d459a85ec8d0f02a46724677814e2cb233ac4e9191519c620f83b68cdf102463f4653852e0a7428b839988060e62305c21304a214a463845f384ea31d22d0c40b1655166e13a8d16898f0a6452484c705ae29722c6c10d0e41161e1bc87208af30cc427440c78106194c2c680c688bb075c664444b83ae36421eac49518410a36093812d0d59061601b8184844b101c39b411b96323312042c12b010a0b5414c8297098e08945178a3114660b6c469859b023610a43188599164a00b414b8299145e0a3400a800d010203bc0738a0b12ce0164041845d193a05cc0b8844a8237166c1128297053228bc04284c714660b6c4698a31051a19dc08d868701de039c505896700b2020c22e83d5133a00b464e43d5810a0a5c1128299145e131c51982db11a6046c3438a3101de1b742cd808f02aa34841ca83d488bb16fc2da86731892112e4fc819d13cd046e112829702aa086408d810b1339046e00f800d0235089604284c705aa00542bc82d905ae292c46c860b1446112c04780eb16f22fc42cc85a1134218c43388429163a0894343444b810a15e416b84c705aa0b6446c8015001a020404284c70af20b5c49c82d911b2292c29f8459089603bc508845d039a07642738a5688bb02142bc82d7098e0b6446c8a4b01ce25b40778a110a7e24e4337803108b2114c225845d1946161c2f986750c6210a467f46758cd2369458e8473055519be22c844b06220c542728a568c170054006808101de03ac07381b3034e284449c896d13da27fc0ea8d908af3021426382d5053200540068a3d147e0b7423488d50af2287c04080ef01d6039c0d981a7141a24d44b489e913f619cc31d8c228af3021414c84c7147e292429f844b053611742bc8519071a14d42ac8a468af3021414c84c7147e14dc52245278c7630d2263c2d508a6112c25b440185ba34721eac45908a6112c00f8015001a117400d840107aa131c337857919362cb435e44c788b2114c225845d197e1814262809b0d79100614d8297053a10041cc8341020a131459e8b24810b0214218c4c70257368c2938a548137083c0c381ec810b10a404d808508620a5c31885990cd236945928b79163a32fc082808f0a0613146708720813710c421486310b3219a45bc8315197d0216214867508621c041fb828d0c5e18c430586190b3219a46d28b2516f22c7465f8705006a365428184730bde17cc1dd864b0b0e17b428287090dae041c20786b90e0604ac04d8083010a2f241a746b9964a04146608bad0d7110c6218853f0aca36822cdc4c716f210de2cc8631085110c62cd8da1086210dc595459b852e28c2293c435085e2caa263c45908a6112c22e8cfe8583166c30b837c8257024426385670ad204ac160852707491a1e34381150db92cf659e8cbe9b4b16643348b2506f22c726d1c42d08662caa6d0c2971475366e23482dd1b362f92654c445195136562378d949b1f11c46c74d9f873603540654d9d85022cd465f4c1180a230426cdc5f11af930be06e8051185d36560188d9496db0e6c5b64b81860a0fb430e444382e62e020cac17309f2091422185c10329366623482dd17c90ebe1d78bb29b2f1244028863f17b303445cd8bd91785365618a82a69b270ecc4604d91893613ec31d8cc89b1f075c5cc4d8d801e0c3a3b6c4331881129e3bb84cd0ed9127624e84a7038930462488c1083f309bc109828303f2))) (q (q (ReplayFast.packedGroup 6 0x101c26f44dd844a1e6a193c3270ab10c2e26e830a89c70bac60b41dd84ee07720fec26303f910f612b8998885700bc2d744098d5a10920f4c4e303d1090e1008701132207cc54c415f8d82080437b801302be1b44103868882bf08040af41eb8496338a0afc45b089a05e40f28ccb1ab502c60178b8d173102561fe800b08b611342b1841d0aa6162c27440198e0628544b881f512c1004e37b8095001605ec00981790032157406981eb0e06057c058871083d7002c0bd817912c625c44b0871103ea02c637f8c6703ca02c434786c9011e03220afc17b13ee156c2b186a30d8a28643678243048a10aa058c24b0161037e02d8bd114ca2f1452c40958016286c058824b02f6281c04a845b08aa05e427a871114ce15dc0f2869b03ea1b2404786c701930fd46b440b188aa113469887371aa10256005845b089a19d2005c6890dee002c10386d08017002c5a2808f012a09c40058b45011e1a4c06a8717081202c4350859f0d0a349204ac2890bc2179c589858f0e2e037c67586a280171bdc21e869301aa002c36880c90d1a0fac0bc8d0902be0254353808f03d61a82064c0d51a7a02f44b180c912e910f6349845508be113422d8cfe81632d1406a845b089a02c421e8cef09d102c664580b0863309c418c46918d961ac2059c23304c1002e005801904021a4437886ff01651a4e20e85630df6320c06a83fd08aa117c2a9852f077a0ea45a0835a8d2305e410081e50de107ae27181ea8d0b083c064c55d040205ec00980190aca156c06486b10d221bd436786eb0d0a1c1405e8255022a22744b086db048a07e2348c6890dee1474348868f168a023c35746918a3a104c0bd8705017a1a443728961011e090c5a286928d5f1a2436886918e1a02f4599415f84e60a242f085e3162616640af83cb07d61abc3678d650d0919c613983f502b90076005801d0e4e0ee408e86710d220ee4369844d08be14644d246718d3619c442c87268ce31c9c1dc8723049619c434d4723889a002c00e845f02f2047468546718ce21c8a42cc3b909aa1c72393c69b04be09cc3938d030d611fe61f785090a891e862088b7e8e6f01fc25b46e18dc224ec36ec6dd125e075c49847318f420a1a390c1331a5919c613986708e330fa421246d983f607dc53d46978ac62f4a348c6910d2e1b62378c6f70de21a22388c6d10d82080c37b470d88263592380c4ef0e1207dc0fa897a8dab1b0439984cd0e1d1b4e36a850b0da51bfe2718d5a8d2f042c34b46fb88b6115427a856089cb116c226859f09ca356a378c2090d811bbe65d8d108d971b2c3444691821a043c34840b18016006405885771a011bb61f6830507ad09e613c8d328d9702f405f86ca80c7018c14546e597f20a2a370c6dd13de075450946dd83b607644f146d58dc2143439146d38a121b6235cc52d0d051ade4d188a7115a037449244a7894e1d4a35ac3e90f6d1a2e00780050165171609982510a522c7a211ccbd02d90c661038d071ac9089611283191a8a216218cc84f0632217442b8411084618c4334868b044a2d12204c5c519d50f8e094857a844b1f3c42782250816102442f88550d721d8c05387f9099a0f8c42b42258d6e1ad43b180a910aa213c3fc82710da618e42f582248da70c6442e83e70826109a35ac7f9109e082413886b505111ade18c885d0b3e21541f388c30d6e1d8a35cc31910ba0f9c35bcd8910ad1ad62f08b1319d6215a34fcb1516e90c6642783190d3e09bc62d88348d57097c69c469f909e0ee442d825f1a061f3a33dc20305090c6642c884f06321f3a295c52d0a561182031cb7d0849002603180091729025613980951a1a35aa329cb290ca6335a1f1c3e307fe102c42e885f082209d45a645d184be362a18cc3190b4a19ec40943198b32174430a86691a521e6c18c868b99aa217a18cc56319062d146448bd31916023c19881050a06131418c88548b2f05342cb82868d07107c2b0467f8e1a05b233ec25f04ea340a33dcb7510ad19e6139825f0ce32cc4693466d825234aa329c6170b4d063e0148051031e064a2fdc49b195a17ec6be463380620aa2312c089008200022d1c04d198d16860368b5a8b1b09d462f8b210b35162e1fd83550875141e239828f1992060c28384ca8b0f03945de4559897e022c187400180022c5a088c0010221152e0008d528a6b00045d844c780022c42051c0010145048e000812288c30004230402180020082220c2f108822fec194831d0755124e01f82b2868703f401d8342886301446bf440d80a200a46bf860901aa2dba1ecc48f189d0e66237803703ae2e5a152c50d03050a760758d1a853709cc1f58c9102bd0a5e12c8d02814b000404f80a4851b26fc5c988d0826b00ac1528078810b17ac006c2731a2d000621886fb001a1a7c00084290c7217ac12f828704ea1cda000c0010b421034214862f0c6618e458985950bd63224082825f0516053406d86b4809f293c36e8a3c800300340008679010a2cac33d841f0852013c341408584be10841cc83d9080a102c33f868b04ea19b429185650ac100362148135001a02141f586310b322b3c14686b70dfe326436a865319ce04142718d1f0dd90a3631c85eb04e6089612f8286826b000433e801f84e6006e12f8d72801b163400683eb161a166431886ab084900362108155003e) (ReplayFast.packedGroup 6 0x269c17c814711bd00ce6c989ca804b012c50c802d14b6066c0258a19027a269c10589f30066064446f82df000e0014022893d05d629a463085b50b0210c401280d5019a25ca175c19111be269c0a08a530882272a174cbcf14d50b7e10589f30066064446f82df14d2121c1c882b705cb0bc452942df934e31842da85810862035452982f10483307c5354191809606e450c4033841627cc0258a19006606e446f403385aa00b452d818d0096286402882db148e294c0198007000a01145b5893d048216b4068819118561c12120c9a718c206045348cb314c100ce0258a191956298401981cd03b624f4177832d01da11146258ce916ee0e2c62082d0806732ac530802d14b6269c019818d0c1216b42d880d10c96064416f8a650e0a137c120831105c7111415a42df894a13d41658447075a179a105c04b035a28620cdc491027b0684502406f80e22812025c02d14b6012c17c8a69027a27cc0d98688809704f44f9806f12e600b44d388df004e066c1058a4700960b546218b3914a60e2c18e8c410b41012e50288df14b6294c120804b094a2992105c8df14a600b452d89a7004e04f44f9820b14c2191406e82de80971244028804b03ea18a46178465127a298419b81e30b0d0b7e61e893c859b051c515424185be2ed2105c04b194d066e09e89f3134e051c0cd8a2a827b01bc4b9802d14b6269c019820b059a298409e864116c63124304893d039a011419b858714a504f646f8a5b027a0884523413d805e281452d84ab048204f42558be2859b237c0178a0514b600cc6c78b630c82088452384ab0482313c246819914c9090616a8bb484430b6c1ec420b805e082c502413d977e2992037c06f13e600bc502822111be036c09e4221805a082e52d81a7041504f60168a5b00de27cc4d3802f140a050462289cb0c6e291a074c071148d01be4d3806f004e03a2037c06f01d3237c0d98a2b005a04f452d406f8912012c0168a5b134e036c0a381411456272c0cd8a050ce616fc2c08d7d14a60b5416d85e7148e0eb4460402d934e00b4523865b11be2d9c0378b90805b090450c80e912e6269c5298c3b127a00b41668c3b127a0bcc24d802f13e60cac59c8a61062207646c140e9934e03a403480611396050446f40e981d227cc0db81b50442237a074c0e9059b28140d588df03520882074c02f143211f452980e905e60d7c066842d000e179a120c1bd11be06ec110ca2b028e2f744d3420b945604f617c80b58a6e29a201cc03f05ca019c040402f94a600e446f802f148e02d451c865b14b611ac27182f514ca29840fa81d7097204f44b986730b7616f43248b630b962f24267817f04160fcc2f6413d8072237c0178a47016a28e401f82e500ce039c04040b58072237c09e897314a6039c09e8973006e00e446f802f148e30b42718a5b016a18242d680d101be05f616689ca816b07340eb81d514c224f419880b4827b294c01c88df027a24f40178a4700ce0bac14e413d80ae00e446f802f148e31442d680d117a2294c062c4e314c900e60178a47005204f451c817d14b612845298b5d185a272c4b980c501b600e449e419392e630b4529417d827a28e423b8051005e291c24882dd073218a45308ca514c904f6028802f148e04f452d849102fa2f443398a6512e6313416f8a5282fb00a42dd80d116c60d0c6248d8f05aa24f45f68a60827b00bc1718a46818b07cc0178a47018a363c530817d14b604f4529417d89220b7433580d1068504f601782e9148d03160f980510b5a16d4068858117a206442d18a6509160b5452984c1059631043b6832f06b100e601b81f318a2020c06285ac805f017c01c817d005e237c16c8a53147230ec49e81d501ba04f45ff8a64805f05f416a80390936064c51c803708ee294c01781bf145608842dd8b631846363c6648c35127a29840e68a69066232a458d422189f630844b989cb00c2303c5ca41938072126c02f82f917ba29a44d38c610b5a03440c981bf168d05f601c820102fa0bec46f8a530602088451c82f5187629840f686dd0ffd088601c82fb11be294c18082bb048208840df8a2a85f700e402f8a5305f624f421580dd08e21a345308c1914c90bee0148039187628e423b82fb0afa16b42f785a31b1e2e6461b897314c2073418880b685f7126c06884fb12e60394067403994b60bec24d8a53182600e217dca5b09360b5416d82d711be294c51c802f007200fc0408c4900c216b44b980d109f500e652d893d05f60b5416d82d711be28e40178039065a02043458c4b080a0e4c0b142fb927a126c02f82fb11be0d0c068862312e6039404480cd00d22f644e5434388d62f5a17dc46b09362f5c0688c270ce625ca017c49b01d6039c49e897303aa00bc27d8d831b2216ec1888a3916c60bec3048a5a84430d0c4d382210b5a16d45cd85f7176633441cd837507890d0e1a185fd16da2eca120ca47037e272c23b88a3114a28ac3088665048216ec1d78b4f16c60e741cf8cd1186e117461186ec8d1b10c45d78ca0816f161c07284eb192e02da344c53714551306045832109811a1664483950d2d19d6202836907c232245a28327072a35622f3c2b5056e16be194831d17550f061f08c41085a0f022c7c27316fd156636b894a83bf080c0ef44e58026139214bc26f052d137e2328bc8880f)) (q (ReplayFast.packedGroup 6 0x28142e584ab193e2ed44b9400994a6010c50c803d11be00b452d805100de17e42b9800914560684502840d035a27ca004c03d11be012c523802d14b6123c03785ef173632b41cd800900d60d441e181470a6e269c1ca8a6880df00b452d803d11be009451c802b198a0c44035c03d11be012c5238053004a28e4015805100f2035405a835c80a300b452d804b148e123c01286671471012e17380088087294c0218a05007a237c0128a390056014432185810b4625cc0358641169e012c6ca893d01ca2eea025ca610086281401e88df004a28e401580510c8616040168a5b0c822d3c6628d990c7e2e6c00488a3114a1624532848d00960fb40158053025e32b403c8349068a0d8c06e83d680a300b452d80251472002423484b1091e291c1738a5280870024529804300970b9c5234043807a237c028802d14b612440128a390056010c31f86431b2e03445cd8581139619cc65680791b3e25ca021c02f13e600f446f802d14b6294c65b8a610096037406d893d12e6010c0f183310b0d012e0168a5b007a237c0128a390056294c53584391b3617ec1ba839b078500f600482ff14a50026529802d14b6002446f8025147200f45a78d9906ea29ac21c83c8808f00b452d849100dd00f653586410afe009451c802d14b611a4258848f091a291c53280251472002446f802b189a25cc0268079019a294a004c009140a00f4523804b143200b452d848f004a28e40ce89f3073229840d38a2b0a6e29a45358a530872011c2ff89a6809700240d18a04807b01bc004c00913e6009451c802d14b611a445188a5007a29840d784851432012c5238caf14ca12f452980b712e6031449e81e30af10316234867300be12442df8601058a16ec5a78651068e0d2c0f98031010603643198cc5088618b41f683630262187205bca5301ce090205ac43914d5012e00489f3035e286405a804b12e502d60128a39005a296c234805714a618a4062404b801227cc0d78a19005a296c0128a3908d23134532862900b605f201ec00913e600f40168a5b0922009451c84690962190431f8b4f01a2365449e81af143219cc6128972801300b452d8491004a28e40048b72808f00b452d802514722e2453585b50a9217dc5aa40098012291c0128a39006e00b452d8b4f16c633143048311039a011c31f80d1009629846548a53031a138c5da897300ae04f2025c02d14b6009451c8469006e2d8c0c18609169e3344662802f143212440b98073051e132c18a850714a60d9410a815301de16440708768808f00b452d8491004a302451c4009805e28640128a39006e00b452d8469037228ac00485fd0c062d8c2e0818304a22f0a004c02f143200240778a5280132ecc1cd802d14b600bc50c8025147206e45158491168600b452d8bef0012272a016c04711be012c0168a04808f011c515804b140a02d44f9802f0376286205ac047036a28aa023c04b140a009451c802b1146229407489f3016e02d42dd85bf169e18040a38145134e272c07e8137008e291c5348bb3170611cc20a82a717ca0c141f683770c4d02d60258a0500a2009451c802b016a17bc2fc8b9b0b0601e40a280d50302272c09b8a4717660e6c06540b5816a012c5028051004a28e40158611139605ec301858300f203545d1818181d227cc4b980db036228620bdc04b140a2ff430889cb17662e0c1cd817b14c2306409f870482f710540128a390056228c452846f1b0a0a9c1b18b8081d3012c5028051004a28e401588a3114a11dc05b80e90afe15f45a78b6301a22e6c61b8cd11992060c61a83ed0436087c529817b185a291c5fe8bb3170607241b18415060a176a0bdca6908f607340128a39186e0c446688b9b01a2012c502802f143211dc0b9828f1146229409e8be714c236540e884c9127a03b46748b61148e126c5d9856906c617740a9413d940a29943828c3081d3012c5028051004a28e405b8147134e00ac03c80d514a6009451c847705fa03a40c18c35043229a458d8395192503a62da85f707ba30da05bc025016e28e2066c43901aa0d7a025c025147206ac0d488df1456012c05bc2d9016b291c09b8298809702d44d380251472067c4f984770356237c0d48a2b034a28640bd80cd148e014c215893d009615fc5b180b714a5012e0128a390056168c0a2804a816f009451c819f13e611dc0d28a190356237c0668a4700a610ac49e802b1b1e332453081cd06622fdc05b8a65196225ca066c025147206ac46f802b035228ac0d28a19033e27cc066857f169e2d8c6688d8f199230d41ba8a61039a0ba453440cd804a28e40d588df0056069450c85a3032502d60d588df03520b32016c1bd036e286401789f2804b00940168bdd14b500b6172802c8097272c3128972805b00941cb8a690a6e009401689f30726310a016ca2b004a0e5c5348467009200b40258a050342069c50c88df00520e4c2b68c77062229846c781d70b622d8c325864109a210fc258404b945600bc50c81b911be0144248802d004a01241c9856d18ee012c530402d804a02d4502802f143206e446f82db148e294c1c9802d0ada03fc18e8329078102d60d388df05b603a2025ca53005a0cb418e832901fe24f41e08181148e16b45ec80fd139500b602483930ada0474196832902c900960128a2b005a296c05a80251456) (ReplayFast.packedGroup 6 0x108412840d983420fac06c823704e635c412d81a50f81068602881a10f620f946c4878084cb0c2c041425b840e0a220e8c26f04b635ca0d0c0510f59028602881d10a2602843ad873f0eca104430640a180a2074413285130826109c31c85eb034202820e8c05103a20994209826907d6109c31885990a7a09940e88c8f106d09a6647879c83a3014413282410852323c31c81d10f2109960288781086e1f22120c3eb01b1086e1f483eb0f49085616b8a4883df02f440b41e788fe12da051c42106be028a0d0cd15001a1cf2092c41308221d1a050c75f1a2a1d62028c0510b3e316c136406b8ec21d543a280c315c10146092841f0842167c1ae83c90482086c20580510a5a0ea42ad804a80a3295420f840b168a028403582c7076e0dbc2ae8051035a12cc0f74051883e102c5a280a100d60b1c1db83df1ab2358426181e70a2a01440d082148483167c20f828f04821594205826903a9049609282650b3e1dac2bd8748851f08742b2824084db108410f826107760d84510426989b6301c6ac4267824e19fa132c4210b3e09461ae80cf019625aa124c08d061d09066a1821f84be095c10f4237840e1f1210dc4210435087e12e88308437159467641a1832e06845db823706de13f41db4215896612b2105c50906fd07fe48684010d7a2b2a0f7c2c9032e12b20eac01706e223ba0e8c5eb1a2907260338d36836300440028120835f0c7c1ae41a584be067e66f8d2881bf02b40cf856301bd067e3b9819f034a225a0d6c4e109b600820d2c15310e1068e12a86ee833f20b4103887082f71a2c5dd41638826058a056c0ad1131044608881690a4616a458980150b8e1784277817a8223094c09381690b52169c58985c70baa1784088419d883205e2056c871105a1dcc103888b005e1fb2012c0ad004906560568194800702b4001419b815a159a0c9c0ad0ae10646056856a831f20b45ba888a81bf1dcc3f680df017a02fc4124181989615b432a417d887228ea0bdc26503fd05e61298cf482c710443f240d98536147406c8ae082bf16942d3826d0baa07ba0a9c25f1abd04be12f840881bf033c4ba40ad8df2037c05683eb025d03ee07d859c827b0dbc280404b80960f8425f855281bf02b40a983e50e3e037c34e8153027a057c20f867482bf0f941f387130e4a1bf412f86fd1ae2345414386e304e2333c36141538df204be12f812f0822104c354413d815a1acc1f4853b052a0a4c0a8841317bd04c63028203165d04be14a8293084a1024317826904ce1612088c1fd049102b639780ad0df1039664185631901038628b862a815b02b406fc72901be1aca056c3b901c20a3c07281110ac6097c1fe869702c602b40598ab882231a74088871e8247187c2f440e581ca1cd2088c28f052a0fc408682c11a5103f6131843c81cb039438f40e181c21aca07dc5d9063503be12f80e984ea0a1a072c28f052a14241f78ba119a903861de83bf01ca185407080df882e037c31085ab19ad038614782950e360384395850907de0dea070c0e107960fb41f887070d321bcc5a486810ac615dc35d83190d9903961de80e50832105c38a40e58c36169406f8b850dcd0386147829506fa04140868c890d31037e14a829102520e8206ec381079a0e0a065c0c5018202f43f440c5905202fc3e240b7848a063a05acb3102b102c61fe8554814b25642ac40a38aca295204acc67190a32a4645400b80161892041c00b0a5501be00580a48003002c000406b80160442028c00b0a95012e0058826808f002c26340438016028a01ec00b024500860058460803b002c010401380b62f82005c013089a116c005801d02f2010c37484e7008e00f405486d5142500f600e8b57007a0072023c047003900f6005817900861ba401e4047801605e402186e90e21010e005804309ca1bc2021c00b1a7a1a444b1403d88b6113400984e70aca002c0bc8a63143627d40eb815e803b1a6c009801d001605e42b28a1b13ea057c01e8732803b1bdc00e80138016004a01ec1d503ae343a019c3f90789002e005845b08aa113422f8033007a33fc0218c6d0129010e37b869b04e61c5c37b82010da20a242f08b1316ea1ac201ec7170dee080401e869b07d609cc3d0403d8da2002c38b80330d62102c37b820116ea2c4c2f087e711861b02019c6d10e661c5c37b82010d6200be34f8b70805b020c058400b80161ccc01682750ded00b60058733040200b439686f7003a08442cf870f07e617b436f8c5b19f61c72016c6f700161ccc1f48201051217a42ef8b0f0e2d009607d80550acd00260168a5b004a28e400482dd11be294c16b8a4709c6299416a8047007a28ac01789f3035e286401985bd0c9e14dc5358a69008629840ce8a0503ea13c2021c4390a921592019c02d14b6009451c800905ba237c52982d7148e00bc4f981af1432138c01983b31396037c0ce8a04806700b452d80251472002416e88df05ae291c16a8ba6805f00f4515800905aa009451c802d14b6294c16b8a47008e0b7446f8067053a24f40178a1900e203bc5028bf1134e2e242d680d1184200ca017c02d14b6009451c800905ba237c52982d7148e138c53282d508d200ba01ec02d14b6009451c800905ba237c52982d7148e138c532806705aa11a40dc829d143224f40d989f3005f308c01781d50b62)))) (q (q (q (ReplayFast.packedGroup 6 0x2d1404782110fb61eec12f81df14121314697415188260fa4212825b04ca18c2099c13304cd0086010880e809b04a416640218042006c5a4881d009a1f1208dc42102a10086210802100a2073408d85650c7a30141ba801b06220ab451d8185030e27d208dc11b01c2006a08dc42100a20f0a026c12b0f1d008602684210422007c1cd83c316d2145c6738a170842007c5b4853f04220e6c1e18375078e006c16a8311055a101c26c8a0b08e60a8c2fa86590a1e13dc29280210012127c50881390a6e26f46af80ac809b037c108801f141e02842108311019e0d7c4b182d505fe0b9c17e82f1119e28345088a0b009a123c08d4151803618ac28b83c2827b080c3c241198a2604645bf82710e7504661f5858e82270544093815f02d207cc0f885d28173010401d80f0813b142c29c865d0cbe18643348c0c808f084c13b85e3008e173c11540478a7617842f185d70cd2150a021c007198500060ce8001045a07a2000c19d02ee319c426820f008e00040214047830e3362000c19d02ee00046338b870a9e136c05c8511008e0f0c35c8535183204f2000c84d033a083c0bb81cf0002010e3ec877f0fc203240478b2c800306740bb8187048e145c11d819d041e05dc1238ce70a2e073c4268187020a0464089826b013a010c03d855f0aba156c1b581ad032e071425084b3045232540ee80010b2600642cc881b104219c43c64229909a08a2135c177033a083c5964247833a05dc0c382470a923362123c1cf033a05dc0c380b919b104f60ce820f02ee061c0e2807f079102e60ce8177030e091c09e80b9047504f61e189c9033a138426d8083027a00240d68531138e12cc1e44247824e2172116c20f033908a6123889683bb0da413583b682ef21cc442884502ee1ed40e7cc67033901be436806e833b0674439415d824e095c6c5415984e20a0c2f1814f0216084c2e7859902ba0564114822d079e076c0e781dc84f3097c123419d8fde202c42e8271033a22320bbc3f504f104be0978b7482eb05d40bb85d684170d8c105404b8752012a14dc9e51b010a5e1fe841d0ac61a5c645848109d212f425f801507c20ea422b420596b22ed46a54085840a14f200dc29705e6006c050829b054e0b7c04282cd0ef902161f586351aea18e404287d085bf21243cb812b0f990a6e14d87a8852f006c050821f05be0a9c14b88330f8e0b3613383cd1ae90a5e17482971a2a1f342f0821305990ba63e8860b10910b7e42987df107a2194093841304de108a153c12d02521f3214dc86502561f7a031c25f00c5099e2948b7a840b042c12e870a82c7094c133412382460e92097cb15048503f610f8261137d02b609681290f95007e1028cb88037007c00d82e907ce0284056840f084a18bc31c85cd0bd603f411240ad87ce058c056825f084a18e42f5880704e20a1a056cc6701bd006e17480a1003602b41f3812f081e10943178631162619a466b829a825f09c41f38163025d02b600d82e901420f9c056840f084a18bc5898cd7054d02b61808808803702b400d82e8815b007c050842105be02b2180c163051d03f607e8d16803f0284174830107ce103c212862f1626335c00f878080370f9c20784250c5e2c4c66b801a86031ecc09587ec85f7028406f42f59af22252179c0a105d7108463542e987ce213c6ba87da85cb0f8c3ed42df814e35141e142cd8b9a10f2164c12d0a520e8a163c605100d04ae13983eb08261094204812b0af50876436821c85831eec26687f0854f0a3c3de429b8fe218143dd4195832a1b644be81f512f108fe5078a4f03ea27f20cacaa9151a07cc4c5412b828604aa02dc05b0329081610280d5047d0a66235818283f309340fc429584e61cc20cac49903290a4e12b8d3a851f097c1f48275081109b612f825b87d609cc20440a18142096c42a8413191a2e1212dc25b0142104c1f384270c5e2c4c66d881284b702841f38ae10186104c213862f1626336c42b40a18fc602843e2401b80361fc2050c25b00a2028212dc26d051e096c3dd428f84da0a3c148c4110fd10a3e1f384270c7217ac68a815304021f3c00687810cee1f22136c81d04da218c3e88289991a2dd2136c3e704d2109c3178b130fb62dd443442698822104c3e9401b84ea006a132c24b18c9096e101815284a3080c3f3424384e219ea098c2750261081640e82050ff90286210835d0422028465c8a0e814310841ae82110142283c11fcbdb04121fca05bc499016d085648b89e1028226e20f7c2430e11079e624848d03ea32d20e3c5311605068623c8d12828b071c0f381c0824b036c4b340d9828a22c206bc4451835030618280c3047d01ae10a8a5c80a301ac3b3805100d6033c060897480a301ac02887668143033c060896a80a3108420f8565014201441b4851719ce100c31584db07760d841f0830f064e001c007808d01ad0146210856500d602841cd8051062218ac28a80cf0182036400483c912d60b5417f82e705e20bf4455896912ce25b40298497023700ac08d405180d60144214862f0c622c4c2cc81250e1a20643c486a5102904963ea877b0d4a1f42060c0c103de1f4a060c0bf01821efa051c3db067101ae02880a30a2610a43178639162617ac0358125170a003439c40b9978e02e206cc55704c9028e06c80a1034203841dd80a28343) (ReplayFast.packedGroup 6 0x178c2628503011e166404d8b2503d604140ec82391435029e0e7802104a60454074813302f2029c6728d39043905e608a80e903be04cc01082750002073c2c68d1702f208742f183cb0d0e19a41208546845b0d541c9833c826b142c09a422b87fa0002114c4951815043e00d810b021d07e63d38861033e21e20f4c433075502161fa808483c71eb40f0c273050617842f18b130b3234a43f5882b16ea22220d7c487016106760a5887a824714845fa8014812b1e8c0b387b28097219c02580e9012a220c411825f0fc6335c0ce85a704c6175421e8854812b08a41dc88551102012c07482290b1a08b441181110fc5012e114804b04e6025444083b90246220a04ac04b04e61f8c0ae88548097035411487ab0292097c44183b9110234e41148c6d07fe1074443822d18f602540258560824734143f1400d83be13543f583b9077e1fb43f487dd082a0af43e78119001a14a4091416781aa05220a5c0d5029207440a587eb0f0204640fc414b81aa05540a4c0e9029200040ef867d03d105261cd80e909ba04e408c82530a5205243c0814b18b6006c13089d719f21a143f8851b0a1627520a5c52904a60e6c3f587f904b61fc20a4c52904a6335c5898c710bc2098c68b410f8036043c3d84133800207a2074c74901d21d9c12c826f02661dc408782670eae1d8c33f818904260f4c089413382661dcc1dc81ae826703a466b85a70baa17143b140e984d2140c00d81af02661d041ff876704be099c07487770ac6322c28b85110eae1dc43b1872104ca1dcc2d38b130b2a17840a4814b04860414039875302ce07840f181ad093a1ae2074c27501d2108c11585e2826704cc133c1270ec504ce0998767035e07e4133413384d2140c00d87730ec6095c294872102661dc41e687670a2e15143bb42698ece06bc13582690eed09ae1fe8c7284d306bc13a825f1a0a34e43b9826787721dc2132cb8508321dba12dcc8306ae0f120fcc2730ba10626093818903f217841e98d4c84a335e4402424d851a22fc0a38992848f0b043f1422b879631ba0fec25f004105460008564814302ac19e8c43014103762a8850301ba21a4437886710e20d8c20a81510c320b24427415187da184c594815103f903762a885030aa613141de886910de219c43083ed053e0c5c30386170f3203740fec7a3020a315200dc7c9045620e40fe801b108607f43c981d184e6341200dc79303a20ee4420811f1a81000600d80008483006c629411580360452116c01b16a508a600d8884843b006c44941fd803621141ff841d0452158c64581fd10862d143428327043904461298127040e02f408841fd8036211441c883504a6203c66b85a90b4e2c4c2e385d50bc2090c3fb8c6d0eba081c05e81fd087908a61148838845720e4114801b0ac62112114c8470452210469c8255106908a600d8845108e09d468283b91085086e18183bf188d08464708141135100ce1e3841d006610ea105c417025219b432985330cfd082600d87b4807b006c00083fd0ac6154c2a884db192600f45f1801483e3006c26b41dd83ba1f0a0f5c01b101507a600d889a808f09ec14285f307a2011a0efc01b0fdd07765cf815283a3006c42241cf803621720d7c01b0ee906761038cf112c9013600d882e804321cc00dc01b009a1f24026801b00420a2441f419784121eea00fc0ff0241006e0e8819703a21f6c00f801b04d219bc0828d870449007e0e8801f032f065c3bd826919b9065e2098cdd0f45007e00d859f04ba086400f821104c228220c4c24d04de0a0a0bbc44505a505a65d38b5b02bf01b4078415387de082a0a8c3f11a4504f617885e6814b02944f541358a1a2252096c4cd10e904ae55f81d71535046e1c28332809b08640264119825a04a43e740e187b60cfa06cc14301b102b60c48d1880a32784563814313710136028804d023604d405680e107c604ac35a40e181c2353c3c081190fe104d6056821b05c9046e02680510736046a056c59f0035018e6aa8cd6809b0544028802100c60e6c09c804d042202b41ba80d5081e0e6c210801b07c604a466b8311079a169c1e38b4b05aa0ab403f83a1138222fc0298134815b0e6c602404d873604e41f1812907d626f409e804d0f29018e0a88021084201441cd813900c6006c05683c706a62712031c39b0272018c10889bd015b103c09680ad04da1de20a8c05107360baa08cc2750c6218e40f58c6481c30fa41f58782818703cc63180f6814302ac0f6405180420284028815f01c20464209815307d62b840618151111d054e14787b68233008443a83e902310386050802100a2057c0a9812b0f5a038406184530f5503863d68b7501862c4c57085e107ca09443d880e10f09054e050802100a2057c3d183eb023102863f6805102be02843ed87810fe21f3c00685e90bbe0a4438c40a1804201440af80a102a603843ed87eb0cf21e020a9c06302a61f6a0afcb490035046657080c310d1018e3ed82030f75014601080df00a2007c108842105f62da420f806302d2057c08c87b10ee20904437411982be104c06f8051003e05dc08c876682ef0f946b341698842339c51381af141d057e06f8051003e1fac3ed81a50f01018e06f8051003e316c0af841300c60f943b8886f0632200a031c4131ace018c3b3415f8842037c028801f16d2)) (q (ReplayFast.packedGroup 6 0x1de0dd820480eb000c1aa80c2801b03941ff88c3000621c440388991692012c27584cd1426080c41640038126021406e800d00ea026410087b30006027400d80d910b5000e1078093013205d4042825f0402003403a87ed0506178c2cc85e116261ecc06e8375113201dc59b8b79020e0424048888b083205b45c2800302dd03761078075001a201a04cc09304be0804049828b0bc619a412c8021010a316c03a800d041e226400d82c71646054c0254085801a01d4438809900ea0034448808500ea003410780210402097c67d80dd01ca202206ec075001a080413882830bc22c4c0c7408581ba097c04240dd801a01d43cf800d041e01d43fd886b04fa1f5c0ae884a813301d400687ec812701d40068870810b01d400682011122067c04a407580420ef41dc807506aa03b421c843316ae0214025820f0042080407d8099060a03740494075810a008403a8b490772083c10081010133026407d41018fb61ff443787a30202213a07dc1e310d102660f087850f0204bc3c74075810a28840dc8075144200840dd83bd02ad024e10787fd10de1e8c0c980a30132043407d4075809600841de83b90562120c0858c43187e08640c0844508c60acc0118c4b16ca083c4cf89eb029601d40a081830b5a2d8c32081670442255c0498af282cf053c049892d07662542049c17103b61e1404981070335052e24988d6821700841de83b90302043c61f899e820309f40ae408584ae097c427406383122b92006c1010fb6040404280630fe200343c0410180c6083c100810104be05d422c4101810a21d408089cf003604a420b8cd70cc216940828669163a140c11c410180c6042a042c1010252018c1cd80210ac610742c5814b170e0212080c1010fb5052e12d80208203018c080810b87360252080c20104be083c031817508b206943f5809d041e018c0ba820104be11640d287eb07360404010856313520efc2b183fd0d290406085801a813b145c0804063804203940a5825d0402059c0ee80630252105c43a809d0a5208920a5c14b003507760b3814b041e08040ee87f504be134c66b41dd82ce083c100825d0ffa09bc22c416782aa059c3ed4153898a02a4116866e82970084072802118b6054c3f58c55020a052c10787b903ba21d20a9c247004231540828c5b04f2096443a886f0a12054c1f7854084b30394010424780422d24107825901ca091a12cc02118aa04145a4827901ca064a12acae71226062456a412382460082129c5630041093e2e48b8e849b238451d824383122922120c91d15de062456d421793d635b401b89008413067446b41d3888e0abc1874193841e04b63fe812d0095029e17080a705a105d613982710f09055e10488d6829f2b8c6b189dc80ab312c24980f6804b2fe45ce400380aa055c14385e30bc2053c29d8d9d052a05d42368505004a064c0018647042e0d9c2eb856f0976074c18984d0808f142c0234231861a030a115caa1154a062447d4229947a28c40ac8a4a843b245c0c48aea84272b5c5748189122907fe04581fe8413292c0178a30840f081c46988d902b22352103c2071466062451f4207833a00bc51741ff86420c3a0fcc351004107c61de802083d710e401041e9974e168407a40b584e602d20f2c28104fe1e12072c00101ca0a5a0efc41d004101e616a8078839f0b5415441af85aa0b120d6c2d5058500be16e802e83470a84017407580ea00ba0cec2db005d062616c802e82b30b5c017411d857e00ba050c20f0141015e02b8228820309ac01040ff826a155206cc25302b101de3d98b251131010e03b802e807b0fec01040018002068c1ab803d00860b3c2228451174e083c075822b08720ee42a88b2d0a3d010e00081a306aa00f41ab804306ae03ac0ce843900d502e603e807b0039010e01f8188807b010c01e800103460d54115820f087210b42a9855109b606b41f0838d171604041b980ff01b1010e01e800103460d54636822b041e106c21c83b90aa6136c0ea81ad03d20364021811c807b0004115803d18e5010e1078043017100f600081a306aa08ac1078439085a154c26d81ad007a0f820d6c327061e0234078403d8002068c21c822b0aa6083c1ab838709fe00f40d68231078a0ea424e86828347320c000419d841e06dc0f2415b802e0044069408580960254042801a81f70fd407d815a8313195c0d782b4826b0ff4010406b805e01ac51d4113857a00ba060c30303fe00ba051c29f005f00bc4304083870a028a017c7dd022603a4010802f10a2095443b881f010607e463687dd025e1ffa017c02f010600842b18b87103e006c3ee818910a100be041887d103e1f740178876810700841008083103e21f410182750ffe31b409a87a6810705e4100802106aa207c0258877040610743ff81a30ac60ff42a988510fba138426d80c10106067443d8b870c16006a0d1c02118da1e9c139887d026b04d40c381a310a105e66418020826b21f459b883a82670ee4010411587520f1206cc28d01b20932089c0d5022600842b1887d04be34e433e88790772037a089c1f1103e044442840a787720aca04dccfd0525013609a801a8043013401081df013609bc0e7824f04260624103811301d214ec099409b803604540748133004209d40e782530002029c10483f70aca345c6ce82951ad2) (ReplayFast.packedGroup 6 0x203200ec011096a11140a2800306be10e42228011096a0514001835f06b60fec23f847d08f211ec00e8bb5013a02140158903121623fc47688f7006e30d42d680d10c2233cc464401d888a004425a814500060d7c23f847d08f6007403b4085810a248a03bc02b115e23dc2e48076803b111400884b5028a000c1af85210121004e23e84b50026007405180d506be281c03880348147007400981ab140d004e25a80d506be10e4009409d811a02241a0408595be0624578407791fe2484491890311da015c031c0370a4d004e0098063037a286a031c4b501aa0d7c048847d01aa0d7c290803591c200ae121817c8027063400984b501aa0074008847f0402070414d8974803b12d4066401383e60312008c479037e02d403b80350022036c46d401180ee02d400981f30021004e23c803503522802008c47b08f200d452f806308c612d423d847908fe06fc00e80351872027405a8077014600ac00882ab0bde034427d84990109004625a84790022007403180351ade30e42228b59088e0dd41bc8013132e33dc1e4876d03fe2d5a009c06306f20dd423184b508f611e423f81bf003a00d461c809d088a2d640518013014a26ac2908cf714c209143aa8b491021004e2d680d100260212052c02b08c60a92051c8e7118e246c01b852114c2004c2dd8b4f16c60a94155403580ee018c00e80b5035206fc23f80351196233422e863b014500d6008847f006a07ac4fa4035816a018c015845d0b5a16d406885f700ee018c00e8011016a06a40518a07087200d2051c445089213ec24c85b7001101de0088077003902162908a6080ef30b40df88ab00c600ac008801d185a02d423f847912be25bc22e85b50bee00d421c897480c7018c0df847d1206004400e8c2d016a11f40928085016a06a423f847d150a29c40eb85b900ed021623e847915b5007600e806383d6004200ec01d037e11f4481847908fa007456d801d08fe11f4538847d016a004400e80630052363c2d680d1194201de2e48adc80c706a40f58a84803b007425a8189002207ac524401d837e11fc00e88e5016a11e4483845d0b6a17dc01b8011006a10e44854035802212d42318034803b004405a81a9037e11fc23c84b508c6007403188e311e600dc22e85b50bee00d40df81a9002210e447b403587920dd41af8077055500762f785ad006a004405a81bf08fe11e425a844708c60274042803708ba060c61182ab043222a41ba81b1023e170c02081ff078a0f241ff801d085a21b2042c1bf004210e4476406388fe06fc05a805f01a22f442e488e9006e004405a81bf08f212d423185c9123211742da85f7013a0aac1ba83c90872248201ac0b5035206fc23f847908f612d4051803500c6021447a891b1b1e24242d680d117a2172448f40a3916e22d445988bb00be00dc6c785ad01a22f442e488bc80c7028c1bc8011016a06fc23f8479096a2394483822703ae018c0c240a386f200d405a81a9037e11fc231809d055617bc2fc80d10ae63184471805f17a217244744063862201dc1ad4011816a06a40df847f08fa11e425a89eb042e004404a8d8f0b5a03440314011802206fc23e8137014624044d7814113b1028e15d801108f212d422280a3014a053c0a089b2814b06a409b80a3002211fc0df847d042e27ac05a847b096a118c6c781d70b6a17dc04e82ab06ea0f141d880b706f2029205bc9ad132a02dc4db40a3802211fc0df89eb016a11e423d890f122622e40eb822706f2061404ec09d00410046008847f13d602d40df847d042e12d423c80951b1e16b406880a2812b025456840a3816a06a40df847d096a018e05184b508fa02d40d480b11942172403140b195060624543406380c62b4a051c0a31201004625a80c308fe06fc23e89eb016a06ec23c84b5088a02c419e8bb51ade2d640108011020a0ee467b86bf0152293462b81d70e9e1d0c3a6874b0832058a058c4b50161030e1c783c9086a295205ac1bb141e12d405a843902a20d7a05ac4b5016a172429086831add02d60dd81bf08fa12d40108439045502960a089de813b01dc18881a9037606fc23f84b506b627ac04e81cd199216b406880a5016a028c058c447088a02c205ac447088a23e40c48aa3016335bc5ac8d8d1881029625a81bf037601dc04e81a106220d6c22283ff0d162d6406184b5062201dc1ad81bf088a06ec0d0868b16b211fc4f581cd199216b406881a901471724051890511e2307448840a38312018c6508a86813b11fc188835b13d6028c23c847b088a0274058831106b6028c25380a5016a075c061c8f903122a8a05ac311094e0d6c40082510772037c0898043120902965da8b5919d21ada04ecaa7121e02546b78bb516b20ee44c48ce901b602943a84099888a081204acae30312243a049c8d7031228f203bc07708f611f425a81bf0346028c049825508fe27ac010824b08f211142248463016202641dc852f04c2084c10c8c5b09f2060c04a85b30cb2143c04e88710a52213a04ecd9d062a032204cc86f105600840dd824b08fe11ec44a804d0262200c63681a104761ec404781050169024e0108311087217240df847d08f212d4120802108f211ec2a6847f083a158466c8cf907720bd2048c5c900290216539818911d501de18884b50042111c222807716c20b2c007830f0ed9))) (q (q (ReplayFast.packedGroup 6 0x5e405280a3000a13b40264059933e051c510404984c2087c5124045808a2f2c6ab808317d500de0668093005202141c28beb179500c605a80c9187e0e4c196831d07c201240b28d5c805b18ec630402180ce00fc010400f819a00ca003c36d17d500160168077006e00c40038031005a00dc00284930006016403b8b3903da1b8400787ba800b01dc00180f1000a00dc018802d1672016c0cc81c4805b0014018824f000a01640188077006e012c0f5802d0249016e018824f00090166002803700022f8a016c07700620272003cc3f02c10016016800500ee000c02c8007007e034c078405980ee000c016803700622ce432b81ed0dc21eec0018037006200b459c80770cae07b437082b300b6003e3fe81751a0a04cc4034005806200dc00282b3018a003c15a81d3023900b601680eb00620164037c1eb00d5016603b8031012900b601b804b00ee00c4001844f016a03240f58123025600b40388169074e0f8412481ef18b228ea016c0b5006e000401880c9024603ac0258077015a00c400180d5040e00b4073812f02b201bc4b38a0b126628dc0fb8059018e13ca097c935062a28ba037c15900de259a095c077000600c40998169006e02d4064812303d60004075804b024b02b452481591475048e227844505620ad41c2800711dd03ae097849f03d6005203bc0c9016a00c403b81ff089e07ac02b812501d600c452e812b11c101de091803103d601da091c12501d600c40f582071882048a097c03100ad04ae0178a3a824b00dc01882ef1896111c06281ff023b03245d54033814604cc019401f872a301c276811f0b8604d464580cd192e0c3c00f402185c6008208dc36d0789043e2dd85bd16c6172c664820d14150136026810f1369044e2508056814f00f459d4021814e0082048c091004104465a88020801b0034010407580ea0082085c33b0041042663e8020820f044401041018436008207dc17d0041005600a802081db1a1401040e58d2e008206ec58b0041036e636802081b32f0401040d788360082066c42f004103262168020818b0fe401040c38876008205bc435004102d62198020800332a400080d6802731742f880128163046c63b40ad94ae24e418a8a32803f0f841c4801e814b315401040a3877e008204ec4a5012b2d64001806702bd024e6ab8085800601f4042401180222cfa042c04501ed01de0088b3f049e1582037c34d146e056452c406d824e351a031c26f0b2a1794142405f80da030202dcb570041015e00884b6806f0d54010403186ae0082016ca3514ae0564520402b866a01ba014c00301ed004e01480788023004c23e84b5002201c40d5801d812628c2008c01d08fe004c4f5801108fa11e423d84b5088a00ac55f8ad115f62a2c01b8c350b5a034401682cf176a243c4c48be90062155c530402d8022004c23c802b157e11ec57d847f13d611f45688037186a16b40688a8b096a025457181bd00be028c5e8807680571724031847f002627ac008847d08f612d4222846300560b3c5da8c39042e00b402b80311302262c1ea895c80af29fc5478521013900c602b891115822fa42908afe805b16ec5b18183005a2b0c53f8ac11302274c25c81fb00b61484562402d84462942015c47f13d6004423e847908f612d401585bb16c600b40de8031153d00ae008847d096a028c0de80a5010a00aa052c0b111e10216052890515ca2fa424a8213184202144ed40a580be18445dc821319f20ed4462818913b1028e54d8a7b1546017c3088bb913a22ab4042c3b519f1018e23f801313d6004423e847908f612d4222846304020704167808501aa1724031829b0329018e10081d700c616b406880a314fe2ff455d40a381aa08040eb80630b62192c2d6864d01a2028c5fe8acb15ce2b94111805718022f244c2801b12a20c44634823c814703545478a87151a088c2798979003602b46c0409d8a662a42042c46308f611e423e8011002611fc4f5820103ae018c2d885cb0b9208fc1064063806205fc6bd8ab6803b11fc00989eb002211e425a8445003a0354001806303820b3c57e8a93155e2bac0eb805f17fe172458040778b922be2031c01308fa12d4031401d802611f425a801d00c706ac0388035843a2b6200ec01300220072018c037199204ac61a8aab03ae2bea016c9eb042e095461a802b956e2aec0c488fc803b11fc4f5847d08f6118c56c8a931aee00dc0c185ad01a2172458080cf00ae2632009c01d002603a200ec01d0872054200ec01d01ce00d422284b5059e06ac0de801108fe11f401581fd153a2ae40428abc8057007400881bd01d606840738035088a12d416781ab002611fc23e847908f6118c1aa8063005601dc01889e3129e25fc18a81db005900c6042809d14da25144bb849b062a07640188d82813b088c0eb817f009620042d68315023a03444a484fb125102165408a6f0896260a03bc04b062a2552015c3550a9a03ac5508acd0056075c0ec8940805720040898807077200ac128406380962b7c18a8947124e254c4a6844b128500d623c847b004200d421c8b0a806b11e40088021006a10e4564403588f200740de81ab004210e401a8a97156607d42e48b08806b12d423c847d08fe00740d58445059e2a5c56d8aef14f2018c5fe401d804210e400e84b500e211f401a402b8a12) (ReplayFast.packedGroup 6 0xc00c8008800f00043c0800580021f6c002867900021faa002c133010604e4003801512b5000e3ed80018002001400180a310dd000e000800d000600aa002c00d0022003c20c825f0049000600580050052002c008800f000200ca005c00d02aa008c01681f9003e0074025800b127d00b6008800f12d60304006815500960074005893680470014008800f11c200044ba401f8022003c4ba400d803e07c4008800d0f1e2dd42d38595000a01b426e401f802e0034008801f1626178401182530f4603bc3db4023802204a400789cd027e25d2006c02d001a0044018801f162617840948139139a13743908022806707ac4b54031805a003409c812918b603f2016c02d0022003c0f8800512d6000446b402d83d600b2011c86f0b36008a016c011001e25d40ad81f10f5e00b2014c1eb11ad008e1298894802321a400886ab111219f409980168023223c00888691052094c0118224802300a43c580070022094c4ba402f800a0532015c1f1002d00a60148017026621a433c8888805307444344027855a0362002c04300090006000829a8047041c0024021832e001200fc16b00090076000817a803308dc00240178002037a00ac0cb0009004e43f8004802302f4002400f817e0012005c09700090026072825304be00046458b45191234fc0598a9c800f00040674005800203a2001c10d07e2082a000c00900e6000400182e1000d000e001800501ea03dc044800b00be034a005c00105da001e0038009801201fc0004009800a235a003c0070002001400180730016028c07b8009005600040f881a9036a0014039800301ee03d44fe849b02e601a404780bb00a6000406a8d6d00f215fc2be80d1173604ec5fe81af035a03e420a81910612072c043860f069e13bc11f4009801200144e2400b801200144e28073000a000c07a80f700160162004c00500ba001400480231ada009c039800103e2028c0008005133e08bc014400980e6001400180f70282001c002899f011e000405181f100a6035403c857f16c62d3c00280410012007c08f8121098a0ae4669800d01f2227c4508a3113d60e7c1ce8477002605c40e783ed03220c1c1eb40098002001410c8233045e27ac14c818308ee11d457a82f715a9001e0028a3c8003004401880b70002003c002800303d20e9c1f08007017202340104007800a000c0188001040a113c0f480b7001e005c0ea8007015601d2003c0110006001400081e9040a11141d3807b00e2364c5af807d000e070c0c58103046a28840088001179a0014004853314a1001e01880b70006001400081e9001e081422781d5074e092c6c9810301660414003844502f2139a003cb49002201ec0008c1500e2000c0028073000e0cf407f80e3002a00642cb881c8023001c00281570002000c0028c3301e900060008007000a0072000c0010022015c251824f000e001400180d5036e016c4fe823f147a27ac5fe81d7021d00060088057005e00040028a4c805f001c00280c30022093c02b84a3000e001400180ad01c6006402788288043022c0794011800a08a4003c02f006604cc0038011004201ba019c007000a000c02a4007801e0014042802f000e029405880e1013e02e2003c03d000e02a40b24007801e00140018333000e310c0508a4d17d61b7440187fd0cf21e12003c00f014e00bc05c8007000600140ad80f2805f001401780110129003e06b800f078900be0028003009a00140018099009100460028093000a00440428bca8023003c1c280a700ae00bc002804500220014001803701e601ec069402f86660002016c01114aa00b401789cd006606e40d981a700d6138c033829d14ba281c50d89f514ce079c49f403380222954018802d005e00cc01d81c900d500ce4e68a2d028626a2018c00514a900b6017802d0066035c09980dd092500b601a802f006200fc01c80811b02019402881b9037e01dc0168061187d01de017803f17aa0202016c07714ea26c4544898715e22bb40168aa480ef01dc4c689b915262c0c4f58aaf005b00b43394077960e263c54a8a7713762ac4630849b1851014603b803100a101de61f803100c300f40848662806b00bc0d9802f036e00c417c8d35158d00c6017803f007200c404e8bcb00dd00c6017803f00620c7405a80c90b5e04541f040318192024409e402f806a00c40178a5d02260932017c03511c200bc07d4031806208444e64035806a12bc03b8061122e00bc56c8521160a14c46668b0280c300d425780770952245c0178ad9160a071c2228451072214641e282b1026a04441918c40806b2bdc01a8bdd042900d6089803480bf018402f406f80de04e404189c480df0f140378005019216bc1ad406f80de08a2019c0330789030e0018231021500560f2878710e90046008824f0029030601e81df018502b600e811302ad003600680de814b0dc408d409d8266124a019c005006500ae01581f1027100ae00283c5076603040158c4a812b28f41048a4a8107046442d81270fd900ae192800301ae03d4034802a80ef2bdc575819d122d016e0028003141d013609981e8801f00140074049800a021415b401f80fe007a014c003000a03d4014811f01b602a4643818b02ee040200fc00500520134051811f0152036c0f8800d02aa012406a8149003e03fc096404d800a)) (q (ReplayFast.packedGroup 2 0x1c02587f1000a1e0412f80030036002401087bb008e1372004c00104be02bc5d481050032018c591802f098a009a003c0010fe2097c1f980070036142c00c85f2800f000400287810fe2004c3dd8003022e13742cd85e5026615d400b81870135000e00080030fd600143f887db0b1a1372001c001000e) (ReplayFast.packedGroup 0 0x87db000200143c0800701da000a003c001000a1e040018c5b0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17477 : (runProg 6 (evenMask 217) (s17477,get4 s17477 0) p17477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h56 h60 h64 h76 h80 h84 h94 h95 h103 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u93 Z1583 93) 95) 127)
  have u91 := (R u127 (R u95 (R u93 Z1592 93) 95) 127)
  have u87 := (R u127 (R u95 (R u93 Z1594 93) 95) 127)
  have u79 := (R u127 (R u95 (R u93 Z1595 93) 95) 127)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s17477 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1201,(R (R Z7418 u16 16) u80 80),Z1201,Z1201⟩,(R u109 Z2360 109),Z3649⟩,⟨⟨(R Z189 u76 76),(R (R Z5798 u56 56) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u29 Z1510 29),(R Z7587 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2553 113),Z4027⟩,⟨⟨(R u65 Z447 65),(R Z6840 u40 40),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1863,(R (R Z7814 u40 40) u64 64),Z1863,Z1863⟩,(R (R Z2942 u89 89) u125 125),(R (R Z4576 u56 56) u120 120)⟩,⟨⟨(R Z906 u20 20),(R Z7120 u40 40),(R Z906 u20 20),(R Z906 u20 20)⟩,(R Z2160 u44 44),Z3357,(R (R (R Z5069 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5554 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1321,(R (R (R Z7436 u16 16) u40 40) u80 80),Z1321,Z1321⟩,Z2435,Z3724⟩,⟨⟨Z281,(R (R (R Z6319 u16 16) u40 40) u80 80),Z281,Z281⟩,⟨Z1725,(R Z7651 u64 64),Z1725,Z1725⟩,(R u113 Z2604 113),(R Z4194 u79 79)⟩,⟨⟨(R Z509 u76 76),(R Z6880 u64 64),(R Z509 u76 76),(R Z509 u76 76)⟩,Z1954,(R Z2998 u124 124),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨(R u84 Z1020 84),(R (R Z7196 u16 16) u80 80),(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R Z2211 u44 44),Z3458,(R Z5143 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5634 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1368,(R (R Z7456 u16 16) u80 80),Z1368,Z1368⟩,(R u49 Z2497 49),Z3794⟩,⟨⟨Z310,Z6766,Z310,Z310⟩,⟨Z1783,(R Z7708 u40 40),Z1783,Z1783⟩,(R u113 Z2719 113),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R u12 Z567 12),Z6949,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1975,(R Z3179 u64 64),(R (R Z4764 u56 56) u120 120)⟩,⟨⟨(R u84 Z1036 84),(R (R Z7297 u16 16) u80 80),(R u84 Z1036 84),(R u84 Z1036 84)⟩,(R u108 (R Z2290 u76 76) 108),Z3506,(R (R Z5228 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5713 u56 56) u96 96) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R (R Z1462 u76 76) u91 91) u96 96) u124 124),(R (R Z7481 u16 16) u80 80),(R (R (R (R Z1462 u76 76) u91 91) u96 96) u124 124),(R (R (R (R Z1462 u76 76) u91 91) u96 96) u124 124)⟩,(R u113 Z2521 113),Z3860⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u108 Z1846 108),(R Z7770 u40 40),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2778,Z4462⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R (R Z7069 u16 16) u80 80),(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,(R Z2082 u120 120),(R u127 (R Z3258 u125 125) 127),(R (R Z4841 u91 91) u103 103)⟩,⟨⟨Z1137,(R (R Z7376 u40 40) u64 64),Z1137,Z1137⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3614,(R Z5280 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5497,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1215,(R (R Z7423 u16 16) u80 80),Z1215,Z1215⟩,(R u109 Z2364 109),Z3675⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z7604 u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,(R u113 Z2558 113),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨(R u12 Z470 12),Z6853,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u45 Z1886 45),(R Z7845 u64 64),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u60 Z2958 60),Z4600⟩,⟨⟨(R u84 Z923 84),(R Z7147 u40 40),(R u84 Z923 84),(R u84 Z923 84)⟩,(R u108 Z2166 108),Z3382,(R (R Z5104 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5562 u56 56) u87 87) u103 103) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1328,(R (R Z7441 u16 16) u80 80),Z1328,Z1328⟩,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z3738⟩,⟨⟨Z288,Z6726,Z288,Z288⟩,⟨Z1736,(R Z7663 u40 40),Z1736,Z1736⟩,(R u113 Z2615 113),(R (R Z4223 u79 79) u103 103)⟩,⟨⟨(R u12 Z519 12),(R Z6900 u64 64),(R u12 Z519 12),(R u12 Z519 12)⟩,Z1961,(R u60 Z3009 60),(R (R Z4679 u56 56) u120 120)⟩,⟨⟨(R u84 Z1024 84),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R u108 Z2218 108),Z3464,Z5159⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5654 u91 91) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1383 u31 31),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u113 Z2508 113),Z3811⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z6778 u64 64),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1811,(R Z7726 u64 64),Z1811,Z1811⟩,Z2744,(R Z4386 u87 87)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z6970 u64 64),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,Z1994,Z3195,(R (R (R Z4780 u56 56) u79 79) u120 120)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7304 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R u108 (R Z2294 u76 76) 108) u124 124),Z3545,(R (R (R Z5243 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z5728 u56 56) u96 96) u103 103) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1472 29),(R (R Z7486 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2525 49),Z3874⟩,⟨⟨Z389,Z6802,Z389,Z389⟩,⟨Z1850,(R Z7774 u40 40),Z1850,Z1850⟩,(R Z2783 u120 120),(R Z4492 u91 91)⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R (R Z7073 u16 16) u80 80),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,(R u109 Z2110 109),Z3318,(R (R Z4864 u56 56) u120 120)⟩,⟨⟨(R (R Z1145 u85 85) u94 94),(R (R Z7402 u16 16) u80 80),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,(R u45 Z2332 45),Z3618,(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5523 u87 87) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R Z7428 u16 16) u80 80),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,(R u45 Z2384 45),Z3703⟩,⟨⟨Z255,(R (R Z5839 u56 56) u120 120),Z255,Z255⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7610 u40 40),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2579 49),Z4138⟩,⟨⟨Z491,(R Z6859 u40 40),Z491,Z491⟩,Z1924,Z2979,(R (R Z4608 u56 56) u120 120)⟩,⟨⟨(R Z959 u20 20),(R Z7169 u64 64),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u108 Z2176 108),Z3399,(R Z5119 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5587 u91 91) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1348,(R (R (R Z7445 u16 16) u40 40) u80 80),Z1348,Z1348⟩,Z2469,Z3759⟩,⟨⟨Z294,(R (R Z6749 u16 16) u80 80),Z294,Z294⟩,⟨Z1759,(R Z7677 u64 64),Z1759,Z1759⟩,(R (R Z2651 u20 20) u56 56),(R (R (R Z4238 u56 56) u79 79) u120 120)⟩,⟨⟨Z525,(R (R Z6934 u16 16) u80 80),Z525,Z525⟩,Z1966,(R u60 Z3054 60),(R (R Z4696 u56 56) u120 120)⟩,⟨⟨(R u84 Z1028 84),(R Z7264 u64 64),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u108 Z2223 108),Z3491,(R (R Z5174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5668 u56 56) u91 91) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u60 Z1417 60),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2512 113),Z3823⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),(R (R Z6782 u16 16) u80 80),(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,⟨Z1815,(R Z7743 u40 40),Z1815,Z1815⟩,(R Z2757 u56 56),(R (R (R Z4406 u56 56) u87 87) u120 120)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z7001 u40 40),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z2067,(R (R Z3207 u94 94) u125 125),Z4806⟩,⟨⟨Z1102,(R Z7335 u40 40),Z1102,Z1102⟩,(R u45 Z2301 45),Z3572,(R (R Z5259 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5739 u56 56) u96 96) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1502 29),(R Z7530 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2529 49),Z3879⟩,⟨⟨(R Z400 u80 80),(R Z6810 u40 40),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u108 Z1855 108),(R Z7795 u64 64),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R Z2809 u56 56) u63 63),(R Z4528 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7078 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2122 109),Z3325,(R (R Z4885 u56 56) u120 120)⟩,⟨⟨Z1151,(R (R Z7407 u16 16) u80 80),Z1151,Z1151⟩,(R u45 Z2336 45),Z3633,(R (R (R Z5308 u56 56) u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5535 u87 87) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1307,(R (R Z7432 u16 16) u80 80),Z1307,Z1307⟩,(R u45 Z2397 45),Z3716⟩,⟨⟨Z267,(R (R Z5858 u56 56) u120 120),Z267,Z267⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7629 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2590 49),Z4167⟩,⟨⟨Z505,Z6874,Z505,Z505⟩,(R Z1948 u40 40),(R Z2993 u124 124),(R (R (R Z4636 u56 56) u103 103) u120 120)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z7188 u16 16) u80 80),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,Z2187,Z3452,(R Z5133 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5604 u56 56) u96 96) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1356 u89 89) u94 94),(R (R Z7451 u16 16) u80 80),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,(R u108 Z2478 108),Z3764⟩,⟨⟨Z299,(R Z6756 u40 40),Z299,Z299⟩,⟨Z1763,(R Z7696 u64 64),Z1763,Z1763⟩,(R u49 Z2682 49),Z4336⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R (R Z6940 u16 16) u80 80),(R (R (R Z561 u76 76) u79 79) u91 91),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,Z1971,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z4751 u79 79)⟩,⟨⟨(R u84 Z1032 84),(R (R Z7271 u40 40) u64 64),(R u84 Z1032 84),(R u84 Z1032 84)⟩,(R u108 Z2269 108),Z3498,(R (R Z5211 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5689 u56 56) u91 91) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u12 Z1425 12),(R (R Z7475 u16 16) u80 80),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u113 Z2516 113),Z3847⟩,⟨⟨Z356,(R (R Z6787 u16 16) u80 80),Z356,Z356⟩,⟨Z1822,(R (R Z7747 u40 40) u64 64),Z1822,Z1822⟩,Z2768,Z4442⟩,⟨⟨(R Z692 u16 16),(R Z7011 u40 40),(R Z692 u16 16),(R Z692 u16 16)⟩,(R (R Z2077 u103 103) u120 120),(R u127 Z3243 127),(R Z4826 u91 91)⟩,⟨⟨Z1111,(R Z7354 u40 40),Z1111,Z1111⟩,(R u109 Z2313 109),Z3591,(R (R Z5263 u79 79) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5770 u56 56) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1506 29),(R Z7560 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2549 113),Z3980⟩,⟨⟨Z406,(R Z6821 u40 40),Z406,Z406⟩,⟨(R u108 Z1859 108),(R Z7808 u40 40),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u49 Z2895 49),(R (R (R Z4539 u56 56) u96 96) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7099 u40 40),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2156,Z3337,(R (R Z5061 u79 79) u91 91)⟩,⟨⟨Z1160,(R (R Z7413 u16 16) u80 80),Z1160,Z1160⟩,(R u109 Z2356 109),Z3641,(R (R (R Z5450 u56 56) u91 91) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5490 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1203,(R (R Z7419 u16 16) u80 80),Z1203,Z1203⟩,(R u109 Z2361 109),Z3651⟩,⟨⟨(R u1 Z195 1),(R (R Z5803 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1627 u16 16) u31 31),(R Z7589 u40 40),(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,(R u113 Z2554 113),Z4028⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R Z6847 u64 64),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1867,(R (R Z7816 u40 40) u64 64),Z1867,Z1867⟩,Z2946,(R Z4592 u103 103)⟩,⟨⟨(R Z907 u20 20),(R Z7127 u64 64),(R Z907 u20 20),(R Z907 u20 20)⟩,(R Z2162 u44 44),Z3359,(R Z5071 u79 79)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5555 u56 56) u87 87) u120 120),Z35,Z35⟩,⟨Z1322,(R (R Z7438 u16 16) u80 80),Z1322,Z1322⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3733⟩,⟨⟨Z285,(R (R Z6341 u16 16) u80 80),Z285,Z285⟩,⟨Z1733,(R Z7652 u40 40),Z1733,Z1733⟩,(R u113 Z2605 113),(R (R Z4198 u79 79) u87 87)⟩,⟨⟨(R Z511 u76 76),(R Z6882 u64 64),(R Z511 u76 76),(R Z511 u76 76)⟩,Z1956,Z2999,Z4666⟩,⟨⟨(R u84 Z1021 84),(R (R Z7197 u16 16) u80 80),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R Z2212 u44 44),Z3460,(R (R (R Z5144 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5639 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1369,(R (R Z7457 u16 16) u80 80),Z1369,Z1369⟩,(R u49 Z2505 49),Z3799⟩,⟨⟨Z320,Z6770,Z320,Z320⟩,⟨Z1788,(R Z7709 u40 40),Z1788,Z1788⟩,(R (R Z2731 u85 85) u125 125),Z4363⟩,⟨⟨(R u12 Z568 12),Z6956,(R u12 Z568 12),(R u12 Z568 12)⟩,Z1976,(R Z3180 u64 64),(R Z4769 u79 79)⟩,⟨⟨(R u84 Z1037 84),(R (R Z7298 u16 16) u80 80),(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R (R u108 (R Z2291 u76 76) 108) u124 124),Z3528,(R (R Z5230 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5717 u96 96) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1469 29),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2522,Z3861⟩,⟨⟨Z380,Z6793,Z380,Z380⟩,⟨Z1847,(R Z7771 u40 40),Z1847,Z1847⟩,Z2780,Z4463⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R (R Z7070 u16 16) u80 80),(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,(R u45 Z2084 45),(R u127 Z3293 127),(R (R (R Z4845 u56 56) u91 91) u120 120)⟩,⟨⟨Z1140,(R (R Z7399 u16 16) u80 80),Z1140,Z1140⟩,Z2329,Z3615,(R (R (R Z5281 u56 56) u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5499 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z7424 u16 16) u80 80),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,(R u109 Z2365 109),Z3680⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z7607 u40 40),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,Z2575,Z4044⟩,⟨⟨(R u12 Z471 12),(R Z6855 u64 64),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u109 Z1905 109),(R Z7847 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2959 60),Z4602⟩,⟨⟨Z934,(R Z7148 u40 40),Z934,Z934⟩,(R u108 Z2173 108),Z3385,(R (R Z5107 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5568 u56 56) u87 87) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1329,(R (R Z7442 u16 16) u80 80),Z1329,Z1329⟩,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z3739⟩,⟨⟨Z289,(R (R Z6733 u16 16) u80 80),Z289,Z289⟩,⟨Z1737,(R Z7664 u40 40),Z1737,Z1737⟩,(R u113 Z2617 113),(R (R Z4224 u79 79) u103 103)⟩,⟨⟨(R u12 Z521 12),(R (R Z6902 u16 16) u80 80),(R u12 Z521 12),(R u12 Z521 12)⟩,Z1962,(R u127 Z3037 127),Z4687⟩,⟨⟨(R u84 Z1025 84),Z7210,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u108 Z2219 108),Z3467,(R (R Z5161 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5657 u91 91) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1413,(R (R (R Z7462 u16 16) u40 40) u80 80),Z1413,Z1413⟩,(R u113 Z2509 113),Z3813⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z6779 u16 16) u80 80),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R Z1812 u103 103),(R Z7733 u40 40),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2753,(R (R Z4390 u87 87) u103 103)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z6974 u40 40),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,Z1995,Z3196,(R Z4801 u91 91)⟩,⟨⟨(R u29 Z1056 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u45 Z2297 45),Z3547,(R (R (R Z5247 u79 79) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5732 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1477 29),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2526 49),Z3875⟩,⟨⟨Z392,Z6803,Z392,Z392⟩,⟨Z1851,(R (R Z7775 u40 40) u64 64),Z1851,Z1851⟩,(R Z2784 u120 120),(R Z4494 u91 91)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z7074 u16 16) u40 40) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u109 Z2115 109),Z3319,Z4869⟩,⟨⟨(R (R Z1146 u85 85) u94 94),(R (R (R Z7403 u16 16) u40 40) u80 80),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,(R u45 Z2333 45),Z3619,(R (R (R Z5294 u56 56) u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5528 u56 56) u87 87) u91 91) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1255 29),(R (R Z7429 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2386 45),Z3707⟩,⟨⟨Z256,(R (R Z5843 u56 56) u120 120),Z256,Z256⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7611 u40 40) u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2587 49),(R Z4142 u91 91)⟩,⟨⟨Z495,(R Z6860 u40 40),Z495,Z495⟩,Z1934,Z2989,Z4615⟩,⟨⟨(R Z960 u20 20),(R (R Z7173 u16 16) u80 80),(R Z960 u20 20),(R Z960 u20 20)⟩,(R u108 Z2177 108),Z3433,(R (R Z5123 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5589 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1349,(R (R Z7447 u16 16) u80 80),Z1349,Z1349⟩,(R u108 Z2472 108),Z3760⟩,⟨⟨Z295,Z6750,Z295,Z295⟩,⟨Z1760,(R Z7681 u64 64),Z1760,Z1760⟩,(R u84 Z2664 84),(R (R (R Z4239 u56 56) u79 79) u120 120)⟩,⟨⟨Z531,(R (R Z6936 u16 16) u80 80),Z531,Z531⟩,Z1967,(R u60 Z3056 60),(R (R Z4714 u56 56) u120 120)⟩,⟨⟨(R u84 Z1029 84),(R Z7267 u40 40),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u108 Z2224 108),Z3493,(R (R Z5179 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5674 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u12 Z1419 12),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u113 Z2513 113),Z3825⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R (R Z6783 u16 16) u80 80),(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,⟨(R Z1817 u103 103),(R Z7744 u40 40),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2758 u56 56),(R (R (R Z4408 u56 56) u87 87) u120 120)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z7006,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z2069,(R (R Z3208 u94 94) u125 125),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨Z1105,(R Z7345 u40 40),Z1105,Z1105⟩,(R u45 Z2304 45),Z3574,(R (R (R Z5260 u79 79) u96 96) u103 103)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5743 u56 56) u96 96) u120 120),Z141,Z141⟩,⟨(R u29 Z1503 29),Z7536,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2530 49),Z3881⟩,⟨⟨(R Z403 u80 80),Z6813,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1856,(R Z7803 u40 40),Z1856,Z1856⟩,(R Z2810 u56 56),(R Z4531 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7080 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2133,Z3328,(R (R Z4890 u56 56) u120 120)⟩,⟨⟨Z1154,(R (R Z7409 u16 16) u80 80),Z1154,Z1154⟩,(R u45 Z2337 45),Z3635,(R (R (R Z5427 u56 56) u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5537 u87 87) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1309,(R (R (R Z7433 u16 16) u64 64) u80 80),Z1309,Z1309⟩,(R u109 Z2409 109),Z3718⟩,⟨⟨Z270,(R (R Z5864 u56 56) u120 120),Z270,Z270⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7635 u40 40),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2591 49),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R Z506 u76 76),Z6875,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1949,(R Z2994 u124 124),Z4651⟩,⟨⟨(R u84 Z1017 84),(R (R Z7191 u16 16) u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2189,Z3454,(R (R (R Z5134 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5613 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1358 u89 89) u94 94),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,(R Z2485 u80 80),Z3765⟩,⟨⟨Z300,Z6759,Z300,Z300⟩,⟨Z1765,(R Z7697 u40 40),Z1765,Z1765⟩,(R u49 Z2688 49),Z4347⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R Z6941 u16 16) u80 80),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,Z1972,(R u45 (R u29 Z3115 29) 45),Z4753⟩,⟨⟨(R u84 Z1033 84),(R Z7282 u64 64),(R u84 Z1033 84),(R u84 Z1033 84)⟩,(R u108 Z2270 108),Z3500,(R (R (R Z5218 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5694 u56 56) u91 91) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u60 Z1426 60),(R (R Z7477 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2517 113),Z3854⟩,⟨⟨Z359,(R (R Z6788 u16 16) u80 80),Z359,Z359⟩,⟨Z1828,(R Z7762 u64 64),Z1828,Z1828⟩,Z2769,Z4450⟩,⟨⟨(R Z693 u16 16),(R (R Z7053 u16 16) u80 80),(R Z693 u16 16),(R Z693 u16 16)⟩,(R (R Z2079 u103 103) u120 120),(R u127 (R u95 Z3244 95) 127),(R Z4827 u96 96)⟩,⟨⟨Z1114,(R Z7362 u40 40),Z1114,Z1114⟩,(R u109 Z2314 109),Z3595,(R (R (R (R Z5264 u56 56) u79 79) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5775 u56 56) u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u29 Z1507 29),(R Z7570 u40 40),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2550 113),(R Z3984 u79 79)⟩,⟨⟨(R u1 Z408 1),(R Z6828 u64 64),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1860,(R Z7809 u40 40),Z1860,Z1860⟩,Z2916,(R (R (R Z4540 u56 56) u96 96) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7106 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2157 u44 44),Z3339,(R (R Z5062 u79 79) u96 96)⟩,⟨⟨Z1167,(R (R Z7414 u16 16) u80 80),Z1167,Z1167⟩,(R u109 Z2357 109),Z3642,(R Z5458 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5492,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1204,(R (R Z7421 u16 16) u80 80),Z1204,Z1204⟩,(R u109 Z2362 109),Z3672⟩,⟨⟨(R u1 Z201 1),(R (R Z5807 u56 56) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1628 u31 31) u64 64),(R Z7596 u64 64),(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,(R u113 Z2555 113),Z4030⟩,⟨⟨Z459,(R Z6848 u40 40),Z459,Z459⟩,⟨(R u45 Z1873 45),(R (R Z7817 u40 40) u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u60 Z2947 60),Z4596⟩,⟨⟨Z908,(R Z7137 u40 40),Z908,Z908⟩,(R u108 Z2164 108),Z3370,(R (R Z5098 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5560 u87 87) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1323,(R (R Z7439 u16 16) u80 80),Z1323,Z1323⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3735⟩,⟨⟨Z286,(R (R Z6343 u16 16) u80 80),Z286,Z286⟩,⟨Z1734,(R Z7659 u64 64),Z1734,Z1734⟩,(R u113 Z2613 113),(R (R Z4208 u79 79) u91 91)⟩,⟨⟨Z512,(R Z6893 u40 40),Z512,Z512⟩,Z1957,(R u60 Z3002 60),Z4667⟩,⟨⟨(R u84 Z1022 84),(R (R Z7199 u16 16) u80 80),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R Z2214 u44 44),Z3462,(R Z5146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5643 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1380,(R (R Z7458 u16 16) u80 80),Z1380,Z1380⟩,(R u113 Z2506 113),Z3800⟩,⟨⟨Z321,(R Z6771 u40 40),Z321,Z321⟩,⟨Z1789,(R Z7710 u40 40),Z1789,Z1789⟩,Z2734,(R (R Z4374 u87 87) u91 91)⟩,⟨⟨(R u12 Z573 12),(R Z6958 u64 64),(R u12 Z573 12),(R u12 Z573 12)⟩,Z1989,(R Z3181 u64 64),(R (R Z4772 u79 79) u91 91)⟩,⟨⟨(R u84 Z1038 84),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R (R u108 (R Z2292 u76 76) 108) u124 124),Z3531,(R (R (R (R Z5231 u56 56) u79 79) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5719 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1470 29),(R (R Z7484 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2523 49),Z3866⟩,⟨⟨Z383,Z6797,Z383,Z383⟩,⟨Z1848,(R Z7772 u40 40),Z1848,Z1848⟩,(R Z2781 u120 120),(R (R Z4472 u91 91) u96 96)⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R (R Z7071 u16 16) u80 80),(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,(R u45 Z2089 45),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R Z4851 u96 96) u103 103)⟩,⟨⟨(R (R Z1142 u85 85) u94 94),(R (R Z7400 u16 16) u80 80),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,(R u45 Z2330 45),Z3616,(R (R Z5286 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5504 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z7425 u16 16) u80 80),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,Z2382,Z3684⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1659,(R Z7608 u40 40),Z1659,Z1659⟩,(R u49 Z2576 49),(R Z4122 u79 79)⟩,⟨⟨(R u12 Z472 12),(R Z6857 u40 40),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u109 Z1906 109),(R u60 Z2962 60),Z4604⟩,⟨⟨Z936,(R (R Z7151 u40 40) u64 64),Z936,Z936⟩,(R u108 Z2174 108),Z3390,(R Z5110 u87 87)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5573 u56 56) u87 87) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1330,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1330,Z1330⟩,(R u108 Z2466 108),Z3756⟩,⟨⟨Z291,(R Z6740 u40 40),Z291,Z291⟩,⟨Z1749,(R Z7665 u40 40),Z1749,Z1749⟩,Z2626,(R Z4232 u79 79)⟩,⟨⟨(R u12 Z522 12),(R Z6924 u40 40),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1963,(R u127 Z3042 127),(R (R Z4694 u56 56) u120 120)⟩,⟨⟨(R u84 Z1026 84),(R Z7219 u40 40),(R u84 Z1026 84),(R u84 Z1026 84)⟩,(R u108 Z2220 108),Z3488,(R (R (R Z5168 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5658 u91 91) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1414,(R (R (R Z7463 u16 16) u40 40) u80 80),Z1414,Z1414⟩,(R u113 Z2510 113),Z3818⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z6780 u16 16) u80 80),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨(R Z1813 u103 103),(R Z7740 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2754,(R Z4399 u87 87)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z6979,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,Z1996,(R Z3205 u125 125),(R Z4802 u96 96)⟩,⟨⟨Z1095,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1095,Z1095⟩,(R u45 Z2298 45),Z3560,(R (R Z5249 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5733 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u29 Z1483 29) u31 31),(R Z7500 u64 64),(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,(R u49 Z2527 49),Z3876⟩,⟨⟨Z395,(R Z6805 u64 64),Z395,Z395⟩,⟨(R u108 Z1852 108),(R Z7786 u64 64),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R Z2786 u120 120),(R Z4520 u96 96)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z7076 u16 16) u80 80),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,(R u109 Z2116 109),Z3320,(R (R Z4872 u56 56) u120 120)⟩,⟨⟨(R Z1147 u94 94),(R (R Z7405 u16 16) u80 80),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u45 Z2334 45),Z3620,(R (R (R Z5299 u56 56) u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5533 u87 87) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1261 29),(R (R Z7430 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u45 Z2393 45),Z3708⟩,⟨⟨Z261,(R (R Z5848 u56 56) u120 120),Z261,Z261⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7622 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2588 49),(R Z4148 u96 96)⟩,⟨⟨Z502,(R Z6861 u40 40),Z502,Z502⟩,Z1943,Z2990,(R Z4627 u103 103)⟩,⟨⟨Z962,(R Z7180 u40 40),Z962,Z962⟩,(R u108 Z2178 108),Z3434,(R (R Z5127 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5594 u56 56) u91 91) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1353,(R (R Z7448 u16 16) u80 80),Z1353,Z1353⟩,(R u108 Z2473 108),Z3762⟩,⟨⟨Z296,Z6751,Z296,Z296⟩,⟨Z1761,(R Z7684 u64 64),Z1761,Z1761⟩,(R u84 Z2670 84),(R (R (R Z4240 u56 56) u79 79) u120 120)⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R (R Z6937 u16 16) u80 80),(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,Z1968,(R u60 Z3061 60),(R (R Z4715 u56 56) u120 120)⟩,⟨⟨(R u84 Z1030 84),(R Z7269 u40 40),(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R u108 Z2225 108),Z3495,(R (R Z5183 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5676 u56 56) u91 91) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u60 Z1420 60),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2514 113),Z3830⟩,⟨⟨Z353,(R (R Z6784 u16 16) u80 80),Z353,Z353⟩,⟨Z1818,(R Z7745 u40 40),Z1818,Z1818⟩,Z2759,(R Z4428 u96 96)⟩,⟨⟨Z671,(R Z7008 u64 64),Z671,Z671⟩,Z2071,(R (R Z3209 u94 94) u125 125),(R (R Z4814 u87 87) u91 91)⟩,⟨⟨Z1107,Z7350,Z1107,Z1107⟩,(R u45 Z2306 45),Z3575,(R (R Z5261 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R (R Z5748 u56 56) u96 96) u120 120),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u29 Z1504 29),(R Z7538 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2531 49),Z3938⟩,⟨⟨(R Z404 u80 80),Z6815,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1857,(R Z7805 u40 40),Z1857,Z1857⟩,(R (R (R Z2836 u87 87) u103 103) u120 120),(R Z4534 u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2136,Z3333,(R (R Z4894 u56 56) u120 120)⟩,⟨⟨Z1155,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1155,Z1155⟩,(R u45 Z2338 45),Z3637,(R Z5432 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5538 u56 56) u87 87) u96 96) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1316,(R (R Z7434 u16 16) u80 80),Z1316,Z1316⟩,(R u127 (R u109 Z2411 109) 127),Z3719⟩,⟨⟨Z276,(R (R Z6111 u16 16) u80 80),Z276,Z276⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7642 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2602 113),(R (R Z4175 u56 56) u120 120)⟩,⟨⟨(R Z507 u76 76),(R Z6877 u64 64),(R Z507 u76 76),(R Z507 u76 76)⟩,Z1951,(R Z2995 u124 124),(R (R Z4658 u56 56) u120 120)⟩,⟨⟨(R u84 Z1018 84),(R (R Z7192 u16 16) u80 80),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2204,Z3455,(R (R Z5140 u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1359 u94 94),(R (R (R Z7453 u16 16) u40 40) u80 80),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u49 Z2491 49),Z3774⟩,⟨⟨Z308,Z6760,Z308,Z308⟩,⟨Z1770,(R Z7704 u64 64),Z1770,Z1770⟩,(R u113 Z2708 113),Z4350⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R (R Z6944 u16 16) u80 80),(R (R (R Z563 u76 76) u79 79) u91 91),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,Z1973,(R u45 (R u29 Z3124 29) 45),Z4755⟩,⟨⟨(R u84 Z1034 84),(R (R Z7295 u16 16) u80 80),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u108 Z2273 108),Z3501,(R Z5220 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5698 u56 56) u91 91) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,(R u113 Z2518 113),Z3858⟩,⟨⟨Z365,(R (R Z6789 u16 16) u80 80),Z365,Z365⟩,⟨Z1834,(R Z7765 u64 64),Z1834,Z1834⟩,Z2770,Z4452⟩,⟨⟨(R Z694 u16 16),(R Z7060 u40 40),(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z2080 u103 103) u120 120),(R u127 (R u95 Z3246 95) 127),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨Z1117,(R Z7372 u40 40),Z1117,Z1117⟩,(R u109 Z2315 109),Z3596,(R (R (R Z5273 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5784 u56 56) u120 120),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u29 Z1508 29),(R Z7577 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2551 113),(R Z4008 u96 96)⟩,⟨⟨(R u65 Z434 65),(R Z6831 u40 40),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u108 Z1861 108),(R (R Z7811 u40 40) u64 64),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u113 Z2921 113),(R Z4547 u96 96)⟩,⟨⟨Z883,(R Z7110 u40 40),Z883,Z883⟩,(R Z2158 u44 44),Z3351,(R Z5064 u79 79)⟩,⟨⟨(R Z1169 u31 31),(R (R (R Z7415 u16 16) u40 40) u80 80),(R Z1169 u31 31),(R Z1169 u31 31)⟩,(R u109 Z2358 109),Z3644,(R (R (R Z5460 u56 56) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5495 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1209,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1209,Z1209⟩,(R u109 Z2363 109),Z3674⟩,⟨⟨Z218,(R (R Z5812 u56 56) u120 120),Z218,Z218⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z7597 u40 40),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,(R u113 Z2556 113),Z4032⟩,⟨⟨(R u12 Z460 12),Z6851,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u45 Z1880 45),(R Z7841 u64 64),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2956,Z4599⟩,⟨⟨(R u84 Z920 84),(R Z7144 u64 64),(R u84 Z920 84),(R u84 Z920 84)⟩,(R u108 Z2165 108),Z3375,Z5100⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5561 u87 87) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1327,(R (R Z7440 u16 16) u80 80),Z1327,Z1327⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3737⟩,⟨⟨Z287,(R Z6723 u40 40),Z287,Z287⟩,⟨Z1735,(R Z7662 u40 40),Z1735,Z1735⟩,(R u113 Z2614 113),(R Z4218 u79 79)⟩,⟨⟨(R u12 Z518 12),Z6898,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1960,(R u60 Z3007 60),(R (R Z4678 u56 56) u120 120)⟩,⟨⟨(R u84 Z1023 84),(R (R Z7200 u16 16) u80 80),(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u108 Z2217 108),Z3463,(R (R Z5153 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5648 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1381 u31 31),(R (R Z7459 u16 16) u80 80),(R Z1381 u31 31),(R Z1381 u31 31)⟩,(R u113 Z2507 113),Z3810⟩,⟨⟨Z323,Z6774,Z323,Z323⟩,⟨Z1800,(R (R Z7711 u40 40) u64 64),Z1800,Z1800⟩,Z2743,(R (R Z4378 u87 87) u96 96)⟩,⟨⟨(R u12 Z579 12),Z6968,(R u12 Z579 12),(R u12 Z579 12)⟩,Z1990,(R Z3182 u64 64),(R (R Z4776 u79 79) u103 103)⟩,⟨⟨(R u84 Z1040 84),(R (R Z7301 u16 16) u80 80),(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R (R u108 (R Z2293 u76 76) 108) u124 124),Z3540,(R Z5238 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5721 u56 56) u96 96) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1471 29),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2524 49),Z3868⟩,⟨⟨Z386,Z6801,Z386,Z386⟩,⟨(R u108 Z1849 108),(R Z7773 u40 40),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z2782 u120 120),(R Z4491 u91 91)⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R (R Z7072 u16 16) u80 80),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,Z2107,Z3317,(R (R (R Z4855 u56 56) u96 96) u120 120)⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R (R Z7401 u16 16) u80 80),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,(R u45 Z2331 45),Z3617,(R (R Z5287 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5517 u56 56) u87 87) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1239 84),(R (R (R Z7426 u16 16) u40 40) u80 80),(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u45 Z2383 45),Z3688⟩,⟨⟨Z247,(R (R (R Z5833 u56 56) u103 103) u120 120),Z247,Z247⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7609 u40 40),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2578 49),(R Z4134 u87 87)⟩,⟨⟨(R u12 Z475 12),(R Z6858 u40 40),(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1920 u103 103),Z2971,(R (R Z4606 u56 56) u120 120)⟩,⟨⟨(R Z957 u20 20),(R Z7162 u64 64),(R Z957 u20 20),(R Z957 u20 20)⟩,(R u108 Z2175 108),Z3395,(R (R (R Z5111 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5577 u56 56) u87 87) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1347,(R (R Z7444 u16 16) u80 80),Z1347,Z1347⟩,(R u108 Z2467 108),Z3758⟩,⟨⟨Z293,(R Z6747 u64 64),Z293,Z293⟩,⟨Z1755,(R (R Z7666 u40 40) u64 64),Z1755,Z1755⟩,Z2628,(R Z4234 u79 79)⟩,⟨⟨Z524,(R (R Z6932 u16 16) u80 80),Z524,Z524⟩,Z1965,(R (R Z3049 u91 91) u124 124),(R (R Z4695 u56 56) u120 120)⟩,⟨⟨(R u84 Z1027 84),(R Z7249 u40 40),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u108 Z2222 108),Z3489,Z5173⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z5659 u56 56) u91 91) u96 96) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u12 Z1416 12),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2511 113),Z3821⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R (R Z6781 u16 16) u80 80),(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,⟨(R Z1814 u103 103),(R Z7742 u40 40),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2756 u56 56),(R Z4402 u87 87)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6981 u64 64),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R Z2001 u40 40),(R (R Z3206 u94 94) u125 125),(R Z4805 u103 103)⟩,⟨⟨Z1101,Z7323,Z1101,Z1101⟩,(R u45 Z2300 45),Z3564,(R (R (R (R Z5254 u56 56) u79 79) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5734 u56 56) u96 96) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1501 29),(R Z7521 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2528 49),Z3878⟩,⟨⟨Z398,Z6809,Z398,Z398⟩,⟨(R u108 Z1853 108),(R Z7790 u64 64),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2787,(R (R Z4524 u96 96) u103 103)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z7077 u16 16) u80 80),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,(R u109 Z2121 109),Z3323,(R (R (R Z4879 u56 56) u103 103) u120 120)⟩,⟨⟨Z1149,(R (R Z7406 u16 16) u80 80),Z1149,Z1149⟩,(R u45 Z2335 45),Z3632,(R (R (R Z5303 u56 56) u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5534 u87 87) u96 96) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1278,(R (R Z7431 u16 16) u80 80),Z1278,Z1278⟩,(R u45 Z2395 45),Z3710⟩,⟨⟨Z262,(R (R Z5853 u56 56) u120 120),Z262,Z262⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7626 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2589 49),Z4162⟩,⟨⟨Z504,(R (R Z6862 u40 40) u64 64),Z504,Z504⟩,(R Z1945 u40 40),Z2991,(R (R (R Z4634 u56 56) u103 103) u120 120)⟩,⟨⟨(R u84 Z972 84),Z7183,(R u84 Z972 84),(R u84 Z972 84)⟩,Z2182,Z3437,(R Z5129 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5600 u96 96) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1355 u89 89) u94 94),(R (R Z7449 u16 16) u80 80),(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,Z2475,Z3763⟩,⟨⟨Z297,Z6755,Z297,Z297⟩,⟨Z1762,(R Z7689 u40 40),Z1762,Z1762⟩,(R (R Z2675 u120 120) u124 124),(R Z4328 u96 96)⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R (R Z6938 u16 16) u40 40) u80 80),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1969,(R u60 Z3067 60),(R (R Z4716 u56 56) u120 120)⟩,⟨⟨(R u84 Z1031 84),(R Z7270 u40 40),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2241,Z3496,(R (R Z5188 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z5683 u56 56) u91 91) u103 103) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z7474 u16 16) u80 80),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,(R u113 Z2515 113),Z3841⟩,⟨⟨Z354,(R (R (R Z6785 u16 16) u40 40) u80 80),Z354,Z354⟩,⟨Z1821,(R Z7746 u40 40),Z1821,Z1821⟩,(R Z2760 u56 56),Z4436⟩,⟨⟨Z689,(R Z7010 u40 40),Z689,Z689⟩,Z2074,(R u127 Z3242 127),(R (R (R Z4822 u56 56) u87 87) u120 120)⟩,⟨⟨Z1108,Z7351,Z1108,Z1108⟩,(R u45 Z2312 45),Z3589,(R (R Z5262 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u29 Z1505 29),(R Z7556 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2532 49),Z3954⟩,⟨⟨(R Z405 u80 80),(R Z6817 u64 64),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u108 Z1858 108),(R (R Z7807 u40 40) u64 64),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2893,(R (R (R Z4538 u56 56) u96 96) u120 120)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7094 u64 64),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2144,Z3335,(R (R Z4899 u56 56) u120 120)⟩,⟨⟨Z1158,(R (R Z7411 u16 16) u80 80),Z1158,Z1158⟩,(R u45 Z2339 45),Z3639,(R (R Z5439 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5547 u56 56) u87 87) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1318,(R (R Z7435 u16 16) u80 80),Z1318,Z1318⟩,(R u127 (R u109 Z2420 109) 127),Z3722⟩,⟨⟨Z277,(R (R (R Z6317 u16 16) u40 40) u80 80),Z277,Z277⟩,⟨Z1723,(R Z7644 u40 40),Z1723,Z1723⟩,(R u113 Z2603 113),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R Z508 u76 76),Z6878,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1953,(R Z2996 u124 124),(R (R Z4659 u56 56) u120 120)⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2207,Z3456,(R Z5142 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1362,(R (R Z7455 u16 16) u80 80),Z1362,Z1362⟩,(R u49 Z2495 49),Z3793⟩,⟨⟨Z309,(R (R Z6764 u16 16) u80 80),Z309,Z309⟩,⟨Z1771,(R Z7707 u40 40),Z1771,Z1771⟩,(R u113 Z2713 113),Z4352⟩,⟨⟨(R (R Z564 u79 79) u91 91),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1974,Z3158,(R Z4757 u96 96)⟩,⟨⟨(R u84 Z1035 84),(R (R Z7296 u16 16) u80 80),(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u108 Z2279 108),Z3505,(R (R (R Z5224 u79 79) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5703 u56 56) u91 91) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z7480 u16 16) u80 80),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,(R u113 Z2519 113),Z3859⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z6791 u16 16) u80 80),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1845,(R Z7767 u64 64),Z1845,Z1845⟩,Z2777,(R (R Z4454 u56 56) u120 120)⟩,⟨⟨(R Z695 u16 16),(R (R Z7068 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,(R (R Z2081 u103 103) u120 120),(R u127 (R u95 Z3247 95) 127),(R (R Z4838 u91 91) u96 96)⟩,⟨⟨Z1119,(R Z7374 u40 40),Z1119,Z1119⟩,(R u109 Z2322 109),Z3613,(R Z5279 u79 79)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5797,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u29 Z1509 29),(R Z7580 u40 40),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2552 113),Z4024⟩,⟨⟨(R u65 Z441 65),(R Z6838 u64 64),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u108 Z1862 108),(R Z7813 u40 40),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u113 Z2927 113),(R Z4548 u96 96)⟩,⟨⟨(R Z905 u20 20),(R Z7117 u64 64),(R Z905 u20 20),(R Z905 u20 20)⟩,(R Z2159 u44 44),Z3352,(R Z5068 u79 79)⟩,⟨⟨(R Z1172 u31 31),(R (R Z7417 u16 16) u80 80),(R Z1172 u31 31),(R Z1172 u31 31)⟩,(R u109 Z2359 109),Z3645,(R (R Z5469 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17477 ok17477)
