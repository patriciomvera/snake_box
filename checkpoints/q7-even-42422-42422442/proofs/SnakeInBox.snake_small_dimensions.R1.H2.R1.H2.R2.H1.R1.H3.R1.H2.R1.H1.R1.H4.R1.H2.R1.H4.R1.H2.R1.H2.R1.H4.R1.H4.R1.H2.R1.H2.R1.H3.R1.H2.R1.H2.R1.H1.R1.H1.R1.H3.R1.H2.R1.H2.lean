import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38571 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178809) (lf 6051207674188580175886) (lf 57349)) (node (lf 88255274414894044026257412) (lf 14228414548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664485213765386246) (lf 8855401018067335692328) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282128667113555558440) (lf 9371954913417183887446) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11208417415) (lf 3260781) (lf 90170020102166) (lf 11208417415)) (node (lf 3154468875) (lf 6715398548333900709904) (lf 3154468875) (lf 3154468875)) (node (lf 62127843418185) (lf 8855446056262632734764) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317913796782) (lf 1130511268676403222) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9961448974183116652550) (lf 963877532305375248) (lf 1153052357497307172) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 7527046288075924013086) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917328870719638) (lf 954862082686779444) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880279) (lf 138005084799032) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159251) (lf 11677491246) (lf 135255768875116) (lf 12282159251)) (node (lf 2056363) (lf 8855446048566051340318) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 9371864829330008408128) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 108860778528776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3178821) (lf 114358739402766) (lf 1597575)) (node (lf 1368103) (lf 1144030862041055267) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 810742495758942252) (lf 4899528713) (lf 4899528713)) (node (lf 15906726091) (lf 1130517864806744072) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342520455) (lf 3277173) (lf 882787994900561942) (lf 11342520455)) (node (lf 130303739125925) (lf 819734301850910736) (lf 130303739125925) (lf 130303739125925)) (node (lf 131955422757008) (lf 105564793733166) (lf 131955422757008) (lf 131955422757008)) (node (lf 141303419363561) (lf 891802896575283236) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1224988445433233416) (lf 954849988058832926) (lf 140748628885542) (lf 1224988445433233416)) (node (lf 1098977826827436180) (lf 9371729702649489375262) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827037) (lf 8265096207105371308084) (lf 1827037) (lf 1827037)) (node (lf 16577896681) (lf 936857584546742342) (lf 16577896681) (lf 16577896681))) (node (node (lf 1237141) (lf 1008905279020367907) (lf 1044949469739221048) (lf 1237141)) (node (lf 8523341871) (lf 7822203205952626606120) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 954875276826345544) (lf 7852597349) (lf 7852597349)) (node (lf 3162383) (lf 9076680864566774104072) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 7231799298206673846292) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 7084261372214724771856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053954476615417994) (lf 7527136367765052981292) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016382146554406048989228) (lf 140747891376140) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1155085) (lf 3539325) (lf 7305658340891777351716) (lf 1155085)) (node (lf 11142328850567594852390) (lf 963849490866438160) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7852433477) (lf 116559910174766) (lf 7852433477) (lf 7852433477)) (node (lf 16577896691) (lf 1107976778201088038) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 107213658587176) (lf 1153055656166457382) (lf 10134659219)) (node (lf 135801968418967) (lf 864777994706092062) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305037) (lf 963870381587365942) (lf 15101305037) (lf 15101305037)) (node (lf 25502318700) (lf 1130534363923857512) (lf 25502318700) (lf 25502318700))) (node (node (lf 1288081172555022350) (lf 918839882200670272) (lf 9076734940747651481668) (lf 1288081172555022350)) (node (lf 175926223028280) (lf 7822239234749645635624) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547845) (lf 1080987063388209224) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 1153051256106614792) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 134150351650836) (lf 2617319431)) (node (lf 10920724715757726105608) (lf 8264898028930557345808) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 121510062301381) (lf 7896125292435443646508) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574823) (lf 137998641856532) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112709673787525) (lf 810737552788455440) (lf 1098968476816965668) (lf 112709673787525)) (node (lf 3691421747) (lf 8855446040869469945872) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 7527091336166825705524) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 15973179502) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136283283) (lf 918828887084204067) (lf 127556637229126) (lf 117110136283283)) (node (lf 516139) (lf 7822338308443889827870) (lf 516139) (lf 516139)) (node (lf 1144037465621446814) (lf 9371900852629469298742) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17249067233) (lf 7231799291609604079624) (lf 17249067233) (lf 17249067233))) (node (node (lf 1335331) (lf 116561319460936) (lf 1153051260267364422) (lf 1335331)) (node (lf 46734412161093) (lf 112161460944936) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 9372026965513663807564) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 108861046964236) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286727) (lf 3359035) (lf 738668407972724750) (lf 286727)) (node (lf 99517145063557) (lf 15033172003) (lf 99517145063557) (lf 99517145063557)) (node (lf 126458200121538) (lf 9372026945722454507560) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638257833) (lf 1130484879457419272) (lf 15638257833) (lf 15638257833))) (node (node (lf 1122313) (lf 3244399) (lf 8560027923010472411158) (lf 1122313)) (node (lf 11611234443) (lf 95667175669776) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 98967723868206) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 1130531059885998102) (lf 1974385) (lf 1974385))) (node (node (lf 96217938911367) (lf 1080943082922860560) (lf 108862791794726) (lf 96217938911367)) (node (lf 11363716797751741530132) (lf 8264916051025648255006) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076798001593970114710) (lf 1144013269854912564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 891820488761327684) (lf 17114783927) (lf 17114783927))) (node (node (lf 14429708439) (lf 1008901980485435427) (lf 135256305746036) (lf 14429708439)) (node (lf 12953559213) (lf 6715389554328785485864) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 131954281152576) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 135249057988616) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3342661) (lf 882783596854050830) (lf 1335443)) (node (lf 56628003266567) (lf 1144031964036055126) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535120437257) (lf 8264952087519248678956) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 1130534357481406472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11342585993) (lf 3277175) (lf 7674728322658879438870) (lf 11342585993)) (node (lf 846771849111306380) (lf 7896026197850478526480) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 918829986596061230) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 140748495478820) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 79724190736521) (lf 1008913529518686238) (lf 1153029267886997542) (lf 79724190736521)) (node (lf 31339772796967) (lf 98966650126366) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810587) (lf 8855401024664405458996) (lf 1810587) (lf 1810587)) (node (lf 140753999134952) (lf 1130533262130511942) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10067542152) (lf 100066497462326) (lf 1099005860212703288) (lf 10067542152)) (node (lf 12953575583) (lf 6715425583125804515368) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 14227767368) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 8707754990291166740488) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3178841) (lf 7231862348601457147924) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 7822131135164449013776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162629) (lf 8265006130714777223212) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823949) (lf 10403037198) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140957189) (lf 3506559) (lf 1153012775078117412) (lf 1140957189)) (node (lf 96218744414351) (lf 7822338300747308433424) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308434414017740820) (lf 139649654702126) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880243) (lf 1269816) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 1008898681950502947) (lf 15570108472) (lf 14161207443)) (node (lf 1107989974220161190) (lf 7896071241543333707806) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338135) (lf 112162400469046) (lf 6510338135) (lf 6510338135)) (node (lf 1720444884563509310) (lf 140754334613612) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14966579351) (lf 13087801408) (lf 9003074065242245660740) (lf 14966579351)) (node (lf 17248559293) (lf 864783492264230952) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 117661435084876) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 78074720927756) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 936830091722686484) (lf 4764852231)) (node (lf 128104447402121) (lf 6641602564839673528336) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323533) (lf 116559775957036) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291503) (lf 1130533258775068692) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918813498284261508) (lf 79169669324816) (lf 8781532974780047196196) (lf 918813498284261508)) (node (lf 12282405043) (lf 6715371534432717832222) (lf 12282405043) (lf 12282405043)) (node (lf 5839052823) (lf 8264961099116549947444) (lf 5839052823) (lf 5839052823)) (node (lf 1103514964915290292) (lf 16510050422) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283269) (lf 11544059948) (lf 17181491270) (lf 117110136283269)) (node (lf 1548467) (lf 9371864810638310735902) (lf 1548467) (lf 1548467)) (node (lf 15101321425) (lf 9372026953419035902006) (lf 15101321425) (lf 15101321425)) (node (lf 17248952545) (lf 90169080578056) (lf 17248952545) (lf 17248952545))) (node (node (lf 417827) (lf 123158389325896) (lf 8781695128555888640080) (lf 417827)) (node (lf 97926681115941660810297348) (lf 8855355982071061905448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 139652204838996) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 1098955282677432332) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1153011674090078222) (lf 1106053)) (node (lf 125906229502117) (lf 17046986878) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 783720897994670124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145129) (lf 10402988040) (lf 16175145129) (lf 16175145129))) (node (node (lf 9740061023700435124228) (lf 3375473) (lf 7305658333195195957270) (lf 9740061023700435124228)) (node (lf 8633859947400709554314) (lf 7084360451406527102992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396644407632368042000) (lf 819750794525327406) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129722695761) (lf 1107970730551590934) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 783713206245908618) (lf 783713199668355102) (lf 134151559610406) (lf 783713206245908618)) (node (lf 134702322573461) (lf 7084333437505344225310) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510256201) (lf 8855355988668131672116) (lf 6510256201) (lf 6510256201)) (node (lf 140204310421719) (lf 1044942876092203076) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985488019) (lf 819754099167117364) (lf 936856480001851448) (lf 100615985488019)) (node (lf 4362592311) (lf 7822194198753371848744) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 8855392024062220468288) (lf 1990891) (lf 1990891)) (node (lf 3490055) (lf 936823494652919816) (lf 3490055) (lf 3490055)))) (node (node (node (lf 872488965) (lf 3260743) (lf 1153029266276384782) (lf 872488965)) (node (lf 100617059377319) (lf 1144037463741677664) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047094345) (lf 819749695013699628) (lf 7047094345) (lf 7047094345)) (node (lf 7315742765) (lf 140754333794312) (lf 7315742765) (lf 7315742765))) (node (node (lf 2885804043) (lf 3187075) (lf 9002902903167637831702) (lf 2885804043)) (node (lf 8707709974640019669132) (lf 7527136352371890192400) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309199059) (lf 1008901980485648430) (lf 16309199059) (lf 16309199059)) (node (lf 1153054011731837160) (lf 91269867438118) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731940489) (lf 783718697226534947) (lf 8560226090190170095654) (lf 9731940489)) (node (lf 30239992635415) (lf 9371756724247253647390) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826971) (lf 105565330604086) (lf 1826971) (lf 1826971)) (node (lf 17181868264) (lf 140754334302278) (lf 17181868264) (lf 17181868264))) (node (node (lf 19059081228) (lf 954863182198366262) (lf 140753863868472) (lf 19059081228)) (node (lf 17114325175) (lf 98967321215016) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 17046683720) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 8781587002582412951560) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 747678905762365460) (lf 13221601413)) (node (lf 57727112241189) (lf 6420223621556246741008) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124497688531386436) (lf 11543314476) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1080994218402152652) (lf 140747891392526) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3020005381) (lf 1597475) (lf 114360215797796) (lf 3020005381)) (node (lf 131403384938639) (lf 116557896908816) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 9371900848231422787630) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679253) (lf 13288824902) (lf 7852679253) (lf 7852679253))) (node (node (lf 3556941843) (lf 783720896249823267) (lf 16509747256) (lf 3556941843)) (node (lf 9076653868811560468630) (lf 918821190503039006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 116560447045686) (lf 6376054815) (lf 6376054815)) (node (lf 141304358953151) (lf 7305541231908302716936) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1302673) (lf 963875879145463872) (lf 8560226107782356140102) (lf 1302673)) (node (lf 581699) (lf 8855301938875533361192) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 7896161338824648720460) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 90169349013516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79187223900077411688054791) (lf 3342691) (lf 8560181044298291658772) (lf 79187223900077411688054791)) (node (lf 1044928033423917192) (lf 7527046280379342618640) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132676) (lf 139649520484396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192090799) (lf 1130493676490096662) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 918828891648401540) (lf 918813493921603600) (lf 9002902910864219226148) (lf 918828891648401540)) (node (lf 16308953267) (lf 92369580261406) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 7527136372163099492404) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975162455) (lf 107762541953080) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47830836371475) (lf 1008900880973791267) (lf 134154378182736) (lf 47830836371475)) (node (lf 1564851) (lf 131951999451166) (lf 1564851) (lf 1564851)) (node (lf 17248821457) (lf 963875879145504832) (lf 17248821457) (lf 17248821457)) (node (lf 3162371) (lf 1153011673687425032) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 954875276826345507) (lf 1153051260938453072) (lf 1466531)) (node (lf 1026937276964839618) (lf 123156577386536) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15503777959) (lf 131956428636256) (lf 15503777959) (lf 15503777959)) (node (lf 3375405) (lf 8560226075896518934540) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 8781397854696597929998) (lf 1597573)) (node (lf 8412526040113757855906) (lf 963886881576763476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 7895990184446622285868) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 1130511267736879112) (lf 7315742795) (lf 7315742795))) (node (node (lf 9740205152083120300038) (lf 3539313) (lf 114359276273686) (lf 9740205152083120300038)) (node (lf 1351104630041640972) (lf 7822230214356251344912) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132505178579089) (lf 7896026214343152943150) (lf 132505178579089) (lf 132505178579089)) (node (lf 1657386792527921232) (lf 11007123492) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9346855575561) (lf 10940039198) (lf 891803990382542886) (lf 9346855575561)) (node (lf 134702322458773) (lf 7822203200455068467230) (lf 134702322458773) (lf 134702322458773)) (node (lf 189122443133000) (lf 123157382692916) (lf 189122443133000) (lf 189122443133000)) (node (lf 140204310323383) (lf 1130537660042870852) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118208171532423) (lf 12080930868) (lf 140750642249784) (lf 118208171532423)) (node (lf 4228309039) (lf 6641611585233067819048) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 9371909865326282195008) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 7305793433487435923464) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 8560226076996030562318) (lf 1409392645)) (node (lf 127005875314855) (lf 6346391609265000529936) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328511995280900106) (lf 8264961094718503436332) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129722466349) (lf 16845471756) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624254603) (lf 3416479) (lf 9003056025554968707094) (lf 13624254603)) (node (lf 61026049810471) (lf 9371810759746200797200) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309182611) (lf 7822338317239982850094) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011597586640) (lf 1130512369261789222) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 936828446616682632) (lf 810740296400142376) (lf 9003056034351061729318) (lf 936828446616682632)) (node (lf 93696104730989123407855654) (lf 7896026205547059920926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056395) (lf 9371810780636921724982) (lf 2056395) (lf 2056395)) (node (lf 25502318700) (lf 1107999867945271376) (lf 25502318700) (lf 25502318700))) (node (node (lf 19059081228) (lf 1008913531129298998) (lf 8560226106682844512324) (lf 19059081228)) (node (lf 9371810785588483047582) (lf 8855247895680004816936) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241445) (lf 1144030862041055304) (lf 15638241445) (lf 15638241445)) (node (lf 3293463) (lf 8707908112678497615880) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 9932570644) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 756683907067609104) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323595) (lf 1080958476085690412) (lf 130306155323595) (lf 130306155323595)) (node (lf 1067481769849749676) (lf 1130494775867523092) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95117487743115) (lf 756694357259911184) (lf 135250937036836) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 139647641436176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364884) (lf 8855446057362144362542) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724904574675183108148) (lf 15570526312) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5704687637) (lf 864785690750451747) (lf 127556503011396) (lf 5704687637)) (node (lf 35737953542185) (lf 1008893184392626206) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101321375) (lf 139650191573046) (lf 15101321375) (lf 15101321375)) (node (lf 9445881521099733975230) (lf 7674485120582419595272) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1581201) (lf 589859) (lf 1153035867104346182) (lf 1581201)) (node (lf 1630403) (lf 963862685005971496) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 8855401037858544992332) (lf 7986798663) (lf 7986798663)) (node (lf 3260709) (lf 91268860657676) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 1153035863748902932) (lf 13355786375)) (node (lf 1400875) (lf 8264916043329066860560) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 9371900847131911159852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485231) (lf 16845553686) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 25839664226311) (lf 954852740864573456) (lf 9003056033251550101540) (lf 25839664226311)) (node (lf 64325255864371) (lf 9371702681051725103134) (lf 64325255864371) (lf 64325255864371)) (node (lf 122609976533143) (lf 8855301945472603127860) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798732086116386258998) (lf 114359611818040) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 47832446984199) (lf 819750793317302307) (lf 130857453863016) (lf 47832446984199)) (node (lf 1466539) (lf 9371900839435329765406) (lf 1466539) (lf 1466539)) (node (lf 827427) (lf 7822338327135587500096) (lf 827427) (lf 827427)) (node (lf 3227907) (lf 8707610875103090622472) (lf 3227907) (lf 3227907))) (node (node (lf 55528894308389) (lf 1008918479804039244) (lf 1153055660595642472) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 8265096200508301541416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129453998121) (lf 8855401042256591503444) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277107) (lf 1153055654421626892) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3211577) (lf 82472901722126) (lf 90117)) (node (lf 99517413531813) (lf 14227767363) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 9371909852132142661672) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960348811304) (lf 9372026971011221946454) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13355901063) (lf 3342701) (lf 738672806019235862) (lf 13355901063)) (node (lf 7181033515) (lf 7084333429808762830864) (lf 7181033515) (lf 7181033515)) (node (lf 44535388905489) (lf 9371954890327439704108) (lf 44535388905489) (lf 44535388905489)) (node (lf 1144046262788374702) (lf 891797948437413910) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 96216999387275) (lf 1008895936393117712) (lf 1153055656032239652) (lf 96216999387275)) (node (lf 64325255864341) (lf 94568603549726) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 963869282075738164) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880247) (lf 135250333057080) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 954858784151683107) (lf 17181802604) (lf 14429642899)) (node (lf 2056347) (lf 9371954882630858309662) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 116561118134336) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 114358336749576) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3195205) (lf 127552879132686) (lf 1204363)) (node (lf 30239724216359) (lf 1144030866671910996) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 7527082324569524437036) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 1044920334828765192) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731907717) (lf 3309941) (lf 891795194289520662) (lf 9731907717)) (node (lf 103915460010125) (lf 7527091316375616405520) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080987069898653840) (lf 7896071250339426730030) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192074449) (lf 1130512369127571492) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1225023080250851340) (lf 954870333990141982) (lf 7674728331454972461094) (lf 1225023080250851340)) (node (lf 9002857884217955877012) (lf 6715425577628246376478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 8855392017465150701620) (lf 1810643) (lf 1810643)) (node (lf 17249001705) (lf 1130517868967493702) (lf 17249001705) (lf 17249001705))) (node (node (lf 10134659209) (lf 1008905283517022260) (lf 1098992666072973368) (lf 10134659209)) (node (lf 8523341855) (lf 7895990182247599030312) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 963882476215304264) (lf 7047258181) (lf 7047258181)) (node (lf 3244303) (lf 1153029265873731592) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 7305586274501646270484) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 711647910793822224) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1679437) (lf 105564659515436) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 140754333827084) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1140957195) (lf 3359103) (lf 8560036937906308562980) (lf 1140957195)) (node (lf 11142328842320922066958) (lf 1080943082922901520) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5704818709) (lf 117659421818926) (lf 5704818709) (lf 5704818709)) (node (lf 16443662547) (lf 1130538757541249062) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 11275624488) (lf 13153894456) (lf 12013707411)) (node (lf 105015642742935) (lf 7527136360068471586846) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 1008906378532159542) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 1130537662458789992) (lf 2089087) (lf 2089087))) (node (node (lf 1288081174635470870) (lf 12885426211) (lf 1153035866970128452) (lf 1288081174635470870)) (node (lf 21475369022) (lf 8264961092519480180776) (lf 21475369022) (lf 21475369022)) (node (lf 16443547813) (lf 1144037459110920264) (lf 16443547813) (lf 16443547813)) (node (lf 3473693) (lf 1153052355618258952) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 135249863294996) (lf 4764803079)) (node (lf 10920940896786378440740) (lf 8855193839290336739344) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 130306155323589) (lf 8265060173910305767468) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856897071) (lf 1130511268542185492) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112711552868493) (lf 819744752043212816) (lf 140748494667812) (lf 112711552868493)) (node (lf 3557187603) (lf 9372026932528314974224) (lf 3557187603) (lf 3557187603)) (node (lf 7986667603) (lf 100067638165556) (lf 7986667603) (lf 7986667603)) (node (lf 16443547829) (lf 16846274670) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147925125) (lf 918828892922937388) (lf 129755660517446) (lf 12147925125)) (node (lf 417835) (lf 7896125284738862252062) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 8265105215404137693238) (lf 1843297) (lf 1843297)) (node (lf 17249067201) (lf 8559964864919107715080) (lf 17249067201) (lf 17249067201))) (node (node (lf 303139) (lf 117653516124195) (lf 1153055658313941062) (lf 303139)) (node (lf 97926681115943860034904130) (lf 7822338313941447966760) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257863) (lf 117661971955796) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 114358605185036) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548871) (lf 3391803) (lf 7231862345302922264590) (lf 548871)) (node (lf 125906229469349) (lf 15033172035) (lf 125906229469349) (lf 125906229469349)) (node (lf 117661100425350) (lf 6641611587432091074604) (lf 117661100425350) (lf 117661100425350)) (node (lf 16175145189) (lf 1130485978969063432) (lf 16175145189) (lf 16175145189))) (node (node (lf 22541129293831) (lf 3285391) (lf 8707601875600417259542) (lf 22541129293831)) (node (lf 15772000427) (lf 7822203192758487072784) (lf 15772000427) (lf 15772000427)) (node (lf 53331750363153) (lf 8264952088618760306734) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 1130533258909286422) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6420178585566483398790) (lf 1144003925214478352) (lf 114360350015526) (lf 6420178585566483398790)) (node (lf 11363716796102272647188) (lf 8855211861385427648542) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510272597) (lf 112162266251316) (lf 6510272597) (lf 6510272597)) (node (lf 16577781975) (lf 1130512371275055172) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 1008901984982138926) (lf 17181868148) (lf 12282159239)) (node (lf 12685058221) (lf 7084324435803647606824) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 139650862661696) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 17180983304) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3162439) (lf 1107963581578018830) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1080987066810892384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 8855247897879028072492) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 1130537656016338952) (lf 1941613) (lf 1941613))) (node (node (lf 756683911430455428) (lf 3309943) (lf 8707745990788493377558) (lf 756683911430455428)) (node (lf 1062952877763674276) (lf 8855256889685120040976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 11677532206) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347153) (lf 140754334023716) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731956877) (lf 1080971123556745246) (lf 8560181054193896308774) (lf 9731956877)) (node (lf 31339772698647) (lf 7896017198347805163550) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 9371954894725486215220) (lf 1827027) (lf 1827027)) (node (lf 17181884660) (lf 1130537660177088582) (lf 17181884660) (lf 17181884660))) (node (node (lf 1302683) (lf 107214598111286) (lf 140753058463800) (lf 1302683)) (node (lf 17114341567) (lf 7084360464600666636328) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 14362001480) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 1153030365385375752) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 7305649324896429572116) (lf 13221568645)) (node (lf 1384489) (lf 8855148803294062952464) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 8855301941074556616748) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823917) (lf 16845488142) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3020038157) (lf 3539327) (lf 11006312484) (lf 3020038157)) (node (lf 131403384971431) (lf 8265060158517142978576) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 7896161322331974303790) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 2056248) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 1008898686447255592) (lf 15838576696) (lf 14161436819)) (node (lf 1107989974220161174) (lf 8265006123018195828766) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8523620447) (lf 7822338321638029361206) (lf 8523620447) (lf 8523620447)) (node (lf 1720444884026638398) (lf 140754334629998) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12819095695) (lf 954868679756480547) (lf 1153051260133146692) (lf 12819095695)) (node (lf 140750441922748) (lf 105564391079976) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 123158993305676) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 7674512144379207122956) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3228003) (lf 140747420925972) (lf 2617434119)) (node (lf 128104447385737) (lf 6715389541134645952528) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960629957) (lf 117659287601196) (lf 130306960629957) (lf 130306960629957)) (node (lf 110621361578709332567834670) (lf 1130537656821645332) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7527046280383705464964) (lf 89619861930000) (lf 1153029267752779812) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 7084306415907579953182) (lf 12148170899) (lf 12148170899)) (node (lf 7986667543) (lf 8855256909476329340980) (lf 7986667543) (lf 7986667543)) (node (lf 2023543) (lf 16846340214) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 954857684640038947) (lf 127557308317776) (lf 954862087049461892)) (node (lf 1548459) (lf 116558836432926) (lf 1548459) (lf 1548459)) (node (lf 17248821471) (lf 918839882200711232) (lf 17248821471) (lf 17248821471)) (node (lf 17248952513) (lf 7231862342004387381256) (lf 17248952513) (lf 17248952513))) (node (node (lf 1351843) (lf 131948912115747) (lf 9003056057440805912656) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 9371864816135868874792) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 123159664394326) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 140746884055052) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 91268994875406) (lf 1138821)) (node (lf 125905692565637) (lf 17046683715) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 7527055302971760164908) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461608) (lf 16845438984) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9740205138888510980100) (lf 3408241) (lf 8560036930209727168534) (lf 9740205138888510980100)) (node (lf 1417261) (lf 810727102596153360) (lf 1417261) (lf 1417261)) (node (lf 12396716465226405969936) (lf 7527091332868290822190) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1657386792662171752) (lf 1130538756467507222) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 783713206245908614) (lf 810737553727979550) (lf 135251071254566) (lf 783713206245908614)) (node (lf 103915996881045) (lf 783713201413275678) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549291054145634376) (lf 9371864822732938641460) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 140204310421687) (lf 1130531062973005892) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532435) (lf 864790095440904244) (lf 1071964470836232248) (lf 118208171532435)) (node (lf 4362592303) (lf 7895981175048344272936) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 9371900858127027437632) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 1098953083654176776) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 7674737325460087685134) (lf 1409359877)) (node (lf 96218610196615) (lf 1144046257687216240) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436416009) (lf 7527091331768779194412) (lf 5436416009) (lf 5436416009)) (node (lf 7584194661) (lf 1130484879725854732) (lf 7584194661) (lf 7584194661))) (node (node (lf 5033287691) (lf 3219847) (lf 1153030366324899862) (lf 5033287691)) (node (lf 1062952877763625100) (lf 105562780467216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 1080959575597318190) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919587536) (lf 882796796832153638) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114908697043081) (lf 783718705078321192) (lf 8707800042780114944038) (lf 114908697043081)) (node (lf 65424633258007) (lf 819741998432305182) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728715) (lf 7822284278442500816950) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 1044949473161969744) (lf 2089211) (lf 2089211))) (node (node (lf 19059081228) (lf 954870335600754742) (lf 7674737355146901635140) (lf 19059081228)) (node (lf 12819226783) (lf 7822230227550390878248) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 963886874261880904) (lf 15906709733) (lf 15906709733)) (node (lf 3162391) (lf 9002947931467330224136) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 7231871355800711905300) (lf 11074183301)) (node (lf 31338833174537) (lf 6641584550441164013584) (lf 31338833174537) (lf 31338833174537)) (node (lf 12248998395249496195084) (lf 954857684640268332) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1080994218402152620) (lf 140754333843470) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5167489029) (lf 116559171977283) (lf 127554355527716) (lf 5167489029)) (node (lf 855780147877691534) (lf 117657408552976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 8265105211006091182126) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679221) (lf 16845946950) (lf 7852679221) (lf 7852679221))) (node (node (lf 5704425491) (lf 783720904101576748) (lf 2097208) (lf 5704425491)) (node (lf 35737953558581) (lf 10603790366) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523603999) (lf 117659958689846) (lf 8523603999) (lf 8523603999)) (node (lf 141304358887615) (lf 7674476113383164837896) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1581215) (lf 1008913531800387648) (lf 8707800060372300988486) (lf 1581215)) (node (lf 614467) (lf 918826688061177896) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 8265096220299510841420) (lf 7986864231) (lf 7986864231)) (node (lf 3522847) (lf 7231862344203410636812) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 1153030366190682132) (lf 9597689991)) (node (lf 1044928033423917192) (lf 94567664025616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8117504253868195217548) (lf 7896161321232462676012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735783) (lf 747682760361295894) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1171471) (lf 9663963152) (lf 9076689887159191650340) (lf 1171471)) (node (lf 16308920467) (lf 7895963155152276619294) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 105565196386356) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 138001863180344) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650327047) (lf 1008900885470511148) (lf 135253889826896) (lf 30238650327047)) (node (lf 1564843) (lf 139648580960286) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942032) (lf 1080969471201968192) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3187075) (lf 91268592222216) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 963882476215304227) (lf 1153052360450097232) (lf 1351717)) (node (lf 954875284410613892) (lf 131952670539816) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266164902) (lf 139653010145376) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391789) (lf 9002947933666353479692) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 9529917454) (lf 1138823)) (node (lf 8412490009117514285188) (lf 1008922875703066708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 8264925065921484406828) (lf 5436416071) (lf 5436416071)) (node (lf 7315742763) (lf 891797947497889800) (lf 7315742763) (lf 7315742763))) (node (node (lf 9740205152083120300036) (lf 3178869) (lf 127553416003606) (lf 9740205152083120300036)) (node (lf 1351139264859291684) (lf 8855247882485865283600) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 132506252353681) (lf 8264961095818015064110) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107241) (lf 16845668388) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361898509) (lf 10603749406) (lf 936839987327336486) (lf 44531361898509)) (node (lf 846776247694688404) (lf 7895990176750040891422) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 189122443116616) (lf 131953475846196) (lf 189122443116616) (lf 189122443116616)) (node (lf 140204310192311) (lf 1130538759554515012) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782210711) (lf 12080144436) (lf 1098987168514752568) (lf 118209782210711)) (node (lf 4228309023) (lf 783718698971414568) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 9371954901322555981888) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 7674728314962298044424) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 1153035863346249742) (lf 2483134469)) (node (lf 100617059360903) (lf 6420178585559972954128) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772262603) (lf 8855256905078282829868) (lf 15772262603) (lf 15772262603)) (node (lf 7315693645) (lf 85221546852364) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476787339) (lf 3441021) (lf 91270471270436) (lf 11476787339)) (node (lf 61026049810447) (lf 918813493921644560) (lf 61026049810447) (lf 61026049810447)) (node (lf 8929188018558074372242) (lf 7896125293534955274286) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 936839992360697894) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 819747502097350696) (lf 9076843010646034153510) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8264961087021922041886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 918834384642572342) (lf 1663131) (lf 1663131)) (node (lf 25502318700) (lf 140751448268880) (lf 25502318700) (lf 25502318700))) (node (node (lf 1302559) (lf 1080963977066709046) (lf 8707800059272789360708) (lf 1302559)) (node (lf 1581121) (lf 9371756729744811786280) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1008923970718318664) (lf 16443613413) (lf 16443613413)) (node (lf 3326231) (lf 9076842994153359736840) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3375457) (lf 108861583835156) (lf 1105927)) (node (lf 57728185999397) (lf 7527028265980833103888) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724082829) (lf 1144008871808401452) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994217999302828) (lf 10403086356) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112709673787531) (lf 774698303698001936) (lf 17181212708) (lf 112709673787531)) (node (lf 1071961176664227982) (lf 8855391997673941401616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098995421161226388) (lf 9371954891426951331886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662549) (lf 16846225512) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182981059645083369476) (lf 864785697394393132) (lf 134153572876356) (lf 10182981059645083369476)) (node (lf 1405154423445291048) (lf 1080950779504295966) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 17114587351) (lf 7896161326730020814902) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099197104318) (lf 1152999579059339272) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1843345) (lf 1597512) (lf 8781695123058330501190) (lf 1843345)) (node (lf 1663171) (lf 1008898681950765096) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 9371909871923351961676) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 7674593209172499939340) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 1153049057888632852) (lf 10134610055)) (node (lf 3154485291) (lf 8855211853688846254096) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 8265105209906579554348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 85222217941014) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25840603766799) (lf 954842291477438480) (lf 9076843009546522525732) (lf 25840603766799)) (node (lf 64324987412517) (lf 6420241643651337650206) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804653068439) (lf 9371810779537410097204) (lf 135804653068439) (lf 135804653068439)) (node (lf 13798700558169410289718) (lf 138004279394360) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10256777044238822162438) (lf 95662343831587) (lf 17181769832) (lf 10256777044238822162438)) (node (lf 1466523) (lf 8265105202209998159902) (lf 1466523) (lf 1466523)) (node (lf 942183) (lf 7896125303430559924288) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 1153012773199069192) (lf 3260675) (lf 3260675))) (node (node (lf 88253503491431971867082756) (lf 1080976068271767587) (lf 1153056760107286632) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 8855392010868080934952) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 9371909876321398472788) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424565) (lf 6051198666989325418510) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 6125057700878335901710) (lf 155653)) (node (lf 95119098552453) (lf 14362001443) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 8855446054063609479208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960214593576) (lf 9372026976508780085344) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13356032135) (lf 3162479) (lf 7231862349700968775702) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 783705504831881232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 9372026947921477763116) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788341934) (lf 1130512368188047382) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 96216999387271) (lf 1008913528579162128) (lf 11140530214) (lf 96216999387271)) (node (lf 64324987297813) (lf 7822194193255813709854) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108003719927611542) (lf 1008905279020531764) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783975) (lf 138005219033144) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546503) (lf 954858784151855150) (lf 134156391448686) (lf 10671546503)) (node (lf 9224227824150015983770) (lf 9372026940224896368670) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 117660629778496) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 127552476479496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3260741) (lf 135249460641806) (lf 1335435)) (node (lf 30239724199943) (lf 1008923977362178134) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436416069) (lf 98967589650476) (lf 5436416069) (lf 5436416069)) (node (lf 16040943819) (lf 1130531058946473992) (lf 16040943819) (lf 16040943819))) (node (node (lf 92918464454789) (lf 3162487) (lf 1107967979624529942) (lf 92918464454789)) (node (lf 130304812884133) (lf 100065222246416) (lf 130304812884133) (lf 130304812884133)) (node (lf 131956429430928) (lf 8265006131814288850990) (lf 131956429430928) (lf 131956429430928)) (node (lf 141303419363537) (lf 1130537657895387172) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1225023080250851336) (lf 1008893184392323102) (lf 8560172046994641551398) (lf 1225023080250851336)) (node (lf 1098981675319459988) (lf 810734799177547806) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810635) (lf 9371900851529957670964) (lf 1810635) (lf 1810635)) (node (lf 17248985321) (lf 1044943975603830854) (lf 17248985321) (lf 17248985321))) (node (node (lf 1237129) (lf 1144013272338382900) (lf 1107999865461932088) (lf 1237129)) (node (lf 12953575607) (lf 8264925063722461151272) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 1008918473160097864) (lf 7047258149) (lf 7047258149)) (node (lf 3326223) (lf 7674737322161552801800) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 8559964871516177481748) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 7526983229984559317008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162635) (lf 7822284272944942678060) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057873069) (lf 698140415144149006) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3020005387) (lf 3383707) (lf 8707610890496253411364) (lf 3020005387)) (node (lf 11142328850567594852366) (lf 1143993478645612560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852433429) (lf 123156980039726) (lf 7852433429) (lf 7852433429)) (node (lf 16443662515) (lf 140748629696550) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 954870334661230632) (lf 13288128568) (lf 14161191059)) (node (lf 135801968320663) (lf 105563719991326) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160135106764) (lf 1080963973643829302) (lf 123160135106764) (lf 123160135106764)) (node (lf 1720444884563640414) (lf 140753058881640) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1288081174635470862) (lf 12886237248) (lf 8707908145663846449220) (lf 1288081174635470862)) (node (lf 21475369016) (lf 8855256902879259574312) (lf 21475369016) (lf 21475369016)) (node (lf 15369543845) (lf 1144046255204073544) (lf 15369543845) (lf 15369543845)) (node (lf 3490077) (lf 1153055654153191432) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3539297) (lf 17181081620) (lf 1543626759)) (node (lf 92919941079177) (lf 9371702673355143708688) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 8855355984270085161004) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574767) (lf 1130512368053829652) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552835717) (lf 878301992559493136) (lf 7305793448880598712356) (lf 112711552835717)) (node (lf 7717953587) (lf 6420223629252828135454) (lf 7717953587) (lf 7717953587)) (node (lf 5839151127) (lf 7822239241346715402292) (lf 5839151127) (lf 5839151127)) (node (lf 16443416757) (lf 16375832692) (lf 16443416757) (lf 16443416757))) (node (node (lf 14295408773) (lf 918828887084392492) (lf 130855172161606) (lf 14295408773)) (node (lf 172627486720042) (lf 8265060166213724373022) (lf 172627486720042) (lf 172627486720042)) (node (lf 193520556818512) (lf 8855446061760190873654) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304358904033) (lf 8707538817509052563464) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 319523) (lf 117653516124227) (lf 1153056757825585222) (lf 319523)) (node (lf 97926090784102505085681668) (lf 7896125290236420390952) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 123159530176596) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 17181016076) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3506491) (lf 7305649321597894688782) (lf 548875)) (node (lf 125905424130181) (lf 15033983072) (lf 125905424130181) (lf 125905424130181)) (node (lf 126457193447558) (lf 6715398563727063498796) (lf 126457193447558) (lf 126457193447558)) (node (lf 132506789388457) (lf 1130493675550572552) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 40133315338247) (lf 3309935) (lf 1153011674626949142) (lf 40133315338247)) (node (lf 11745452171) (lf 8855220860888101011472) (lf 11745452171) (lf 11745452171)) (node (lf 62127843385361) (lf 9371756733043346669614) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946257) (lf 1071941933532561430) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 711647915559436422) (lf 1144021517400522768) (lf 127554489745446) (lf 711647915559436422)) (node (lf 99517816152213) (lf 9371720695450234617886) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167561) (lf 7896125296833490157620) (lf 5839167561) (lf 5839167561)) (node (lf 16577781943) (lf 936856485035114564) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 1008913530592428078) (lf 17181884534) (lf 14429642887)) (node (lf 105565801316524) (lf 774711499716657192) (lf 105565801316524) (lf 105565801316524)) (node (lf 1892547) (lf 7896161332227578953792) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 882780298319167496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 140747018272782) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 1080987068958376032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899512329) (lf 9371756731943835041836) (lf 4899512329) (lf 4899512329)) (node (lf 7584194667) (lf 1130538755527983112) (lf 7584194667) (lf 7584194667))) (node (node (lf 1006739467) (lf 3342711) (lf 1153029266813255702) (lf 1006739467)) (node (lf 1062944631225090188) (lf 9371765723749927010320) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839151123) (lf 954858784151896110) (lf 5839151123) (lf 5839151123)) (node (lf 141303419314385) (lf 11141341222) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114908697059465) (lf 1144003926154002462) (lf 9002902911963730853926) (lf 114908697059465)) (node (lf 65424767508519) (lf 8264952079822667284510) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827019) (lf 9372026952319524274228) (lf 1827019) (lf 1827019)) (node (lf 16510779624) (lf 1130538759688732742) (lf 16510779624) (lf 16510779624))) (node (node (lf 1269907) (lf 12214362166) (lf 1099008059235991608) (lf 1269907)) (node (lf 12819292335) (lf 810740296735686696) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 15033172040) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 8560226073697495678984) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 8560027921910960783380) (lf 10000375941)) (node (lf 31338833174565) (lf 9371657637358869921808) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162573) (lf 9371810775139363586092) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 85221681070094) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5167521805) (lf 94568939282476) (lf 107763145932836) (lf 5167521805)) (node (lf 131403384971407) (lf 8855355968876922372112) (lf 131403384971407) (lf 131403384971407)) (node (lf 117112149942421) (lf 8265096203806836424750) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 13154607172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 1008913530189774888) (lf 15972810808) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 8855301933377975222302) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338079) (lf 8265060179407863906358) (lf 6510338079) (lf 6510338079)) (node (lf 14093884494345342271550) (lf 140754334679156) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14966579343) (lf 954868679756505152) (lf 1153055658179723332) (lf 14966579343)) (node (lf 1597507) (lf 7822284270745919422504) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 131955086458956) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 7674521151578461880332) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3260771) (lf 7674728321559367811092) (lf 4764917767)) (node (lf 92919873962120) (lf 7084324422609508073488) (lf 92919873962120) (lf 92919873962120)) (node (lf 121509793800333) (lf 123156845821996) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143666995246) (lf 1130538756333289492) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 918828891648401546) (lf 107212047974416) (lf 8560181053094384680996) (lf 918828891648401546)) (node (lf 16308936883) (lf 756691603649003550) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 9371765743541136310324) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975260759) (lf 2097307) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1237015) (lf 954857689941966892) (lf 129756331606096) (lf 1237015)) (node (lf 1548443) (lf 117658348077086) (lf 1548443) (lf 1548443)) (node (lf 15101305041) (lf 12885491776) (lf 15101305041) (lf 15101305041)) (node (lf 17248821441) (lf 7305649318299359805448) (lf 17248821441) (lf 17248821441))) (node (node (lf 1368227) (lf 139651063988296) (lf 9076843033735778336848) (lf 1368227)) (node (lf 125908377247941) (lf 116559507521576) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781959) (lf 131955757547606) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 7674728317161321299980) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 7305658328797149446158) (lf 1204357)) (node (lf 125906229436549) (lf 963886874261880867) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528773) (lf 95669054717996) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 137997836550152) (lf 1925227) (lf 1925227))) (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 10066788374) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 7527082309176361648144) (lf 59926403964941) (lf 59926403964941)) (node (lf 132506252353741) (lf 100067235512366) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662171728) (lf 140754333909014) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 783713206178758790) (lf 819744752982736926) (lf 17181229094) (lf 783713206178758790)) (node (lf 134702859460773) (lf 7527055295275178770462) (lf 134702859460773) (lf 134702859460773)) (node (lf 189122443133012) (lf 116560312827956) (lf 189122443133012) (lf 189122443133012)) (node (lf 135805995245751) (lf 1130533261996294212) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782145171) (lf 98966985834548) (lf 1098986069003108408) (lf 118209782145171)) (node (lf 4362592287) (lf 8264916056523206393896) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 8265105220901695832128) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 1107960283043135496) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 8560181040999756775438) (lf 2483101701)) (node (lf 127005338443943) (lf 1144046259834699888) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874249) (lf 100067101294636) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194637) (lf 738675560435449868) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 3375485) (lf 8560226081394077073430) (lf 9597722763)) (node (lf 1433647) (lf 7822284257551779889168) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 1144009971320029230) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731837136) (lf 1130511269750145062) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14026940557) (lf 810740295393411107) (lf 1153035864956862502) (lf 14026940557)) (node (lf 65424633159703) (lf 7527091324072197799966) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 8265006136212335362102) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 1130531063778312272) (lf 2056435) (lf 2056435))) (node (node (lf 2326548) (lf 1008906378532012067) (lf 8560181070686570725444) (lf 2326548)) (node (lf 17114325167) (lf 7896017203845363302440) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 1008922871206674504) (lf 16443580645) (lf 16443580645)) (node (lf 3211543) (lf 9076734907762302648328) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 7305658332095684329492) (lf 13221666949)) (node (lf 57728185999399) (lf 6715371526736136437776) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124497688531386380) (lf 963864884029227052) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8855504637150434525356) (lf 1130493676355878932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5167751181) (lf 734173610343907344) (lf 129753378816036) (lf 5167751181)) (node (lf 1071961176664260774) (lf 123154966773776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364932) (lf 8855401021365870575662) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852564533) (lf 13959913552) (lf 7852564533) (lf 7852564533))) (node (node (lf 3556941829) (lf 810742501865848876) (lf 108864805060676) (lf 3556941829)) (node (lf 31339772813353) (lf 954849988058873886) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101321431) (lf 123157516910646) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099734106334) (lf 1152998479547695112) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1843359) (lf 112155286896707) (lf 8781587036667273412678) (lf 1843359)) (node (lf 680003) (lf 11274879016) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 9371900864724097204300) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 7305649320498383061004) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 8560226080294565445652) (lf 10134560903)) (node (lf 127554691580040) (lf 7822194185559232315408) (lf 127554691580040) (lf 127554691580040)) (node (lf 8707800064226900869260) (lf 8265096202707324796972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192058031) (lf 1130494776001740822) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 17043571204107) (lf 9664225296) (lf 1153030367264423972) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 8264898036627138740254) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164759) (lf 7822284277342989189172) (lf 135804116164759) (lf 135804116164759)) (node (lf 65427854778423) (lf 108862053597240) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 47830836371463) (lf 1008913530458210348) (lf 17181573200) (lf 47830836371463)) (node (lf 1564827) (lf 8265096195010743402526) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 1144019866924679232) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 7305658325498614562824) (lf 3195139) (lf 3195139))) (node (node (lf 29140078370853) (lf 963882476215304259) (lf 1153055658985029712) (lf 29140078370853)) (node (lf 1026932878448541828) (lf 139649252048936) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 139654083887216) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 1153035863212032012) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 107761669537806) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1008922877850550356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 8855220876281263800364) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960523) (lf 1130512367248523272) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731907719) (lf 3195253) (lf 135249997512726) (lf 9731907719)) (node (lf 1351139264859291660) (lf 9371756716550672252944) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 131956429430988) (lf 8855256906177794457646) (lf 131956429430988) (lf 131956429430988)) (node (lf 141303419363565) (lf 137999715598372) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 44531361898505) (lf 13087522846) (lf 1044926379994841126) (lf 44531361898505)) (node (lf 1098981675319574692) (lf 8264925058224903012382) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778315) (lf 139650057355316) (lf 778315) (lf 778315)) (node (lf 9372058511608756486326) (lf 140750642962500) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782145159) (lf 954870335466537012) (lf 1107994367903711288) (lf 118209782145159)) (node (lf 8523341879) (lf 7527055300772736909352) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 9372026958916594040896) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 8560172030501967134728) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 1153049057485979662) (lf 4630618117)) (node (lf 127005875364007) (lf 6641539514444890226704) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980235) (lf 9371765739143089799212) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 1130531059214909452) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624270987) (lf 3473789) (lf 747687701855387684) (lf 13624270987)) (node (lf 61026049777679) (lf 9664266256) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 8265060175009817395246) (lf 1744981) (lf 1744981)) (node (lf 7986896947) (lf 1130531060959739942) (lf 7986896947) (lf 7986896947))) (node (node (lf 1543675923) (lf 864783498371137576) (lf 1153049059096592422) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 8855256897381701435422) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956932425629850) (lf 12214403126) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3113076) (lf 140754334384208) (lf 3113076) (lf 3113076))) (node (node (lf 52228882882575) (lf 1080971125167358006) (lf 8781587035567761784900) (lf 52228882882575)) (node (lf 175926223028280) (lf 819747495990444072) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676933) (lf 1080981565829988424) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 1153049057083326472) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 114359142055956) (lf 1006706695)) (node (lf 57727112224777) (lf 92368640737296) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 112161729380396) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 16845537300) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 774708755769425936) (lf 882795691481956388) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 9371900831738748370960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 9372026949020989390894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662517) (lf 15838961772) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147925139) (lf 94568939323436) (lf 17181474884) (lf 12147925139)) (node (lf 1405158271937331240) (lf 1144001175227007006) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 14967038111) (lf 8265096208204882935862) (lf 14967038111) (lf 14967038111)) (node (lf 9408965512754617893054) (lf 8707529810309797806088) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1843393) (lf 116559171977288) (lf 9003056051943247773766) (lf 1843393)) (node (lf 1728707) (lf 1080956277062434856) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 8855446073854818779212) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 1153012773467504652) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 1153055654958497812) (lf 11208351879)) (node (lf 3020251147) (lf 9371720687753653223440) (lf 3020251147) (lf 3020251147)) (node (lf 1712209) (lf 8855401020266358947884) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374758) (lf 137998776074262) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 25840603750411) (lf 954870333050617872) (lf 1153049058962374692) (lf 25840603750411)) (node (lf 64324987412501) (lf 6715389548831227346974) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 918833285130944564) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086115580952630) (lf 138004547862584) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 84023517546408279781031942) (lf 95668450951214) (lf 130857722298476) (lf 84023517546408279781031942)) (node (lf 2056371) (lf 8855401012569777553438) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 8265060184905422045248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 9127264264) (lf 3285391) (lf 3285391))) (node (node (lf 88255274378863047984037892) (lf 1144026466477916236) (lf 1153055660864077932) (lf 88255274378863047984037892)) (node (lf 56630687883271) (lf 9371900844932887904296) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282160193960349040680) (lf 9372026969911710318676) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359031) (lf 6124985643284297842702) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155655) (lf 3309881) (lf 90169483231246) (lf 155655)) (node (lf 125905692598437) (lf 14362001475) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044231) (lf 9371954888128416448552) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175145191) (lf 1130480481410842632) (lf 16175145191) (lf 16175145191))) (node (node (lf 7305658333200028598407) (lf 3211631) (lf 7305649325995941199894) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 7527055287578597376016) (lf 11745468587) (lf 11745468587)) (node (lf 53331750395921) (lf 6715425586424339398702) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712696983726) (lf 936833944711200790) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96217938911371) (lf 1080953530431176720) (lf 107763280150566) (lf 96217938911371)) (node (lf 11363446580124630417428) (lf 7895981169550786134046) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1108007568553853078) (lf 1080962874132201524) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114783959) (lf 17181925432) (lf 17114783959) (lf 17114783959))) (node (node (lf 12282224791) (lf 954870335063883822) (lf 17181818990) (lf 12282224791)) (node (lf 12953559221) (lf 6641602578033813061672) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 123158187999296) (lf 1876131) (lf 1876131)) (node (lf 3416479) (lf 134149546344456) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3293509) (lf 17181032462) (lf 1597579)) (node (lf 56628540203047) (lf 1080981571400237142) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 7822230229749414133804) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 1130533257969762312) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342520453) (lf 3252619) (lf 140747555143702) (lf 11342520453)) (node (lf 130303739076749) (lf 7822239221555506102288) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898653840) (lf 9371810776238875213870) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 141303419347177) (lf 1130538757407031332) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1225023080250834952) (lf 1008893184392585246) (lf 8707745999584586399782) (lf 1225023080250834952)) (node (lf 1499191) (lf 7527082316872943042590) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 8265105214304626065460) (lf 2056413) (lf 2056413)) (node (lf 140753999134952) (lf 1130531063107223622) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1220745) (lf 864791194952532022) (lf 140751447654456) (lf 1220745)) (node (lf 12953575599) (lf 9371729708147047514152) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 1080976068271767624) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 8560181037701221892104) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 90169885884436) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 86871082516496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710733) (lf 7896071249239915102252) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307900154029) (lf 747682759824424974) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167489035) (lf 3408255) (lf 9002758795676143108132) (lf 5167489035)) (node (lf 11142328850567594819598) (lf 112159850332176) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135043605) (lf 131953073193006) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 140754334040102) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 963877533915988008) (lf 13959299128) (lf 12013723795)) (node (lf 855784546461073558) (lf 7822284265248361283614) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826911) (lf 1144014369366540342) (lf 1826911) (lf 1826911)) (node (lf 1720444884563640382) (lf 1130537662727225452) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10671546511) (lf 12885450816) (lf 1153049061109858372) (lf 10671546511)) (node (lf 17248559295) (lf 9371765736944066543656) (lf 17248559295) (lf 17248559295)) (node (lf 9003074085041038983332) (lf 116561923440716) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522845) (lf 1153056753664835592) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 882786895388934164) (lf 2617368583)) (node (lf 128104447402149) (lf 6420241635954756255760) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510062301325) (lf 9371864818334892130348) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438324271) (lf 1130531059751780372) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 774698310208405636) (lf 864780748316999696) (lf 8707745998485074772004) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 6641584558137745408030) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7986667591) (lf 7896026217641687826484) (lf 7986667591) (lf 7986667591)) (node (lf 134705544077493) (lf 16846323828) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14295670933) (lf 918841537910636588) (lf 135253218738246) (lf 14295670933)) (node (lf 1564861) (lf 8855355976573503766558) (lf 1564861) (lf 1564861)) (node (lf 141302345490641) (lf 9371954895824997842998) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358904001) (lf 1153003977105915912) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 352291) (lf 117660831105096) (lf 8707908152260916215888) (lf 352291)) (node (lf 97926681079912863791333380) (lf 8265060171711282511912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 131955623329876) (lf 16577847527) (lf 16577847527)) (node (lf 3457321) (lf 882782497342423052) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 8560027918612425900046) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 16107044899) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 7084333445201925619756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241449) (lf 1130494775062216712) (lf 15638241449) (lf 15638241449))) (node (node (lf 40134926016521) (lf 3342703) (lf 91269531746326) (lf 40134926016521)) (node (lf 15772016811) (lf 9371729694952907980816) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192721) (lf 7084369475098456277038) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913489) (lf 1130537656955863062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 783705509597364358) (lf 756694358199435294) (lf 130853024677926) (lf 783705509597364358)) (node (lf 134702322573477) (lf 6715398556030482104350) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510272585) (lf 8265060178308352278580) (lf 6510272585) (lf 6510272585)) (node (lf 16577650871) (lf 1130517868833275972) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 1144009973803499566) (lf 891820483057057848) (lf 14429905047)) (node (lf 1564735) (lf 7527046293573482151976) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 8265096213702441074752) (lf 1892515) (lf 1892515)) (node (lf 3383707) (lf 891787497708126216) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3227975) (lf 7674728318260832927758) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1144037459110920227) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 7084369473998944649260) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 140747891343368) (lf 7315742797) (lf 7315742797))) (node (node (lf 2885787659) (lf 3449251) (lf 8560181045397803286550) (lf 2885787659)) (node (lf 1062952877763674252) (lf 864770298124697616) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430150867) (lf 963865983540854830) (lf 14430150867) (lf 14430150867)) (node (lf 9445818464107210014928) (lf 16845684774) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14026940559) (lf 774711505823563816) (lf 1153030367398641702) (lf 14026940559)) (node (lf 65424767508503) (lf 8855247890182446678046) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056415) (lf 864791188845625398) (lf 2056415) (lf 2056415)) (node (lf 17181884648) (lf 140750777180230) (lf 17181884648) (lf 17181884648))) (node (node (lf 1269899) (lf 954863187500105782) (lf 140753326932024) (lf 1269899)) (node (lf 12819292319) (lf 7527082322370501181480) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 16107044936) (lf 7852564517) (lf 7852564517)) (node (lf 3195157) (lf 8707800026287440527368) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3293529) (lf 91269397528596) (lf 11074117765)) (node (lf 22542605918217) (lf 6346436645261274316816) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 918828887084433452) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 1130531059349127182) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42334217707533) (lf 98966985793588) (lf 108862657576996) (lf 42334217707533)) (node (lf 105015105872015) (lf 9371864802941729341456) (lf 105015105872015) (lf 105015105872015)) (node (lf 134705007206597) (lf 8855392014166615818286) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 16845930564) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1144006675268616232) (lf 16375513144) (lf 1220629)) (node (lf 1107989974220062870) (lf 9371810767442782191646) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523604055) (lf 9371864823832450269238) (lf 8523604055) (lf 8523604055)) (node (lf 141304358953199) (lf 76974940848136) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8191210140077751713934) (lf 954870336271843392) (lf 1153056757691367492) (lf 8191210140077751713934)) (node (lf 565315) (lf 8265006128515753967656) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 139651667968076) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 1153003977374351372) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 1153029266679037972) (lf 4765048839)) (node (lf 127554691580068) (lf 774698305577123856) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886822541) (lf 131952938975276) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735787) (lf 140754333892628) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918828891447050372) (lf 918813493921341456) (lf 8707755005684329529380) (lf 918828891447050372)) (node (lf 12282388627) (lf 7527028273677414498334) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 864790089333997620) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260727) (lf 2097403) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 30238650327059) (lf 954870334929666092) (lf 130855843250256) (lf 30238650327059)) (node (lf 2056381) (lf 123155906297886) (lf 2056381) (lf 2056381)) (node (lf 17248821469) (lf 954868679756546112) (lf 17248821469) (lf 17248821469)) (node (lf 1157564758318907584) (lf 8707601867903835865096) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1400995) (lf 13690830883) (lf 1153049061915164752) (lf 1400995)) (node (lf 117111747289221) (lf 117659019165736) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 139652339056726) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 7674737324360576057356) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 8560036925811680657422) (lf 1335429)) (node (lf 6641602578041397330052) (lf 963886879429279828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 7822203208151649861676) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 882790748243132424) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205152082650513412) (lf 3482023) (lf 108861718052886) (lf 9740205152082650513412)) (node (lf 59926403915789) (lf 98965710602256) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085556881) (lf 7822239238048180518958) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792662138960) (lf 747687708499165220) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1187857) (lf 918821190502998046) (lf 882796790993584166) (lf 1187857)) (node (lf 134702859460757) (lf 95668115193886) (lf 134702859460757) (lf 134702859460757)) (node (lf 189121772027976) (lf 117659824472116) (lf 189121772027976) (lf 189121772027976)) (node (lf 140204310323415) (lf 1130534361507938372) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100615985488007) (lf 918833290969448500) (lf 1107993268392067128) (lf 100615985488007)) (node (lf 8523358271) (lf 9371720700947792756776) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 8855401031261475225664) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 140746615619592) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 8781541969884674048014) (lf 4630585349)) (node (lf 100616656707719) (lf 6198817656675055681552) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047028745) (lf 7822239236948668891180) (lf 7047028745) (lf 7047028745)) (node (lf 7584194605) (lf 10403020812) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 3391869) (lf 1153035863883120662) (lf 11476770955)) (node (lf 25841409253391) (lf 8855301925681393827856) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 112161863598126) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731804368) (lf 891803996086911014) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14026940553) (lf 810740302842593320) (lf 8707908129171172032550) (lf 14026940553)) (node (lf 93694038668630720082395158) (lf 100066161770526) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 8855301946572114755638) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 1098992668690514000) (lf 2056427) (lf 2056427))) (node (node (lf 2326540) (lf 1008906383028650038) (lf 1153030369411907652) (lf 2326540)) (node (lf 17114325151) (lf 8264952085320225423400) (lf 17114325151) (lf 17114325151)) (node (lf 15638241477) (lf 1080980466318344264) (lf 15638241477) (lf 15638241477)) (node (lf 3277079) (lf 1153035862943596552) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 8560036929110215540756) (lf 13221798021)) (node (lf 57727112241161) (lf 7084306408210998558736) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 1008900880974020652) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218401956012) (lf 747682760227078164) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 81000834017446539126980612) (lf 878288798419763216) (lf 130852890460196) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 131951059927056) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990909030104334484) (lf 9371909855430677545006) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852433461) (lf 16846028880) (lf 7852433461) (lf 7852433461))) (node (node (lf 5704425477) (lf 819749701120606252) (lf 114362363281476) (lf 5704425477)) (node (lf 35737953558569) (lf 963857187447832606) (lf 35737953558569) (lf 35737953558569)) (node (lf 17114603743) (lf 131953610063926) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099734106302) (lf 78074452492296) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15100797073) (lf 112163272884296) (lf 9002947965552190685254) (lf 15100797073)) (node (lf 1614019) (lf 954855485617012776) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 8265105227498765598796) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 1153011673955860492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3260777) (lf 9002947938064399990804) (lf 11208302727)) (node (lf 127554691563656) (lf 7895981161854204739600) (lf 127554691563656) (lf 127554691563656)) (node (lf 8707854109071898132620) (lf 8855392013067104190508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735727) (lf 10403102742) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 17043571204103) (lf 954842291477176336) (lf 8707908128071660404772) (lf 17043571204103)) (node (lf 1482805) (lf 8855193846986918133790) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 8265006135112823734324) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798732086116386390102) (lf 138001997414456) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47832447049751) (lf 1144008874291871788) (lf 129757942218856) (lf 47832447049751)) (node (lf 2056383) (lf 8855392005370522796062) (lf 2056383) (lf 2056383)) (node (lf 942181) (lf 112163071557696) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 7674593206973476683784) (lf 3219847) (lf 3219847))) (node (node (lf 29139809902597) (lf 1008918477656555596) (lf 1153056758496673872) (lf 29139809902597)) (node (lf 1026937276495052932) (lf 7896161319033439420456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731139051561) (lf 8265105231896812109908) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359023) (lf 1153049057351761932) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 108861181181966) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1080980466318344259) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 9371729710346070769708) (lf 7047028807) (lf 7047028807)) (node (lf 16040960235) (lf 936833943771676680) (lf 16040960235) (lf 16040960235))) (node (node (lf 92918464454791) (lf 3228021) (lf 17181098006) (lf 92918464454791)) (node (lf 95119232770189) (lf 7084369458605781860368) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329734800) (lf 9371765740242601426990) (lf 123159329734800) (lf 123159329734800)) (node (lf 132507192107217) (lf 1130511269615927332) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44531361882121) (lf 954852741804097566) (lf 1098969576328593446) (lf 44531361882121)) (node (lf 1098981675319574676) (lf 8855220868584682405918) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 190221820510282) (lf 7896161325630509187124) (lf 190221820510282) (lf 190221820510282)) (node (lf 17249001717) (lf 140754334285892) (lf 17249001717) (lf 17249001717))) (node (node (lf 7896026205551422750854) (lf 963869287243235380) (lf 140750776483896) (lf 7896026205551422750854)) (node (lf 4228243487) (lf 95668786282536) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 13690830920) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 8707745983091911983112) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 6051207677487115059220) (lf 2483200005)) (node (lf 127005338427527) (lf 6715326490739862650896) (lf 127005338427527) (lf 127005338427527)) (node (lf 15772246155) (lf 864785691287486508) (lf 15772246155) (lf 15772246155)) (node (lf 7315497005) (lf 1130537656284774412) (lf 7315497005) (lf 7315497005))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7231871364596804927524) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 954842291477479440) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852433491) (lf 9371864819434403758126) (lf 7852433491) (lf 7852433491)) (node (lf 7718199347) (lf 1130537658029604902) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 92369916067880) (lf 1153051258119880742) (lf 3422724115)) (node (lf 100617327796375) (lf 9371765731446508404766) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 954863182198407222) (lf 15101305045) (lf 15101305045)) (node (lf 3113068) (lf 1130533264412213352) (lf 3113068) (lf 3113068))) (node (node (lf 1288063580368977934) (lf 1144014371850010678) (lf 9002947964452679057476) (lf 1288063580368977934)) (node (lf 175926223028280) (lf 100066832859176) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 1144031961552699464) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 9003074032256896827400) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 127553281785876) (lf 1543577607)) (node (lf 57728185999369) (lf 7822176171160722800656) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713566560397) (lf 7822338316140471222316) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 85222083723284) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 95117487743109) (lf 783715955024183312) (lf 891802890870915108) (lf 95117487743109)) (node (lf 1466419) (lf 8855401004873196158992) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 819754093060210740) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 134706483601589) (lf 16846258284) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14295408787) (lf 107213927022636) (lf 114362497499206) (lf 14295408787)) (node (lf 1405158271937314856) (lf 112160789856286) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 17114587295) (lf 8855392018564662329398) (lf 17114587295) (lf 17114587295)) (node (lf 17249067249) (lf 1153002877594271752) (lf 17249067249) (lf 17249067249))) (node (node (lf 123158188507280) (lf 116553870278723) (lf 1153049061244076102) (lf 123158188507280)) (node (lf 1613893) (lf 1144006672785145896) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 9371954907919625748556) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 9395699724) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 6125057705276382412822) (lf 13355835527)) (node (lf 7181017131) (lf 6641611572038928285712) (lf 7181017131) (lf 7181017131)) (node (lf 53331750395977) (lf 9371909854331165917228) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017710) (lf 882790749182656534) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 25840603750407) (lf 963849490866397200) (lf 1153051257985663012) (lf 25840603750407)) (node (lf 31339638464533) (lf 7084324430306089467934) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951430) (lf 12080185396) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783987) (lf 138004682096696) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546515) (lf 918829986596020270) (lf 134156257230956) (lf 10671546515)) (node (lf 1400987) (lf 9371909846634584522782) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 8855355995265201438784) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 107761266884616) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414891845003001860) (lf 14227767331) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504451858498) (lf 8265105207707556298792) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 108807456308923179341512744) (lf 8855446079352376918102) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424567) (lf 7305577264003856629774) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p38571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf64045808d022e018402e805b209e102c26192af221a417c80c910f09c23ff295cd015100521363be884d0a2d1d76399875c86bb0d74954c3bb03bd1ebe44588048017017c031800b212e017c030866b211d002e08f80630f5e457c03080630f5e002c884516387ae07ac02b802c91470f5c2db88a307ee40de257853c89eb0c3c18a838480171ebc08b806300ba002c959901e80171ebc031805d0016407a004c2ff0011002e16882c9056a002a22cc4630c51002600480010b96169481b400b80c61ebc8a281a120b611648aa83d722ca3b4c0e381ed064e022c04681170182016c08692b50026008c0cf800b0b6e179445183f507ee091c23184af09b2099c8b18629219e0ab42cd82ff052e1b7c610400b89c2018c1eb8ed31da20c9c044805b22c2172c27a92790ad213ec8b3800b22c616f423184a307f21a2425e86032552145a93cd2790a7913d61eb84f5095e459c00591630b7a118c1fc527989c20f5c0f685230ada118427f84a30bde1a24123860304ee21dc2e2877d07f2213425e8516914715b4230849e8f5f19ac22c811700c2017402d840b87b2441c75690131d5e071c08692b50f1e102c009857f09f213cc1fa83f70a8614f2003c00700021eba3c0c781114540de30081ff110b405443a48678b8a015c1fa466b80b64a82005c5d3001600242cf868b0c2e1804439877310ce22142be86ef0cd53ffe42c88269ffb17a4208445988b20c9c02f80631ffa425c19384591ffa017c030805b10fe423a7fec11703423ff49598ffea033130c93c47af82b61ebc28b50179096405645987d69fff022c046806100c6017402d90151ffe07b412484c30bd6179481b905f20693ff602d887f07b2022c046811700c2017402d800b00024abc9598ffd202e130c2d1905f07d2406441185e90eee104442584e10a2d4ace0e38110a55f178c3c747dd82860e123c2c7850fb902fe0d780bea0bf002c00085a30b964aca22cc459255e417c08b81d5093d4abe08f92aea567180493883e8a4f3033493c52af80c2018c02d92aea0bf1164045808d022e017c030806300ba016c24f92a30ae215b42b481a122d2016c1ec840b0f1e178c82f52a990ee49ce445884ca0bf045c27084fd09e6033402d92b320be49cc29e92a9256b02f4086505fa0be130c93c4459a56a116295bc3d908154ad602f806100c6017402d92a3038e062480f928d2025116606584588f1f0f642064459823e03043c7808d022e0184031805b255e016c031806100be017495192b30a8215c42b48c51256e0a1c22c92b524b54a8e84b83d925454ade030806300b645a41ec840d081617c42798eaf0a794ad6031805b06ce0dbc9239169081a17a42f882d48f1f1e3c945c11703bd1e3e0e981170182047c94580cb019a1e3a939d2731dd54ace9378e48a5570c3c2e186c50dd11f26102802c8f1f0174031805f03ba018402d878f0f924abc95584a28f9307745808c63037e4ac4941478f80c60774030805b0f1e0e243e492afa2be442c950c3d925411f2692d864d09491e3e02f805d03ba2c0c0df87c90f1e216c95792b18a9a31b294dd29b0f914abe2b28c6ca55b197416c52ab874e0e2492d86ab07954a0e94187c8a55349cc81252a78c3e19f2939c5cd24e54a9639982490bd617bc3ae52a3a12e423c950c5f108194a7e2f78246a53b07b4124528b811a4a2c1c88d6ca537231442d529982be0594016528b8196074c1cd839d25160e6c1c78b0307124a5e3b183caa52b0a1c16c52938a86135a948c3d908214a3e93f8564a51b0f642f88410a517074c5b9487f83da17c4124479f914e1e7a3d8c88b0f611efe453887e8f5f1efc3d752899166208a943c5f1048d4a16927885c8fe722e43f952838f1e4a0642d8564a4ff22dc42e527d904e21643ed527b8712496a93cc00b00020f9493bc51724eb208c3dfc8b310951e1e3c387bf03691d5e3998756a4e7002c00085a307ce1804938c823116621d2937c1ab035e043290cc57d243221f2936c61f0ca522ee3fd88af117549ae14382d4a4d30a1c3279267840e0aaa932c58b0b2219f2931c57f0b0219f2461c7c5117d2256060862b24b5224646188c5112105a60b483ef09bd1a5691f8637117a1a543c4c7891129498690e88b4a4bf0d441bc82dca4bb07bc0f88384a4b70a1c15752598fbe22c4410525786d60b5292ac0730156004c086525380f6043219dc3910675048e3c487a90245494640a924f91721efa3d5d239077d1e2e3c587aaa49b0e2c1438203249611a415547e98ee61fa4142524b840649261c582a8a48f0f6c1ee853c91db23b4475802ca48b039410782b09127224c34c5243829e1b3c26c52418c6e0a7291fc6370e7d48f6174923b850e0e2c1c25239916e205219dc2e1067548de2e083f68d0b1f54341c8b10fbd044e34185890d090446088801b022548d6465881d877e1e363c6881ca4671dcc433857c8fef23143fb5231895e1362917c695245b1cfc449c893116f22e445b522b872a48a61e19227838a48964099223918a1f22910c1c5243f23243e8c8630fa1487646288c2a4370e2c15552199162219a90bc3c3242b230c4628812a4270e4c908c3c3241f032c906c81b036e1f163c587c4a417032c904c1b70246481e3df88b90f4d48162a69203872a070a900c43b08e147fe314837f0a79) (ReplayFast.packedGroup 6 0x168c9a353bd8376077a9ddd25107794ec61e893b0a6431b0c29e8149097505160a2853c89a3134499053b989d236aa9dbc1e5057a08aa1f4c3cf07d108b60f2822ca72b07942e89394a76b046404a4249810207b41a28248a76700cc04b53b189d210129d7c61f0e9e19f29d6c6210a794a36042928ca757187c328538389ee4e0a459c61710d319b42be8887116621a299ac06b26694ea62a184d89097094c03085db10951dce2a587728fbf16b426386d881370cb43ef809a8f4322c43d04889914e22229d3c02302292026462880906c94e96307859aa74704f4261804102b520be4179380a73713a49cd48278d76209a200c3d108014e862c88680a7370f4412985dd27360cac9b14577879e15da943c06b0bb64cd2455c1ed250d212e04d86bb10471bec45687e489bf1c3c1a6400b83da002a26dc4db0a46137a2bbc4c30082145c425884f1166216441188ab07d215dc37d539380de4e4a9cfc38905514e76387850487ef0f5c1fb539ba6b21012417c1010f4620ba9ccc5810d014e5e299852d09fd1ece45887b28af315e42ba9395865608b2236c3d708d9209e41988270df54e4e9b093590137079404d53919046130c459884b0a354e3e30b8640a71b04f40bd538b8b1a163c016538987a20cd499f936326b34d644195387904622cc3ca8096a70b0f642d9846d80a211bc1fa445f88da117c29e538389e214f29c0c5d508054dfe02680e8a6fb22cc4118506a6f719f49bcc6ff0b354dde0319360a6eb1a6c9b648ad902222b29b9c8b310d215f2413c8591155091e0f682468f031e0441348a5916222929b8c00502f54dbe0ed8c06a5ff0794030809b8bb64bfa04cc0990002026a9b6c61f0d014dae34d85df0d014da692787caa5d70a3c1c246fda5d6208a37cc6fd0af61be29b3c0370a0d4d960f285db066a08b29b1c1e50bba08b29b0c3d10bb2139c202535f80aa06a243dc87b0fc94cf619583030fbe4cf29aec5d106564cf49749352a6b74a24416535990b21f8a9abc52d08e14d562c8867ea6a7167c30053518b221a1a9a7c601269b4b4c4394507879e16b426083e88a0b14142958506a5430214950534b895e140a9a4c6c10b82166a9a3c4c307d148de1eb9236a68b01349845343866a4cf243dc81110f617f29a0c40d10614cfe2ec84ef08091e66992806310f2025c207c8590f310d3e2f68079081d0d361a68371069d4b260f192c8a67b079499b533b8d021a1c3af87588f47229c3d1533983ca094c11592f3012d4cde2e8806b045910261ec8408a66b079409e832b045a05ec3dbc7e1081b222c3db432580fe1032190c32506d20c82999c54b07464cc63a4932fa43e070a943c085250d4cb60c4855d0a054cae38482ce8cb707ac02782168caf196c2c08656a653033c95e863f053a4c9e45e87f5912e1fd2992c5cf0c014c8e2e2821ea643133429e52c586024b1298fc3ad068d4c762bf85810cfd4c6e2de926c83fb078c01d829703f94c6605a810a81d702d407553178a5e0e1298ad16d22de1a2c8b5531383da09262f78248a6230e9c94a530f821e0a2405a82b0a61b0f5c29f854107f1203e4658365103e203a3ffc8af0ffd4c2e15582b3051203a2984c0b501d14c1e0d780e8a60b12c4366489d91662272981c0b502194c060f7828900594b9e03192e6a5ff0cb411652fd803e166a97dc5dd08070f4420152f98fb2228644588a0a5ef0ba41c252f583da17ac2cd52f38d061e4a978c36d0a794bbe03992c2a5db02543ebc7d725d722cc3ca52e98d0621ca973c3d108064b9604a882b905622c43c952e3803a4aea970c28705a54b7e2478a5ca5bb3c0417f8e6aa5b70d9440988c510114b660f1927d04014b5e1c983be87cf0f3c1f352d587a20ffa969c8b110554b46294853b08e54b3e0f181fca59b0b4c34046c38e6a1b0a965c3cf0b46109c1f346c38d8614f2964c2ff0b4a00fc0ff52c78b4610ac30052c583ca01ac195822b0fbf0d6c3ef88b110014b0e14380bb02154b060c4855d039d03c62af83b70eb503b6076801301e14afe1c983c2a57b18fc39f52a38a9249e62b2916587862184431881aa0b70eac3ad5019898a06d2451c05507e51dde25b802b003a140c28085ed08191dd600787770ee9201631284408823020c208477d8e661bfc3ac852b0d991dce2b2874b09fb487442d441187b213f42f6841089f70ed43ae440b8b6e0fc21aec5b904ce184a19fc5a503f90b3e1d887568013002402f806100c6016c9514009823e018c205915f08160184031800922110b2626584cf0a7902362b181de8013102c031805d0012407a005c5e5048d0026031840b00123b4c768805b022e071c00592b3021a0b3c011819f067e0e1408b808d03be15c48b4408d879245a2005c0bb0592042a004c4e10816002c045808d022e018c0d0818f20b640648aa92b3059e0b2416880631da63b440e381ed00b6043495a80130012179445182470ad21844252400980c645948a2905b1da63b440f6808900b6458400490cf0b8a0d74123821b043a17bc91d8459861e1cb21aec5c522ca45842e591451da63b4427081ed046a116493c856909f6459c1ae8801100a1dcc3be88a510ee1bec2bb860088b30f5c25a84af0b3611641fc52bb80460432887c2f10709417e2a184769ffb1b94396466b85d20d22205c1a10cd6)) (q (ReplayFast.packedGroup 6 0x130c1f45403a5720d7aa00c5e50b724ffe1238245043a48f410d53fd8b8a08729fdc373055d4fe62e2821aa7ef4ec4274884d909a20c29dfc13d015a00e41e893bf27614fd60248216a7e701e495753f180f202aa9f7c7b10fb111ee02580aa88eb11d4292847a8aef13a42ec832f0aed0f9602083e4a7db193435953eb85a217ac94e48a985a222a29f4c3af06954f9e38e84b90d9205329f2d2d3080543be87792d4a76301b49d853e3874a0f2a9f0c1a521014f46174831aa79303ec66153b985e24c129cdc28f0b35171e38f869d0b8d4e562c48650a723189c05b8290a4e349c42fd53418e46436a990c48f1bd94a9622492ca87cb130c1f250efa4e620c228cd36109ce146286fd2650e39422e2cf86910bf5146641892730a31420e0359394a0ff20dc3de504ba722207a823c53f09ad40fe2a08470a01f05840a6500d8b421802804c03d254940162d683e8a00313ac86c4ffb8f5e003a3d1c7a3020121ae02586058b6e0fd2200cfd52736181402281a510d61004800900d09d201b40d381311ff64f748049005065617749c69341080910064358fd52736181402281a5034e04c49ee90cf210201a427484011062103486590bb208e0cac9c6486b9faa4e6c3028045034a43444358077207e4004807900d0b9e13a4036840510624b4c93988730a3204c40558ac10496123c301503f90d601dc7ea939b0c0a01140d290d1026202ac12590cf210201a42748ac1080220c496990d324e621cc301848f0a3121ae7ea939b0c0a06940d3886b20023fec804900f200a4f24806486b90d6420c9dc90de90d740fc6d5886b09d24302435c065065621ac12a90ed209a4bec2748831081a4e32435c32b264243b4825886b21de4f4281fd087207e422483f82550ba24bec15992d3210a21cc236935321154e6e7ea939aa7bf330c0bb8c94a7bb09a403b80aaa7b707b42f58247005a4f66177814c915f22bc86547a38f461de29ebc54327ab135c2998472a79f09a4309489787ea0fcc2e084d88c0b3f5444b81a5279d180e30285750c054f3e6d590cf09d242029e4c255065613a43db535d89a648da7eac079256d225e86888971faa43cc20d900ca1e701e44454fd5a79201e404e8897034a3f52878c1a709b13f568688fd50236069c878872121e53f5620d8fd4a1e74d7420d90f309d62b4a9e4c89711164e6e868841b219d4e262af81cea1e34e24190841b1faa412c878811b06062a5a9c4c41b21bd4d7620d9086912f43449ae8079112d4d8e21e80be9d433a84751853ca4bf0eb492f535da1a24adc44b534988960f9a877c46d21dd4cfe91181c2a67317a49485321a5f64d649b152a588964b2a8ffc7310d821cba462c5bd07e922e62ef86a10c261d8493148b1864e1c72457d0d304aa42ea454c5eb0489229e3d8800e912f10c420d90ec9117178c9484871a48e4c82437c06126711e66211879890db01bc9cd486b84aa4d72431c1ed2549218639b91fe90b30f5c9e7484b865a212a2bcc06b0af1215e1eb934890ab01bc9c4485387a24cfa19fc1e3067d05a62a181688403078c10041fb83c607ea0ffc1e303fd0f8e1e783e287cb0f3c1f243eb879e0faa19dc353067508be0f2822e880b0f44202422b83ca08aa40fc42b27911f4e40f87d28f8f207c3e3480d90c62032038c86300e1210643188609023218c420477b90221dea3c1c8110f051e9640887a48f3720443cd47ed90b21fb23bfc8590efd213e42c884e9067216441947b990b21ee241fc897107d1f9e44b87e68f53225c3d447fb915e1fea405c8b910151fae45c87ea906f231441b47fd918a1ff2173c88b05cd214644588a88ff3229c3fc4791914e1e42421c8a710851fbe45887ee8ee322c43b8457d90e215f241ec86f0af920ee436857c907321ac2be451f90ae147a41bc8510a3d203642a851e9017214c28f4439907a10e23fcc83908711fbe41b84388fdb20ec21c4365901a0d923f5c80b06c90b9e3fc82e6850b1fb414247918fd60a123bdc7ef050901c63c88070801f1dec00747798ef2003a3b8c771001d1dfe3bf800e8f071e0c00753d38bd210229c0c06927014d8e0379362869f0f641a7537788424dda192c3d906494c8e0f59322a60b1cd498241fd8b5607f297dc06f25f54b060d592c0900b0f6c40252c984b64b22451c3d71145416e399905a88170f5c205435d8bca0d720a6c1ad02991b3639a86cc852307bc14847558e661d523acc7330eb11d6e399875a848b07b4122424383da090a220c3db0881087e0f5821e843b07ac10e421983d6086210dc1eb043509060f6824087e70f5c1f943f987ae0fe2314c7370c510bd60f882f489770f7425d421783d6085a0e7c1ab039d0fd61eb83f487e30f5c1f8529f81024a7a078c73301e121fe042887e90cf0f5c43353d1a18243942e882b2a79f11941fa534f86f20dcc1a443ff8b9e0f449a783fea79b12bc27f533d82fe00b2159c42b26790ab6156836b056549d6387872c8a37141c93a851aa66f1a2c2fd47b780d607949c687b7266d4d1e2159346a79701e43c753c980824d1a9e3c079278b17a43c7535ba6b6100a236c5bd08d948f61d6923c8fcb20443f2539584aa4e529e1c55b09f54f0630f859aa67b01049639271268d22b612a933c8f771bec45687baa53f07b41a2929ea77f1dd44165347879e) (q (ReplayFast.packedGroup 6 0xaf45d08c17014a032c5454a9581323b340238e5b098614dc29484d7009238dc76a92d108962a545f149d780de06bc0d5841925e6275a54ace991cb60dfc1b6837506f606bc0d580a504d20b54764831b02160bfc724811b152902660fe8e3706fe0db402b804b05523a64708953d013154e676a8e11083a38dc08f8139157954de0d781ab022e04640858e48a8af0cb45d440998096384402b8e9901321aa42318656813300bc76a811f086602643ca90151dda1c94772942f1d91258e3538eec83fb258c76e8e372a6e3b340258e1103fa108421b953883fb012c70880571d3200bca9e945703f954f612c8ec8aa6f38dc76e89630a7614a429b83df089e11e4a9b82971d3201240298e111cb6135c21684c31b4154e6a9e8ed8aa6f14a429d83df08f238dc76e844f12c60db41bf82af2a72014c72d83df0a5214dca9b55398a5214ec1ef84791c6e3b742278963005e0db41bf82af2a72384474c844f0b523b2412c81fd171e1f6c13b8fff07ce1064a9ed2af1da154e674c80471cb654e417f8ec8aa730db41bd9538aa774b641f355398636308aa9bc4d70986317aa1bd4370fb554d60318090aa6710842198f20aa5f06bc0d5952eaa63179412249d7822a39224b1c36d06fe0abc29d81ad0a5206bc76e8e3713ae3a6414b896308f20f5c4b4802c92c73a6414b81ad035e258c2278ecd07ae00b42c383f493af38dc76e836d06fe0abc29d81ad0a5206bc0f591632a6200b423c8ecd07b2113c76889d7082e106476c826b1c2154c60d681af043607ac2c2802c92cf0e541e04963835a06bc4b18967005954be096810a909b139c4269360aa5b08cc11a9290aa5703540db5529846209d2a93c1670351549630881a900a609daa91c6430c92166aa90c3dd07b21402a8fc5bd0b76135240bc55d0e1e066c28147ff8ffe205aa8ec7370c4a14f2a8dc1ef03da0b4a0ccc193033200b2a8cc54b1015545e14682d8aa2b543ca89d2850ac95446299852d0a05543e06581b6aa1b152c2a68b4eaa17129423a5509a3723eb420c91d0a9af188422054a38152535a87bc36b06ce08cca5150c59ede43dc12b90c4aa0f170c10f55058e0e540e308872eaa0308cc13654ff876a0b6e383855b0eb10b5e16d837305ad53f6118834ca9f71d94a7cc67729e1538e38d94e2a9ef08c4a7ad34f05a953ce2ab876129e30ed43ad54efa42a1d22a76c7f7057d53ae2f78242a65309ec99454e9896e0532a73c07d0481539633294e0a9c7063c1a554e18746154c3a55493829e524a9aac58b26a9537e36384baa55b03cc95654dd90121fc414d42198b7e0862a6dc7090eb10c2636b8308a9b31d7c33b932aa9af184413b54d584764c7aa69c77f1079534632586450b35533e367873ca99b0e5c3a454cb8dae1cf2a64c20305d60c6aa5fc0df297d531e14383b505b153161ac83bea98722a41a654c18cca1d2aa5fc0d9005952f6174831ea97714b423b54b98b7a0fdaa5bc7ab0e7952d6375816d069952ce1df92390e7d52c626c88118a6611da228c81108a152be0b384d886130c2439e47cd8ffe1f32a56c5c107e952ae2f58242a95319dc1da82d500fa0b62a53c4b302995296127910ca947041416954a1916e1cf2a4fc2a90b7e0872a4ed27f0e71526e315873ea933080c18e54978f121a5aa4ac4af0a01524e367831ea923088c19c548f829e0c82a46c07d0059522e32680e3055d437e2f390dea64f4c9c14d5489874648843a448bb8bda1022184c8bb0611521e1bc82aaa90b12bc26a548386e60aaa0dcc0c103715206930873ca8ff0e9c16c547d8de61d2241fc2e11011114e41f8452a8f7498c2ef8612a8f31794121483f907e1f0aa3bc5ed2795204640888bea8eb170c10c4455917a20fc22a547385520a2c328547180aa2312a37c5910ca151b60b686eb069551ae11882d2a8d3020c95b54678f521f3aa32c4c3008249dc1f454638b725186024821aa8bf16dc30952b9a85e0c0495c545d8b6a16dc8e4545b808650bc93e85068287050c17a53eb80fa4faaa2cc1c7274f01ec9d3819ea8af1f6c20780098012025aa2ac5570eb14e1e03f93c4a68f1a8c30946fd806e4e1c283403380664ecc37e9346a00b131c80244f5802602ec27a821c915301f445454538ba24b1a9d0c58b27415016019842d2809514640983c2a89f0bfc0fd54418b8a5102a26c7d703fd512e008821c8d8b1b1417a53ff8b8a015c9ff544980a6170c18c821ca88f01441f954458b8a015c1fc54438c4e0a429dac03100ba4ed2004c0090131510602b83f6a87f004c22053efa7de07faa1ec29f070903ae2d883e7259e110c14980eaa87716dc42c535d80aa4d7242cc05110b150061339400a8730214957542f860250baa1bc40f012150d604192aea86716c41f354318bc60c92979c5d700620464979542f8b5e07fa9a4c5b1269150b62ea8031023e4b9aa15c167063d50a621d8628a84f0ba41a552b9a5720d6a9f7d3ef02b550962eb8061023a4bce15e809525e608aaa11c081280150862f88244a83f100c415c82b012550763b8879d01ad506e02082ff03fd5066035832b0459505e2e1821c910b010c20b81ff110a4c92a0ac2e9075a0d2aa09c5210a0550462bf878ea81f0e2c92d540d81c611d2a05c183029950262dc821aa80f010c2d8940505fe20a43c281fea80b) (ReplayFast.packedGroup 6 0x3b945548ee11d9a3ab47248ed91c6e10bc9794ee58c3e17a434f8680886b0dd4004807f06fe02141698083003e1f7c76e8ead1c923b6471b8e771daa17440188435284a4ed477087950f26103c30f85e925121a0c43c900926863b3477488571dca16842ff86890cfe1d3c7764ef1a51e1cfa554c46310cd1f7e76e87df155238423efc7df1cbf3b6412f8ec88fbf092c2d987df03d638ec00480211de2178472f861f0d364dea72fcee11552092c3ef8e3b1c22002472f80851da23bd41ae86a92a653bd62ea8aa904961f7c71d8e111c6e00c4004805b10da507a778cef11552092c3ef8e3b1c2200240408e5e9de33bc45548e110bca397a778c24b0b661f7c71d8009002208740108aa91c2207ac1bf837506f614dc1a58e5f00fa090c16c861f0b361b743664e5f9d5a094c7644e3b809e38ea3efcaa91c2254f474c47818f021f7a71dc5bf054e086a554c1a5034e558412595651c7639349ee80ab00e601e47568e770a6214dc280837b06ea0d1c1bf832b05a63b4472484e92a722aa271dce3b27ba01dc09880089c773ac471d8e4d826202740044e3b9cf601ac0f28e5f0a6214dc055807300f239342808ef509d21774778861508da3be471d841b277d3bc672f85290a6e135c77884c3082a36caab0d5612acb00440228008aac701949c655619db2092cab08ead04aa3b22ab0c077001204c405553df88d24c1a746c2bd27be2c5a722c53106fe0dd416e85370a0239147398e831d1a3a4427382bd1985557e298816d0a6e14241ba837f05a639247688ead1dc23ba415e84ef198555762f38680a7df16bc18293eeaab71a14967555986fe0db40d780e901da013c15555578266555602280aaaaa706b40d781ed010a00b2976c5b100864bb496755518aa60712aa7c117022155362cf82570bfd552e03e8114aa9305dc3798e90a8430214a1055478fea2062aa2c2bd1511550e0d581deaa831f1c460873e914f229c0ad553f8e0e13fa436c00906fe14c41ba85371c6e21b472481191c2201d403b80791cee0b4c768850109d254e67568e7706ea0dec0d58ec9068e0cac59c80fb193121b6039807f00fa01ec7088ed11d5a39dc210886d1d9154de2818fd4aa5f54dc215952eaa6f3c2420f8f10aa5f105479246158b7a012c30a5405831e4f06387834aa6d7187c9b552e5835a06bc1eb804b0059293e52d80d5149d38d62b983cb03bd257e01a80311c6923b603192e526ed195634e85e7275d07f603184048133187c97a400983fa38dc04c8ed91d92257c708803104be10dc0048795081e4a2480a88790caa0f5c1ec8ecd1da2173c96346558caa3b342d1850728a64b1c4768ee51d5a17242e58ee90b761b040f693c11dc119560d681af22c6195474c802d0b4a07b430085d11d59257e04c8ed91d9207f44af940503d607b474c826f04b624faa02c0991db23b240fe895f280a06b40d7802d07ae0f647668ed10b46069c0d28e5b1cee13a4a325405809601240238ecd1d32396c12d940692bf10ac4af842b08624f3e7668ed5271716f430a495f80963b32476c5cd0c0120ae2d185a51d9a015c74c479b841e0aa232ac05700aa3a649648e5a8c2b118c1fa409983fa14ec0d68529035e026430a802d07ae195423985930b663bb435386508cab38dc0d781ad0132185401683d71d9a00f41ec8ed10b260f940fe85b306fe0db4354841510560aa474c86550b62110c1f388290f3623b470889d71d9123b60d681af12be032c09b88ec93af018c12c809690570f6476883d71d9a00f4415496384a6025a415c4150c260d74125826b1d5a384403789f1012d18560fe81eb06da0dfc15485950b66258c32943e5835a06bc9c5409983fa38dc1bf8375005e026476683e50496275c708842d0c2a4d242ef85e50bc6178475682d51da23ba4030953710564dda9a4c6a925a316cc30949f1885a1e543c9928925a64d9c9bb8ee50e423ba230ac0991d9a275c708842d005e005c00c81fd0b6638dc76a92d108964d2430a869b2755185676683cf0b6614a41bd85371dc23bb439287231dca13543668ee90b5a130428386bb0b36174c4f888210c2a48ca9a4c9d70bc64d24a9c8ed0a6930dfc1ba81af0356177c2f282d50229275e0fe809907ca092c4eb4a958b1219624ebcecd008e396c71b85290a6e130c26b89d71daa4b4422584251b41275e2d985310a6e1aa430985e30bc23b4477484ff082a21be2738db287cb0264766802f03fa16cc1bf836d07ca1a6c30f886f1c22012402382a91d32396c32a85b10986110c1f588290f0a506c764486f87ca177c0fe85b3002e006430f859b01323b340178e37085a4abc768800900c610b43ca879325124b4c9b393611dca1b0477443e581323b340178e37152a3844216886f1daa112c9a48e5b13ae0f929a4c42d005e014c74c934913af20a43cd800890df02647668a951c2210b401781fd1c6e0dfc1b686a910de014c1548e990b6200243ca928907ce110c32b486f83fa1aa404c8ecd152a38442168ee1005e16cc71b837f06ea14a429b8e5b00b2135c26180090f2a4a24a0283e50aea110c5eb8267040a3b2475682d50caa21bc4eb8589057a3b441928e48952b026476681fd0b6638dc1bf836d0a5214dc02480470552396c26b84c3152a1aa4a9785e5279d54be770837f06ea3ab416a952f1c92)))) (q (q (ReplayFast.packedGroup 6 0x1b9426c4eb7846a19d49354eb3875e0ba40c38eb18e120d2a756c6771d2f1d7c0784e9186e60d9c1554e8786ae0f12741c55f076e1d740c394c3120139fe0e294670249229e0568039114d39ee92b83ca9cef15342b2877310b61974911931101e60712739c4fd0e91396e1d6946a9caf157c1db87589c9b14842958e498dca52ba723c187075e0d1a722c37906d2080c1554e3785aa0b6405a948c9c6b0e2ca43831c95830e2c1019487293128d61b98367144f193415749f18e0e1caa4f4c0cd036d26f61da86770ead24ae3829378921b0edc2af80f10eb219cc9bc4901876e4e22235c45d08d614f2476c5bb01311e6601b85a30f312396095934491af072c1da811090ab168c93893669053167c99b47df864e0cac1979013204a17bc12347858bca09a49ee84990c2515de9d8935928310cfe0d681af067d11be30f84038bd219f2115c0110f1d045633e8707117503be2318650812b01ec08a40338066025470840eb81d63c842128f0881d7105420d8f0c812b393476e85310a6e03ac004886d00f201d428080951db23b4473b80ef09d22b02077d52f0c2a10c476a409581d600243ef8edd012a0dd403b837f00e60b4c1158eac81d7559476e846d01d60f9403c807700e601d4077952f0bbe178442a40ef8f0a3b72075cedd2aca11b441480eb080602ac07783d92aa609ba077cedd105203ba1f3c5b107cd100eab28edd105201e4077d52f080503aeab293071dba06bc073864f01de184c0508edd2aca11bc07781af27964f740d6853106ea0dec29b81ab01d600b42bb872309fe0d240cf88e503ba1d8c49588d71daa123424789e891cb06ac0d685370a6213fc1ba837b0692067c2bb8edd01de077c3b088ed1256235c2468ed491af06ac46b890111ca5524486492b835624ac51389bd2a9228d2476cedd08da1e1641484028aef0db429883750a5206ac71a40eb86da14c41ba8529035638d476e80ef08da20a43ef81ad06da14c41ba852906f614dc0d587250e46135418e84ff069205ac0cf80eb26320ad43c289f10aee3a0c73f8e731d2239ec20a93928aef23b42bb49f19352238c24689ba91db0cac19a8f028aef3adc7598eb11d82395c20d857681d74c1c76e81af01ce191c07780eb10ab557c722482b834a140a414c1af054e039a1f3c04307cd100e74c8ecd0086100a3c2cebb21a23ce477c8e871e423cdc2ec92c488df04cc9ef4469808616c4967422b9dc201cc72482bd01422e7a077c1af01ce193407440eb86fe0dd4966409780424bf204ac01f004216cc30f869b0bbe166c33e853106ea0dec29b86ff0eb21c94366403388d200cc3ef8edd012e3b4411580951daa20a40758ee108de0024077878488df3b74019882908d2025c768822b0fbe11b47668403022e11ba201c7df1dba06bc07480e708860a4c1538e990b620f9a075cedd1052025476a8469012e3b4411580630fbe06bc2ea942d25ce100c71b8117023a20b423680e71c924a2480a8ecd054e03ac74c4829806220a471b43e787ce49f496747859dd21e1408e8e4900fa01ec75688551ced1e164768ee881df1a6c2ef93af1dd9025676e8469012e3b44115806300661f7c0d7938b1d9a03bc01b8ed100c621b404a446f806e018c04ac9f1012908ae20c841d279d025e2348edd012e10cc21693ce812f11bc03f8e4906ea0f64234955306fe0b4c75680610066178c3ef8edd012e38dc9798784812f11bc1ba83d908d2554c1bf807f05a63ab403080330bc63b743ef8829012e1e4c341822b0f0b4dd4770446f87b211a4aa98ead00c200cc3ef8edd035a06bc004802d10524e140f58ecd1d3216c421680970f2a4a2480a9433259e110c9a14469802200240288ecd085a0044004804d1cb6013c74c80511d9a1f7ca038ec8886b16c4a0d4033a51e00cc76c433f83d6013c01640ef88d24f7c077811705260a9c9768e98806710d419f801100a201343ef8ecd1cb611bc724805d006511be09581ab26050cfe415878507b210d43ef8edd2aa60cfc2378e471d2e4b2c04a4e97835a06bc02d8061005a07ac74b4e47886a20ac19f846f0f0a0f64aa980890fbe07cc138935b012a0174723446f9dba06bc08b80e71dea49f42374e479c8e02529adcedd25971e54944846e9c8f06b40d7805b00c200b4723812b11b10cfe3c283d92aa620ac21a87df035e03bc9838293022e4b2c19f87db081e0254030805d0256391a965cedd035e03bc1538e98905710d44148edc8f0b10d43ef8edd035e3b4403185cf0f0a20a404a8795081e4a2480a88791dea11bc077882b0bfe1a2432b446f888611a42378ed525963b3277ac7df1dba0a4c153833f1d3120a60d78ef48f0b018c76e81af022e1e14017803701d211bc7664785822e1f7c76e81af26b603a49ef80e7088611bc76a8293054e3b349658e9910521e1419f535b822e173c3ef804f1d324dec0288ecd1056173c221935b07cd4dee0768293067e4f943ea5343852603ba77ac02f006e00d47668e9908de0a9c0774435886a3b4476c8ef5006238da77ac4230b9e21b43ef92e69dcb168c1f3495f8c3e1d3c34e867e886b10d400480851dea0dd403f837f05a61f7c76e8ee51d5a3b844af800900b621b411587e3081e0254947c4371db108ae2eb822b057a392277ac375001201fc1bf808505a6016c3ef8edd086a) (q (ReplayFast.packedGroup 6 0x1ea43c481250d2e022404785f52ae22e92ad2d5c703694e26ad9953c858b4e2495f865d2ade204c40a87f7249e22dc16282792b3f0e2cac0d49b2b494e261db855f2ade54f4078886307861c7c4098815249e4e22abec1a706414e269d7956f07160c8418f820305be567cae842c1abf21974160928b05d2391c0c38221120203cc662894d87260b1c9c492be858355bc4a695f90cba3554160921118350ca640a83c28583582463687bd249e09ec3fb8809102a0b0419483bc929b045c1c5894d05d257824a6d28b2bf255f44a68cc4aafb0edc1c5873303564974afc855f0ce619bc0798a0d039e55f4ac0817f2bfe0bb4631859aabff0e2c1c2831b041e4c024a6d56f28a20edc1c58733035649742af95ad2ade19cc337865d0fee0b1413c838505da1d7c99d95ff0dd625342cd95b58dc6182c398494d93720d8c4a64c638422263637183208e33204c40a9223249e584a389c2e92a7a391c0c387190e2608840f689012b6a03cc66282bf872653b495f8813102a1fdc92788b71e1251f415f81b50e7a1cfc1b58c63029e1b3c31594290642082c4c656159e122052995c75f2655577e1c582e92bbd048e09187ceac275844af1950f18f55846a878b08ac1f543c60d560daade582e1e18815249e5826a878c6cac0f0c6c1908e452c0b1b3cae05603877a580691281c286c71ff43fb822306ae0d8aaffc6112bfb080c13755fb95ea578c5ff55f99d2e4a2a441c0c120bd1dee30d877b11061902afbc81510263c24afac2df101157ce1cf81c4abe306b4175923aabdf57640da55ed83560edc399923b05d603c4a9e871f2bd64a54acbc1092b2d57ae1078163064157a689a90b70656469aaf3d01b29ce4412af2c0fb073e1544a0f81c4abc703ec1cf9492ab6b391c0c395b5048957860ef95df87621ccc0d58e47030e0e1448082892bbb01f408755db93d25766461873ca9231fd43e14363a9220d8c15f55d793d23532aeac9e91979569e927838b2b4d574e1079308aba3453488282b9101126364ba859b04f62632ae7c38b0c96084415855cd9e121f2aae5c081048953b61c992bf04f653b440955c98e121cbaae3d251078557169119450ab874b3426d55c18c561ceaadfc16d035156f61c98395163956ee1c58379061a0aa2adcc0fb170156de1c58f0890c7092443195b580fa2402ad9c709071655bc1e188152b6322dc92795afa936569a9ccc57f273156b69f588630102073aad5d3e5183556a66408cd9072609ec95f93890581569ead283791e115696a4c82aeab47088c88255a185d23c22a50c3c30e56205436794a0ab3f35541ab8bf0ab3b088c1ab9104ab370de41b5837f273556661bc836b0639565e083802cab2b0574016541fa83e1f2aac9c2ed0d991e063c08040ab230c7418f958f80a6086aac6c391078525d64b989750b3528b675981de945728ac516859aab1718dc631477d85da1b743be5589a99e1cb2ac3c73f28c7518c46041b1a49e06c29e1c70727855616175802cab07084415555818abe06140e7557d8abe55f2abfc38b24764974176859aaafb06840e74331857e0cc40df557baa82543aabcc63f0e7e22fc3e2952aaa671c64a99478b8f16206aabbc2d52ae60b62148c43b087a0a429cdd25d27360e12abac39507222ceaab7c3932add55ce03e8246aae3080c138556f8722326aab6c2ed070955ae07d81c4a77f4efc1915569870a4974145859aaac35584662556793d22f9aab2c2110559558607d8b6ea41b48341e0555fa49e06daaabc6c70b35554e03b8240aa9b543c640553d8abe0edc3ae55398cf6166aa99c7130b3554be367872c819f18fc06754e3851650a2a61c3910f55530636784daa95f483c1e25499818206daa49c551038952361ca81c4a9130f0440a947da49e27a2a35c6792851519e33b86b0a8c71e341e1545f851618a2a2ec17728a715440e1544f8a6611c2a19c14f09b550b631a873ea84b059c26d542387224842a0fd24f2a1d506ea878c82a7f339ec35853e985d2061c1a553e5a47e230ca8753df916e1cfa9e7c59b271608f41a453bf86f20ac29dac30d05614ebe0a781b4a7171c0c386859a819f033c14e53898fee204a9c2c2e927d14dee1018276a6f30e2c1089375850e0aaa73dc6710cea166a27ac1af09e9171e39185c690ab0e9c73d45dd886e21522bbc5dd0aed275e2e8954c92c701844b1482f8842275a034c069105d22162d88884a6cf099ca11504b8856412a9adc3a1298120a62e58828a6b30ec4a7153458aa652229a1c25528a54cfe1c59498a66f00fca2742e783d20b9a142c1e705091dee0f3877a8fd3079c3f4479183ce1e423fcc3d30ff110e61e984388fdb0f4c3f647ef87a61fba790c5531e413bd61ce8ef4a64701e4aab52fd808650ca4afc5e712bd4bce2d9945ca5db178ca2f5005885a4d9a020c0412009214e0368852a5cf1eac39d52cd80ae4fe2965c26b28c54b1602b9322a51f0e8c911921d0aa63c840e186eb02da140a938c3b50cf608d49355257890a1592812c3c124a254aa79cc86708da0aa279bc8c10f1a4afa790c3a30e913c2692788b7036a524c39e4f038d9e1c7c39e834b116a05b499f4ef984624c7a77ac54f28f93b86381870d2a453b662ab83b10eb13b462a084950ae53b362a99223243a070c19787489d8317b427892909d77) (ReplayFast.packedGroup 6 0xf2c0d090138e3e0c7a801ceaf04a6384a07cd5cd2bf5022e07c81d30116326c58e838b07960e6c3b18cdb0aa632c4911921d1d9a070c7908335220932c61c587bd116a06d40db94cf0e7e053c060831f0c56249e1bc82ae8117074c1c583cb01162f0c59d80fb2a9e404c7ab8253203524969619319055d1f7e0da816d2cc1022e17b808a8f030444809408b8ed61d8cb33966f1ee64414045808f04be443439187252226444419785190d76423c88481a125da413c3c0910681f3074c1c583cb05ee06940d387df00e601e407c8cb1174a326c3b5876319b259b42fc85050e464524886832b21351f7e0d281d3124a326caa7956120361f7c8014925834e06940e9838b079659f417b80f98ed61d8cb3396692cde0e648829013211e413c07c80fb27120cbc09e89271706249433291130e8e1c7c4639111249e59c40db567d822e59ee0e98110a07b0de41544e51a07a3942b2ec2e92cb940f671781191c8140b6ab08f5b207a097c81656798746154cb2d5677829e0c6ab3ac0730156004c0855673acd2326a090c1b7240e0482b38c4c5114d59be1119668acdb326c6698cdb163a59ae2a883a31dea05dc99756699aca2cec6b39645873e5912b33cba5180a2f0c57a8c0707325912b32c30d0709598e12285ef034a0d2ab30c14f0351597e8908f7b04b24322b2ed5e12715596e3a48f09118d596617496578e120d22b2ac2bf1b0d594e02282a8aca3045c91e95f1035e00cc436802d0c560394aac521f850e0b4c93580f30cba487caa8564fa22a539c813564da95653ac3ab564b80ee091ab24c1a706350cf63e6833cac8f09dc137807726250afe1dd82beac8b1994ab5921fa43e5382b0cc3b52c31590e3848e56ac83131439e563f89824662b1ec3b324754de63259378ac771c3c0cd834aac73113439f5637a9d621fc120963581021412b12c2e92bc248f439a9624a963150ca5852f9a5f21b62431c55f076e218ab19c815257d58c60b681c2ac5f1bac790562d8f0e2052b15cfe50232409ab14d3692ad5589e1118260ac4b0ba491e83ad0e6e4f3ab11c6432851588637281670641587e2f3871cac3b1bac32e874cac37080c15644fb8cf613eab0cc67b0cf255fab0bc6e304160c82b09c64d05592436078866f1219584607d9026ac1b0e4cb05d5c713d158262a8922aabf757ec5d2560784120c82ad6c0c10561218e43195ad2a79508e25191a6a83708c47234e058cba1baca9e4a2da49e4eba160c23106910afe160941b28460b0415f8a2d2c0e2e0475993e51c092e069f28b80ac0f0e54b054a2d822e28b46415423857e508c1608c6ca847508c9f28d64abff0694a9455f9a5421412af6c8ab0a0956de0b68346a8db3c84a3681c2ab575104ac1c5230a6611e215fc2bf0582506e1cb960a857f0afc08b95ab28360ba41188e4703bd506e16095831ace56dca0d55df8c221ac2ac1d583057d56de1c895c6ab570b0415f95ab29b237caad7c3952b8d56aeac18c071ace506c9288e86ab07045c75681dea977069448081dea67b07c4ac252ad850e0ed433b89bd2aee17bc93542c185820e5ca5d4dc3872e4cf24dcd4e1255a5542160c2bf058226e470281171b8612343b795831ace0e441e187191029560eaa1923d094a3cf2ac0c0c12a9b1cfc46181b693730b0408b82bf297628b41c883b50e660a1c1c595751aca26dc4dc8d43035657b4246923b0cba19ec33c82ed245e166c3159582a9770f0c40a82bf0e3322dc92781b70e7e0304315940e858b1484a5d42c19be60afc33b83b524d607b439995f1050e531c08b838b056a1c641ca839105822cec4dc81ab2a7a565c91d85ef041e0bb4a6882aa85831cccaa1923c857f0afc16282c129db56ac66c42c1857e0b0495f8815116e493c409921d07261dbc162954d283619943a38715a99e1bac3954713916e493c1c595ae858b0b141cb83c3102a56dc1cb83c3102a22dc927838b06f25602162c2c11be50afe16082c50e26577c1cb83c3102a493cb0783970786204c911956b102a493cb0883970786204c90e82e9075e391c0c3822103da0d2c37585ef0e921d1c2a3854f0cba073c079807d29da091463d8715057d577e66d92bf102a493ca0d47138d120b04aef8cdb072e1c4aaefd5df058957de39b828b070957861c582110dc60c72aefc3930716574617495708663488c3fb8331101156e6ab09550ab673bd45bd556b8aa655aa162c2c52c191e2e3c58124ab5303ec5c1533d916a23046ddcecd10390b16162928a8ef7061499e47198d121c4a162d56f0d120b14389c3c307160a4c40a95f7249e22dc0db89e90e7a1cfc05785a70ef50b1695f8815249e4ebc95f88190fce205445b8813243a0e2c1608117058a533caf5831f06420dc40f987191b76355477a8bff04461c4a6ddd2c1031206a44a6c07301551c4e6dd8bff06ae1c4a38ccd671b86301c1ab82230e27023c13042c58716080cb0342c185820b14ad982e926b21c4cade83c3102a493c38c95ab2a991c4e1748e47030e1c4c11089010cba03ccad4894d2b5556ce162960cab3f18dc13d829a858b0b1408b95df05d256f41c59571ac2a0f0a9c4d5b919b10b16945855f076e0b1407981cf034255bc1c583c3102a493c45b94cf2b3e0de418f42c5876e157c16093892b5a1974ab782c519b232c424683c31032))) (q (ReplayFast.packedGroup 6 0x178438e5051860a4142b5dc05727f90c1e3e087fb060d5ae692788b7036a0c0c39e56b7ad6e33a41ac8d34ad6f0d541ab8cf6ad6b0334b1556b38dc2166ab58c35522415abe060962bac5606dab56c2af0556013ca0b56ab8d521cbab54c025002e03a204bc861012d5a9e1ee83d709a95a96027804d063535966b28812aa7319e4a9c56a381963f92b50c31f00a60c72b4fc5530746070a766c3a31d995a761d383caaaa30e8caa844dd8a8611e429984dcad3737c42468dacad3319c4a145697a7ca31ea6eec63f1bb95a561c883bca91f1b3ca4756938b7216d419056918cba03cc16b568f8b76194aa52c607294948d691a874aad1b07bc0f682d4ad17156c3ae47cd8f9a0cda910d4e10746154c910568985b20b5403e9302ad0f0434a8d56558cba1d12045c08b2ca95a16379874cac1f0ba437186dd279d4bae39b92ea8117022cb0793e51be1022e1c3808b2cff0e9cb2d4197832e0644016567da88602041694333873a154c7908333038555b639a956cacf301340278320a8870b6416985eb048d40de2a19036a58702eca214245a586091408c811d1fc558ee0f581f1063927e61d7963a93ef27dc4fc802ca8db154c1d19223243a51b2a6dc3b129b5599e18d85c3063d581e0e48870a9db18d43a043658fa20d92a69c2950fd54ebe18e85bf2b214ac6137827700ee4a72148c2910709359690e8f20853b524414e42bf82c6581a045c2bf0115089e1cb83c2844b089c11294d2970309ec14c408b9b0e022cb3394ed070e4ac40e9960f04f64ebc1748d65170159ce404964f8f7a543a9d7c0cb063a0c7c0f9964f275d599e3b583872562022cb3383710795599e18e831f02c61cc43089408a5634ac4b2a565d8a8611c2b07c08b18d94ac60e992b0aac31f1446452b18d9e022cab0960f2562490636795d89acb0e7c07d827b0196543c3de87c306621fd49208d64a563022c584839f01f61b3c39e88b524464ac40e255d9abb2543aab0c3872ac2596e3b583caaac3045c0889561078e409ab28c6110d71593ea488298ac93096c886560f98363364b0786372c571f1cb15412181960482b14c3ab0ece0f2ab11c6730ead575e3379622ab73148426b55b38a6a149c26b55678f7a0e84911956aa94b17bc3945207a40e049a816d02d21a652947c2502da05a095c12e90baa9cf07ccb3b54d580e601dc1695483831653529bfc1a704d94cc6a4183caa4ab3e2c88a824f21b540b67b482511ee5408e1c5820f2ca5289e375816d2661022e0458a27074e0ecc9454a278116289c1d583b72515289e51396549e07181c3974a2781160e941b983710716045c5138f030406492c99f82ab063616ec10190230c8e069c13b85e5253a1b7404b4f039e06022c1d28a270752599c12194e72aa617941e3902c9e07022c1d28a2706e60dc41c581171e06080c92582ab06361934811d37f00364a740d385e504ed3c0e04583a5144e08841c5824329ce554c2f283a507520e3c1b995672ac2408c57a8c072c524952513c08b06e20e2cb2495b301160ea41d2838f06e60e2c7818c9b1676359cab587cb249e06dc51395d6aacf336c58e95670f7a488cadc55d5896a1c0436e9592ab531e443bc5567836e289caea5255836e559c513c0c1144d3c0e04583a9078e0e3c1b8838b2ca23c0c81392552b52336a92ac08b078e445404583a9071e0dc41c58223163a154cb2d8f09066a59ba781c08b078e0e940798f0324aa336a781c0f301160f1c1d483a5071e593c07982231e0559465d28af5180e5734ab555b381160dc4ad9838b2c93080cb24826cab67022c1d483a52cce59cc1e39153222a094c1958f8b2a9f069484f532f834a141292ac2232c9d3c0e58e92552aa132c60d1831e89eb0e8c2a9932f29c1022e15f8d872a9e0e2c04583cb0ec6074cb3e81ed09ea08ec11e8cb10e6e164cb284cb185d257841c58cb10696068418f86dd0b3624a451883a30aa63c0a658c2e907161bacb2e89292cf228c227ac08b07160f2c3b1876b03a659f41438117115613d416c865d0bd6091c010808100ee59fc932867d01321cdc15596850a0a37cc6aa95b3243a32c2ad9d4e12b655a1638e81a9061a4e6c29b85310a0113d6b3e88ab01160e2c0e98287022e01f4ab9857f0bde179498184f5055149569118cb089eb045c08684f524aa5a0e0d483190e5913d6011819f0e5a13d429a852f09fd495608b9254ad03105c7d2567d8116074cb3e567f8022006c1c5821105560aa432780e8a43f0e8c90f567d87160f2c3b18df324d61974658921d29c22dbab38c2e9068d598e7c58073204d1e0607d8780ac5723043a055e7ac563e2a72fd21d1de903e60d2826c81175954aa7808b03a603e2122cf571f92047c81040f987160f2caf3966305d259c41a585ef048a00840f682e90716597438787232bee03e4708ce5f1c2159c617495e7071602040d0818f0302091418d80f90b1a1794107930107ca59b41c2566f8f96070ab36ce131d96097c76d56638442090ca7385e517e2558481155e7aaa601dc1749662a5873d5c7a7811b1f05408e7ab95e704be408a045c38b0796022c101826d258609baaa7c2030716553c99f9669863657ee367814f2bdd553e1bc8e4524964e263159580a587080c0d3901b8e4a0c82045d01b0115400e8018ecaa0370ba41a383490716) (q (ReplayFast.packedGroup 6 0x178c204480f84f6203c9ad544bb01210bc21191548487090c120857f289551ae3c683c4905f00d441744b98a965cd21bfc28f28d50bce17984b886db0dfc019862b06da0aba73bc3a31ced38deb468e36aa4b029ca924c8f873a323ab9cc1ad2e71609e79b92bcb04b0e5c1c98391193d608e18e9821a6ba0c6a9cec18f2739570e0b386e52b865882c0fc54b0a9a2be2c0ec50f0a222862a05c15d2815606e7c1824f22155fde2db97f6b0333dfc88382532285605e2a5854d0a922dfac0ac54b0a9a2932c09c0fb2be5604642e8564b01f006c00880e6b01b4a3c940529ba5361592c05c5f10b35014602883f4b013456420c916097ef2fdc5eb850b17b12fde288850f17ed601e5ef851117f960167c28f7f082e3e02c01c5330a4a1362be5d7cb119139ce7398564b003152ca66484ba28e3e0c8859173109645c2bffc37106ce0c72bfec54b072e49e2bfac1eb2fe9574e1c582ab2ba60ababfdc3970ee55fe643384daa90f03a410794872d490bae25982eaafef01441fb57f583de0aaabf9d44108e95fc60b68504afdf18ac019540b896e502abe6d44106415ef6be697bd14b15fb643383f11146170419057eb9f06094c88557e98b6a16e418e57e78b6e0fdabf2c39728c549fe93f873cafb307acbec500f87ea005c2cd40e181c200b2175c2eb201d5f8e2c385950cb15f862df9460a8170baca054a958afe2a52befc39507851b9e373831cafbb547c32c57db87160c7aab4c38b2ad15f660f6826cafaf493ca9557d58b7a0fc2acac0472b295f4e03c804901554a6e94d81c2afa30e5491357cf838e06a2be6c48b08fe296a886c2110b6a38d212fd7cd220a443412f8f72af9b5f347c282551ef95f3612b8253229101ee03d807d2ce1561692e958507095f2e4208564a47348e41e257c98a9a1592be3c07b00e606a2be2c6cf28c7518c39e57c38a9a0e54be0c56525360712bdfcae506ae2c3abdec48717a51e2e3c583c4af5702a430497aaaf775b1cbdcd36928b95ede00e801102d55ace36d96b2af6b571ca9557a1872e0e545c154dd83565e840e7465b8c6e537210cd2cd0432196c23a57b383ea436abd8c00907095d4692788b7036e1cfc0609750af5f498439f57ad831608ec1a6579586b25e52bd5c23904e95ea62d9926caf4f08c49a78e5a843f16fc10f57a581024a72bd1c32b213d5e861a08384ad6f5adc5e18bb706a62f3abcfc69122e95e4ebac978c86830d04bc952bb80f64aec0cf579d808a4c22b7ec0132df95e6e009801102195e66011801d0215555e92395570a795e5e17a8384af2b07d4865506186020bfc8305793828e5e32bc8c35922a55e3e10480a704d95e3636482f4af170604b785789a4724b5abc3c6e528555e160b6931eaf07095c88a5685873a5a12ab5c3a12ad55b861d696e0af030af488a577f99160d4c64d577d8892369abbac7012ee95dee38084b509fd5de67c2841f1f015dde380870b29a15dd63859522ab170e6c1d18d66a6a309ec3f54ef98afe16fc9584ddd8b164d42513c8b728591fce1d682310746154c77c8a2706910bee3f987eb05f60a6a640cc810c6a562a640cddd19011ffe17083912d2a1ffc19c5687804a007cb435773a44a5a52bb8c62b0d9e5dbe9d485332ecd5db605e9766ad975b2c0da47a7ad721e9abb5c4a522e95da610382acaecf150c2528476aecb081c13757638c2209d2bb0c2a90c3e5d7e2df8650aebb009400f810aaeb702f422057598046007408757578e0e4d2abaac7090eb95d4e1c483caaea318ac156483f873220faba7c71b26955d3607282a8a52f0eac94b574b912a2052ba4c6cb096e0bd2163c3a707120b1aba3c2f106915d16118921f875a487aba1c231075a49aa91ac397246912e625c86ccae833e2c7f2811f22e95cfe1cb97271de95cf63b7969b822e1294b4d9174ae770bd4364872cae731cd41798384ae6f008c00a80e89373488c90e89b8ae6b153c6f556858a9e5a12b7cc1b50e7a053cb7c57338dd61412b98d24f2d8d5cbeb6388c329955cb692796f4ae5708140538276ae531d2cb93c8c711962076b5c881cae4b07ac0f6826eae47081c37457218e1e1cbab8fd6b910295c760899186ae335c646f9571b840a03941565719998a19946f85717808a03a233fc57f0cfd5c56177834aae2722d43de81b505fa1cf2b88c55d26955c3e1c883971acd5c3614a8808ae1712c438e570986d65a22a83c26f2a0e09d2b83c5511c015c160c38900ae07178c2cd570186d20d2ab7fc04503515bf6008810eadf74894a2e56f7adee396ab7cc6cf24615bde1bc8ef8abff57fc77c56438ebe590ab7ac815044d5bce1a98d66ade30bbc77c52c3870a0b3616692c2aa0f0124a8356ef82a205543c14e838e123a0ab76c23b05a55bae15596e9809e5b9e2dc821cadcb0bc4b71c6db26095b86911921d28da0de44dc42c7850e225446387cb13710b0e163836105855b7e387818f09be508428256dd87da1372b6dc5b905595b66346873eadaf1b3c39556d58dc21b6ca9c56d3809206a2b68c5b50dd15b3e2f29572ab53186cad456cd836a438cb65c3050e795b263708730ad8f05640da430982b20c22b62c8152d29483e9079694912b493c45b889493730e8c4dc56c393d2230ca16545d8736517244ac1b7112a1cfab60c17f05e95afe37594ccad7b) (ReplayFast.packedGroup 6 0x58fc8d84bd18e4616dc930451b8b7258840fbc7210c1616dc3078a6103ee33e45dc851b17a2136c0a786eb06ae33ac38787091a5234b43c3c54f299a1e1c4634bd18e4216dc28d98450c1607dc68387230b66183c8cc8425082a10b48d791a7233e3fac7cb93231a22150c23c451b8c16183c0fb8bb914c233e439185b71a46146cb1f8d2317a2341a28dc60b03ee341c3078bb914c233e428d8bd186ae33ac387850d1a51146e30581f7235a341a0fbc7230e4216e430585b30b6e183c5308bd117ba35cc1ac81f71b6e1b5c8d841f786b246c4c2284bd06b23fa469b918f21c607dc283882524e6146c3758f910a263dae2a597cb2999146e26d814f0a361524a8981b49a6f0d648d74bd18e461c842dc860b0b6616dc3078a611ed62f44c198f930e4616e42db8fe90bc24cc4391860b14c20d541808d370e1e5df27f4d199060243aa7c9c4db1f260d5469b870f1fd2069c7bb4fe989b610b40d398489f2761147f491951afe105421685432cba466c7c9932308f160ce39185b717a20d64930c5e130652f462db87230c16183c53085e117a24984c1c8bc506a660cac1cc7230b6e1784387977d060260ce9989198aefb16dc2dc90eb305a10b48798f70a4c3183c3058a6117a21bac8d68353178a1c3c3848c011812153c39e9261299946b62db87212ef93dae390860b0b6e183c5308f6b17a22fec36b91ad178a0d4cbbed195082a10b4bbe51ad8e1e14346004f6b8e461c8430585b714c217848d698331b221b5c7b583551a6e1c3c2868d969ed71054216919b27963daac19c7230e42182c2db8a61235a17841ac9331882a10b4998577d8e4217848cd93cb1f254cc67cb93cb233d46b69988d9106b246627f5c44f1f2e469c8cf93231fd53fa68d69195084a1054216844f2346466c7c993231fd14cc636b91950a1a0d641aa8d970e1e34da7c6c36706d2104494683469ed73e342608f9297d344bc20a912895c33dfc20a8f8095bf3e3420a8f8e89fb15342b284fd1e4129de7b584151ed929860ec8a610e46182c53b8adf0a22611a530c7230e4216e430585b30b6e298453b8be915be4cc4bbe8ae12afa1b5c683577d826e49f462c863f3072369a570c7230e4216e430585b714c229dc56f93312afa341c0ee8ae10a1636f48d8870f06aa3512998cf7709823f14881825923612b7e53b8a610c1e16dc2d9860b0b721c84391983b03b22b7a8c7c47d2cba4396212977c9eef4cc47d14adfb066136cc22814f03ba2b8456f81b5249e21747bb85650a9615247c8cdc50e0e36f27bbc47d2cba60f256fc1dd15c2136c0a7850f03a63ddc04790e515be292c27b84f1036a1c1c3de928f15c53dde7c898491ee21c3c25784d50a42150c28084a7307a22ac7bb4f9188224a7c87298491ee212bc26a8543094e60f47bbcf77049a3e42872c42d0842463c12c90e4b09361247b8824d1f2d6126b2f8fa3251a10547d558339b6e1bac0ee8ae10a1e37e438787073065611e0ee8ae0b0770764c1d58458a66149426a583b94ee298430785b30c1616e439087232afa60ec691927d15b631dcaaa81f501963f5ac21c5552929610629f84d5307f14ac2b9583db06a2b0c23f8accb06b122c2438da6b06736dc56d848b306947f6c1991fcb06b37f4c1a8d5e95c35a6c570583b8b6e1c840d384daaaab603caaa5839826211d253bc7230b6629dc8c1580d80860934c069141306f1f6c2608c059ffe0faa53bc7230c163014390859d0b7216cc2db860f14c2076493e8a76b01b080412683012281542ec16912f049a467a53cc1a71f8929de31b81dd14f229dc537848f301a31542a4950b018260bea8981b6b01b1bac3878707186260d462d4a778c6e29e422186eb0912143c2888a77301a60bc639870f0e0e30dc63c9835873a39ce2a58e72b05f136c0b2950b301e02aa53bca75305e29da53cd69b14f160c62a184d4b01b18dc0478fa31ee23e5c7e2940380861304180913ea66343ac12c9198980b16dc30585b90b3a1c843918be90c6e18d40ee81d9094e301487f92d9a1a2470c8fa8e770086130489fd2d907d543fe244848f157539de86891f50602469a602d69b15952fa639185b323052f968d790ff049a44fa5c8d28d15df1c3c455451b8982146a530c1dd0e461c842dc860b0b6616dc3078aef07762fa45f2863714c22e4425e851117ee2e340e98707180a2bb4c038a592c8a123c73b8b9a97230eec5f2863714c22e4493ec38926612e465c68b910a1e150ca428b9294c35a6c5ca8a61180b038c1564be98e461c842dc860b0b6616dc3078aef17ba2fa46024beba4fa0faa5f4c5110a1e2fecc178c0095df0774c188aef17d22f745fd8c0508fe143c60081d30e0e12bcc0f8af7301a30225f4caef0c6a0eec5f2d1fd235e43fc8e583010086500ca174aefb0622f4c5f48be717c612242878be503a61c1c257981f15de60345f55831b0621b5cc1a8baf070e5ffc1e55835b06a18d4c19c4c1239560c6c189833306b2f742888c04b06718d48fe583197a614445f3580d89aa1484c0641b1836221729abc54126ae15cac17c543290960b687a841521d54b9e31b92e6b05714fc91853bf8716080c9df53adaa3e194439b93aca6d306d49b481c2aa5f152c2b2885b10ba487445b94cd0e7a1baca97542b85d250aac14c6372b0d60261da8756ae6b))))) (q (q (q (ReplayFast.packedGroup 6 0x454230841b09ee3e44134912e89ef4fcc21994391ef5118689a826928723e4208ac03b012e092c53081f70e421c8c08a8f91009609ac1fb84611cee47d425e8579034a42da230c03b0e4604547c8841b1809045601d80970e421c8c7208461022a3cec754843304d638ba08ac7230e4200ec08a8e4108c2104469b8097049629840fb85e10af610cc86881eb2882219c25e8579060641e420483d709ed15ee08a93f30e461c8401d8e4108c2104469b83d7012e092c53081f70bc23dc40f5944110ce12f42bc83031ebe102427bc70109ee2f442cd457986560d6c400857b0d0615e2720d1f5086622769f98fc488c32984391803b082234dc1958097049607dc18085af08c20fdc25e835b0af7200c400889d0d0615ea69bd0b708664fcc7b34bd188761342230c02f2571045601d83d714c207dc39085e10e460dbc39a87371e9a3cf42cd8433083607ac0f6963b1c623cc47558ec721e61044180870f1d2a0cac4c8403b87ae025c30881f70bc21c8ca1d803b28622f44230837706de1cd41c087371ca604542cd900f1e9607ac0f6846305623aac76382dd1e920a5c15e895288c31c8c776803b08c200ec2f0822a97a300eca1d872317a250e47ee4bd1a8761c8c530803b08223f3c72087211ff2390c04b824b06561184017805725723f5a230c78503ee1c842f083f707ea118422b84d117a11e1627b88ba807750ec3918fe5012e1c8c3c291151a6e025c13587231eee00ec86d4f779a6e025c391872114c2092c7bb918b25720cacaa74f77812e09ac9a04d379a6e1c8c7c9478584d23fa204bc723012e3ddc02580110f0a3fa67c58f93884245a27c8cf91084210cc8ec4f919f6e106c7d54f8dacbe094c1268f708e8f1d1c8ec8425236d3dde04b80110e461e146754dbf85fe0c0483e4db58602351e2628bb299d733ac8b447858bc21e3a04bc7230f0a025c6a1cd37085a457269dc42d236d34a66948fa3084a3eda694c433085a470a04bc1f707ea1c8c3c28d291a6e10cc04b846322e9025e0fb83f707ea150c2f086130e4645d4351845722d207dc2f088bb255e1c0427884f7012d34de3918f8a9a5310847c5493d882a10847d147858e461e1449e8ceb882a45723a3c3fb08361d1a3c2c785127b1c8c602493b927624f41a98936980b4fcc8b44beb849a44523c2c7230f0a50ec20d91748f0b07dc1fa83f70bc2184c3908723083606943c2811727ba11ec00f91750c2a1a8c22b886d034e150c9d492310a5614d4258955728520de41b983470eb61c723c2c7850e4645d25f2c4770a6639223c2c1f707ea02242f086130e461e14351849908f6253416b91152cc655148c34bd1a4621022530c72322a51d1e8e1841523b107de1f385b70b661c8c53081f7239610548f041f794c21d1c1f381f70b6e16e42ce87210e4660b48ae84150086467c8f1942f09821f6c31a8c0494f346648e690eb215a44a4195830106b515ee36c857b283129862f093cb13cb1d1c1f381f70c1e16dc2d985b90b3a1c8439189e51f8210b48e549e593ca10842169199236e47348758411006a42b495c8327065622ac89449e58c6e18d47b88fc51f461304234804317d51d1e1f3860f0b6e16e42f0872313ca1d1c7bb842d082a61247b8870f049a597c7d58085048d1d1e2db872322ba07dc53086370c6a27941f3860f0b6e16e42ce87210bc21c8c212841525b229e4387964b2a166034864841100f24c8ca1893c50e8e3f5c808908d00d6440401e832b057a175c1f59259045d29e620a859d21e65df4a0191e294c30f9c30785b70b6616e42f0872323962f9420a8077048e478438790f293cb2f441f349e3a1a2468c3c4c30520d11d1e87584c122050f9e0fb8a610c1e16dc2d985b90b3a1c842f087230bea1e246b6874707ce2eb453c835719bd0f9e3a387230b7216cc2db860f14c207dc6b689e3177a0d4c8cc91af21c618d431b83e693c71c8c53097911ad91d1e0fb87230bc21c842dc85b30b6e183c53085f50f1235b4375870f0e1233ac3a3979117bd1d1e2fa86eb0e461c842ce85b90b6616dc30781f70bc229843c48d6d0e1e1c2467583971a522f644f189e506b253148cc91b1235e438c40986d30c6a18b490e92fd0e8e208433092329a5329846b686eb0f0d33ae68487871a05315e0a78bc498031b5ca314bc5872e56923c4c7891ad929e68cc91af21c618d431b80432a751e26190814f2ffe58843c483912b491e263c48a79036a493c40a82271b52142c5e2870f0e1236fa5e2cd410e0e351a53ccd431b6a0ba48fe95e10c6e315a3c4c7890e1e34f23c4c7891a821c241748dbf2bc20e5cc148c548f1329e438485570eb619740da87c30f8e1e244608697285a11f49ab8d3a94f3160c375871d05d257843c38c5b1b7218dc8fe4787872e153c28dd4ef044d07de530860f0c1616e439086eb03ee0c840a7851b14f22f746b983571a8a1c3c3848dbd0f0e371253cc7230e4216e430585b70c1e07dc28d8a792afa3ddc5e28c010a1a34a25e2c70f178a3e8c21091b7082222ac856832b225129e667587210b7207dc1908723085a130453c4ceb83ee183c30585b9082a33ac694d62117f533ae2dc860b14c207dc28d8ceb06ae34a4b108d5e9a531c8c39085b903ee1c3c174831d1f1a45a2675d6211b21146e5e887230e4216dc305851b1b6e) (q (ReplayFast.packedGroup 6 0x5f42e7881f10424b4c27e85750e3e3c1a2bacf050a0f139c96a44fd80ea03bc09d8049000a5124a0b82f702fa173c40f882125a64ec426180071dd6095427e871f1d8d05f67898e670986069474484e927ee15d4a32400789ce001c4264005827601d40028f131e863cec2d684e928ca069c73340059dce00140be80750b9e141c710c2551d95141e75a84c127ed05f600281a51cea095473e40058a6a149c26a800502761cb2002c5cf00ea03bc94f8005276239e2002c0ef0bde592c193853507f614bc94f85010dd611f403a8733105a20c4944840d24e613f40368ecf0982141c002817c89fb03bc94f8e7882fb13a46fd851309fa05f25cdc0632765250696987370e6a25042cd85ef25f63ad22d4cbd70dae2eb209dc5a91c4203bc2dc813b011201d41c083770e6638941ae82d520062f7c5ee86651735388607785b902763b8a437cdb10cca36ba2d4ce13026e03bc70980490b521aa4055805b1c4116a643785a91c4d21be0778049259621bc055805b1c4238963568eee9c4303bc03a83e7094a158c28c8eea90df0e041b78e208b5338642d48e2510de3ddc716486f9c5638641fd80750a5e149c29a86eb09aa13fc260886e9c4b386403a80ef289238243908e2d09ce519209dc5df268d01d603a813b1c4a51047424e4b81de14e429384731c7611c2712ce4b1c4a03bc02981672dcd392e03a813b01de38f4b5d8e849c7b149c29a8eba9c4b38f403a813b1c4a10847934e3d80ea04ec21b841f1c39388609982ae80eb04ec769841f1c420ddc039852f00ea073c03b813b07020df429a82d31c7a3b6c2f085df06a214247718e4b1d5e3a3473c4e3d9c42008439b873503d63aa42cd85b9082a3c4a710c0ef009202ac09b80ef0276149c29a879f2d763924a20489b91363c8c20f8f34913710c420d8f268f3f1e7c21284151e451e7e785841b1e1d04ee44d813b01de012403c97d307b20e0429c81eb0f3e4c8c09680bf005a3884a058fd49c4303bc1c0836f042e08742df82ae8f3f1e7c2188ed6913710dc3cfc8331db5003644d889f24661e7c00680d69553214c757413b827638644198e250862388407792cd0b8a0e041b78aa910b20aba09dc42b106610b47128079282203bc419842d1c4a01e402497d307b207ac429821d1d7a04ec2128f348277079417b83cf070214e409681331c9e38f405f8067005a565409d8e670986229a419c1eb0b723cf2077c833254203ba301cee70c064df443a4e318e6e1ccc344868b0cfa3b8a077c0ef1da527b601b92a493cf16fc76f48538e6e1cd41ec980a89a719f43528e3081df134c709883304ce3b6c419824b0e6e1cd42e7842313ce0f5c2e292f510a64d4c301868913da1cdc76f80ef1dad27b63478ee290a720cc4f38ea90bde08e411a87370e6a17141eb92f50846173c43992d303fa13847758ee310a64e0473c94591c950d1639a87330bde0d1438e49e79d9e092c3cc49e1886238822d0c5a11dcd06ce3e381b293571cdc1c083770e6617a49c382d30d0d20ce26982750c1207ac2dc8f3d1f263b2c26987370e6a3aa42cd88331e1600dc742824b13561c8c79849ab9d723cb497f87e3081e258a419c52f06ee1ccc1be8535106610644f083491dd627b44d586f309fe279a4f0c8330832149c29a87230e4213544f084c11e9920ce4198f1b0e463c7a419ceb504964bfc3f1883326ed3e4e2698e129eef1c8c7184f3d8e6e1cd41ec97029ddb178c13a44038e6e1ccc2014ec38b3e1a2c2fe4e938de63c14761832b1d253a167428e1908423c2a742c415085a3872269ceed1e7a134ca3b841f1da539de20f8ef689a7069479e8eed04ca09ac1258f771cee3d2c20f94411dee3ae47428f2d09d64cd473284d30e593dde0d2852f0a6a54da7b3c42b08623c3a7a5c41f08563c2a79ec26b1db53bb61358eed1db53cee0d28e889ddb3bb41328eaf0d063b2c84181a51cf13bb6132826b049607ac4398edb1d5e3b2c7768eeb0ba24034773873726863b3c301935310ae3b7c2f386151dc61a3c76b4eed8ba2180c30093530b463b7c7678ea90c2a3b5c9c9868f1da63aae2f48ee29d531cdc39a81eb07ae17142cd4e958b4e130422483e29cef173c2e88eb89ca7168c2d08f188d0b1a142344e4180ee012413280aa9a871704c154d3b890a18d477846fb8c6e18fc56645d989ce176437d4d378bbe1a843094d298cca1dca675c48f01f624f2602c4990c9a1ad25f4c3950a9a49e25e8c6371de129e63999618927b1534be0489d8a9a3bc2400c38911290f9e1f385e10c251f6e40a8461a49e22dc1f5d0190e7908062d8913e822b00fc2d78200812f0e2c91d95f70d0100ee53087210e46025c125861100760454230880104d609a489a9129228243242d684c117d2010ca1790f30fb21f6c27092731ffe14541f58563088604dc25348018e4600ec6a147b3927a34ec7d5457ba5423dea230c72300764574391803b08c2104467544618e46025c216857b08c209ac7c5457b8e461c8420a842d113a478a230c72314c2025c01d841504961304230982d216613de180857888c31c8c5308097098210b41258461060215e484f44618e4617849e58f70822b092c23e8d290e8e09ac13490f30822138408a8425239a43ac53c90ad10020cac03587b326e24ae208ac425225100ee04b87230076) (ReplayFast.packedGroup 6 0x216c42e88652446493c45b878d036a06dc39e873f029e0304367862b08f2137429088fd2a1e25bc4a38a2312c625149df899d0606261c4d58119078a55444e781d3124526ae1ec83d715bd261e0d295213039258e23e88b11282209442e924f036e030445b873f0c5606d40a783d70e7a1b3c26e83cd11fa276c125808f003200844ed80ab249e23f4a87896f116e1cfc315873d036a16141ec83d72b4e267410e830514ed251e23e88b11282209442e924f036e030445b873f0c5606d40a783d70e7a1b3c26e83cd11fa543c4b783db08f214844ed8021003212944a380ab128a023c4a2858d00421d7ca6d92ad13664a744c382231ef5251e39f862b0e7a0f641eb961b133a0c0c3af8611233e466420b91aa904b276c2b2850f0a8e152c4108a19104a288a4a0c3cd093d114e22989e8923b07643b743cd916211f40e881d9079923460f381e90fd50f361e688d1123a27242a697c3072a159442d885d10ca488c927878d240a06d40db83c100ca04f4b5c88a69163276c2888a0c90ef0e7c6754833870e59fa228c4510e7d112e1eb83dd089520861eb83dd252657ec410482587b20f74a9f4453819a114a410c5432d4d177641085710ada1772410c3d723863c3c786867e8f5f0e5c1e0467f8ad615bc9234603a49e22dcb1c81b68897180c26a444988961124aa64603abf6135a2ffc4c1098657ba2eec3d71e3a3c7c2b492468b471b3c31596ae8aef1aa415645758c3e188c16c456782320242283c4af2b72525227ed44b3009134e26b94ad09b1133e2428d9e899711fc2448dcc880745ac12d914687d3118c2dd83f1099e132c35593ad0ace12721f1c61f0cfe194212bc04307d105f62f6885682771c2c27f40efa76239f203acf2909ce4602036ced309ce3baa020ce211d5d001600280ef2d7651040b38e3c806f36ac6d88d3d2cd62d4a002c57725423b3c01b804100ea00142bb88331db61a444f6928910ea2082020cedf008200dc0778e3b0f5e3b3a020c03708fa392c03a80ef17a615dc419800503d63b6c76f82570b7e2aa201ec68d271d0016002803d10663b4a01ec577007a3b6c70980411dbe0f6439b873503d616fc755859a80833b3c2e580370d1e01d407785a30bf621d49449009103e0104283944900d9010603a85cb006e1a3c2d185fb10ea4a2402084c107c6069c09d403d87b200dc03a87370e6a07ac01e817d08063c4c7a085e90b36170c7a18e95104a1ec40d281a71d12399c77d83032745100e767840300f207ac42985c301de22ac2f892752521100e01b83d900ea1cdc39a81eb1dc617a42cd85c31d5e17447738e95251221d4845417d806e11f4725807501de3864224966d17a500f601b868d0cba18ac23e8e4b1d9e1acc87240378aee20cc76d8ed7000a13f401b8f0b1e2e100c3528f1e806f13f476b8037000a3b4c39b873302fa38a42f484d2806f15dc1ec84fd1dae00f403a87370e6a07ac2ba85c90b36170c2fa80892cda00dc71886028aeb17d4044966d007a01d42ba928910ea4d4a2bac3d90e6e1cd40f58ee30bd240142cd85c31dcd13f676b803d0b3e17d403a868b0b9615d42bb8ecf1c263b2cb36803710ee17fc9448879081e177440f89631dce03bc0f585c3289213f243bc5cb0d16167c03a88750bf520864eb8eae8aef00147694575800a3b4c0bec0ef02f913f64298e58807b001476988331db60f6439b87350e6607ac01e85e90b3619f42df86a51e910ace95089aa807b07ac01e82b313ce214a159c0ef1d5e095c709817d826e5f4a01ececf007a168c03a8ee30b96180201ec07501de21d49448edf1c7638e401e8ee5088620843558eee800b0acc39b873309fa00142ef867d0d423bba002c4fd1d9e15dc224844b000a03bc0be8e3b0d3a390a0bececf0aee112476f4005800a392c4108f3f02fa1cdc1c083770e6619f408985eb05a505f607788a91c723abc027817d01de095c7098073025202aa27ecee3000a392c76784fd0aea3b7c410c7372ebd13f627e8ecf01de38ec2bb87af889638e22bbc0051c9601d46cf44fd800a392c76786b30b721cdc27e86511dbe15d6224868d1b9913f603a8d9f0892112c76f80ef1c7613f20bec17d1d9d141e0778f471c7638fa0bec00502fa3b5a159c0051dad05f60be844908960aca27ec6a71c850ace0778e391c763b7a0bec0ef000a392c03a8bd2827703bc224844b00db39a471d8e32800b01d407780050276173c0be944900da4b1c159887325a613f4736871f1cdd13f62e7850680db05f42e1873501de512409d85cf000a0fec03a87370a5e14d40f58e631de613f42808e8100da13a49d88577128e20c475a859b081a17bc9c6832f1e3513f60be85c301de51240f58075000a398c0d28e1900c64ecc3c992d312824ddc78d417d8276173c002807501de1cd429387330a6a07ac26a8e5309fa3c64300887310ee4b4c3d793b11d0205f42628e63034638642d4937703fa0bdc78d84e11de625041ad857f116105f629a852709aa05f227ec13b000a1e642e7807509fa13042618e2b1cd6068c9638e8f10e64b4c9d844fd8a6a149c26a800502fb01d40778bd68277001409d807501de149c29a8f1302fa13547a184c117ad05f609d8f13000a01d407794492b66399c2618bd6800b04ecb3680ef000a51247678e5d01de01d409d80052892))) (q (ReplayFast.packedGroup 6 0x1403685f504de01040238eef06de0ddc399837d068e1da42d48bbd17be0acc5ed8bc90dd61c7cc00831d11962eb43c6889786a65a522d4c0471dde01b41ed876906ee0df41a380050bea09bc020836f034e0c6c7658eaf1cba39e4b5b850f0ba24cd21edc0470ed63bba023c06d0bea3bbc002836f06fa010413781a5008e0f6c159871f08db0c7453b8bac87b7012c1bb837d034a0d1c00285f504de010429787330a6a0f6c38f846d0a0201e405581db123911b61be804b06ee0d1c39a85270e6614d438e857f17690f6e2fa872d0a6a14bc281804b08da17d4002873706de0df49ae968f0636225c7ea8e7707b638e4232889a87b71ccc5c48b9717262e1c3798e8c808f3bbc03681a5000a17d41378041008e1c7c159842b1d9d0ace3998bdf06ee0df41a38bbd0a5e14d42818e9317b1011e1bb837d00da06941a380050bea09bc020836f0a4e14d418e84d5008e2ef42d48f011d7e0cac7474047800a01b42fa826f00820e041b783771e963d9c03c932305660aa416a8b99008e0f6a5ccc47d000a0df41b7831d0e661e7c5dc8bbb170e2e64332869499cf3cac1808ef6976b43c41fb493b929a100203ace2d000a383470a837706fa383c1a4824d28ad01b676d80751dde339c39285270a6a01b42db84d51dce29dc7098ecf098210b4680406d8e6a1cdc72a872319ce0ddc1be806d03da163c1a486130ed607b47659003127501b600c87350e6e39543918ce70e4a14bc29a8f3d0b3613fc2f28a7700da400c5da4e5580325f6474a4ce7800a0dbc1be8c2b8e4a0c724aac5350a5e140c1be8377069625547654a77800a3b2c74d83011dcd01d676d8eef034a069c03a804502624f743918a770e4a1e7a53bc5350a5e140c002837d06de0c6c765837706fa0d1c4aace791dd60cbc2758ce680eb00141be836f06363bbc39b83810a72149c29a82a91d8e38e475d8ebd10d6135c03a85b50f3e308461383e11e321314731479f800a255203ac5350a4e135c39b8ec7000a0df41b7831b0e6a1ba403a86ad0f3e25567308e9d1d4a0c0c72a479f9842255479e879e80eb1cd4002837d06de0c6c29a852709ae1ba403a8a771cc2308461583e10c6a3c52730d2dd06020c14730407580321cdc39a852f0a6a25b463b859b1e7a18d42f0850100ea31ca763c5b31d3d3af629385350a720e041b7800505520df418d8eef1c723aec4358c2309ae5cbc62f4ebb88f216dc02583f70e4a136271cc0051d3638e414b8ede9d733424b978db89d6b2c94b978b549d571794134964a9d3f1a9c3294e958c124e92746c0051d4e0bfc736451980c6108428c4e89a5423b4a742c0051d3539d696d83be93c310dc4f04e6f89ce36aa44bc5270a6a225a236c00507020dbc154846d141939ae6f78cc30cca37b2437c86f195539a61ca8e67ab8e06da72cd2bf244a55aa729c48f24f11f2600c82af055602d43e4407b80320eb414382e9247a57c40d7836d2d4a00b403d96ec9c9f0eacb454e4b86f20dac18d4e4380ae4b34a0793fc93cb17844f2861280d302b403440e18032036c0704da7803216fc04c44cf80320cfc00444cb8996133c6d34e3f888611fc2678dae9c7b053cad24923a44648749028923299938ee38794fc9c67155c3aa4e3187621d6a714c3a5284d38962a5935a9c43123c694c3a11a5133ae8139781230d2f5e1d3926a944f152c41248af915e289c1269648901f0e844074bd393724a0256fc29722d92aa60668fe294ef001474f84c11d4928361c08a0c9463606c8684a2b800a0aa2513d10504a24522512c21d0555105e7d184171f55288e1cb874b242a089a50ed7af29c1105e20b8fbc943303cc0608138941b001415549f7800a0e041b782aa93db048c0e249e786a6276ebb9945c93af0e1c1e549d3944e20524e7d83d090a43fa4e4c4231f3525be1da896e93675f5c42e49ab876e0b6a07cc0f9068d26761d793e8930f0bd4961496f8cee0b624b1c3872979251e17483b11d6125163d594ca92830e941a3492984060c82491c16d2e65241645a94ca91fb5cc442e48b186b20f12447c3b12cb120962438564904305b490247a58dca509233fc26b043917762aa84fe8b2f15542804593826e12922c6c3a725c1161644787a50201112e2aa857287bb1c7c07843db826e02aa1ecc415083e3e721ebc3872c510806021820081d715341cd929a8033276c00c844b07b20f5c1ee83db01d615c420a8f2e87bb112c1ec83d70f3e15c420a8f3087b70f641ed83d707ba19fc3a3856d0ad214f2225c3d907b60f5c1ee85dd08fa1d1c2b7856b0f3e03ac29e401987ae0f6400c844b13b6161421291548b0b0f648af444b93b60f5c20d841522ad0f36217968080570e54a314027884a10547d24021aa8206d200cc44b11620f3450e802b004200641eb8027026e24140d3882109b627dc36795da889720940da87c711821cf436787bd243a22c41e68a1d13b6164c2c6858507b200ac01080190b2e0f5c01388210896136c3d989f70a420684a169495145628943af86ad0ed628c439689d30a9e5afa412c8b1079a28744ed83d90056008400c83d707ba009c0a788250d9e1cf445a88bf24461f14410844b0f6606a44fb85210e3e05b44f484ff120a28940e881d91252274c2a89202904b053c1eb84da879b22c423e89db07b60f5c1e68941104a) (q (ReplayFast.packedGroup 6 0x95e1be8287070e503c15485290e72095a400c80110b9217e0458ad48e73083c2df83a728022f5c30f85df0e71195609287a910be159212bc37d074e0e1c14382a9249648f4294944324760c3c32a82572ae519561be83a7070e0a1c154923b061e503c1e58bd70caa1cb2472d75f055114a61c38287074e55b402685292f8e2f22294d31100fa2f5a026c28706fa0e1c1d3804d2b760db41c2404d874e0a1c1c3837d1b4e038c02695f10b520f2c29485710d4a129229dc07f010a0b4a294c28711ca486c1c383a706fa0c341c285291b4e14ec2388211009a059c1fb4da7874e0a1c472921b070e0df41868385035e0764a4348e586fa18ac019923d074e0a1c6d3857f0c9e23941698e07048e076468143d9a896009c1ec8f989c0f369c2d981a726f5369e1d3837d0c5600cc91d8311050e0134af885a90c3e1ce42f385df0e59342636795ee86fb0df41c380051a0b59a418e4a0d85b25a343cf459d85d201ec39a8005141a167418e4d03803600440744d018f4a219cb104ce784ca592a66fc3952b8a604a5efc395242d064e25b81930a051c4638b871101dd2f6e2a6981297930a1c5e44bd9850e4a545e4c2d324b6369c15445858b0a19b25ded62d0f5d2ed692788b72df12eb691192049753156c3aa422da49e22dc0da92430e79018601a824f00c2556c11642a185420a941c24b99865e0cac8894b93a13a0cb48474b918b120ba42c5857f0a4d2e3696697e108e92e1e3848ed88acf01fc95b405d8d860b24374403180ba00c42b34445a44620dc40481c50166186422287ed0509278646388c9249e1f444f04a79916a22fc91187c513c30714453c1b5114e06da1b7c37d06de001418d86e8925715549e6413b8aaa12bc09d491d8302062c0704019803255a2486c019267923b600c958491530064aca489b80325aca0cbc019032d1dee00c877a910b0064bba487980325dda43ac0192c1d214e00c953890530064b6a479f8032565a3ccc01914f11ce600c957e8cff00649cd46018032566a2fdc0191219173e00c96248b7b0064a9945a9803238da2d2c0191255168600c8ee0867f006419f4099803202622cec01911d9166e00c94d08a4f00649e7451b803239ea236c01927f1101600c938a833300640cc43ff80324a621f4c0192a450d1e00c94be868b00649ed42b380324c020fec01925e903be00c859a805b006401640758f1e1624220406d8ab61c1c3aa400d801a1b62023c0490cfd010602583f280030064000824b00ea011c02081ed00da17d477787370e6a14bc29a82b30b421cb42f7929f1722166c28083450b7a173c07781fd1cfa3bfc77e93b1269a20a2077c5cf049617d400287331152498c34486a50bf659b4439840125a6096c07742b383da14bc29a85c10e3e214c27f82b3068b001477b825b1d450ace0fe8e6f1e0907f612d82b31b55000602092a1003201d4023804103da01b42fa80050e6e14e439a852f0a4e14d40008ea10b9e0acc1a282f7068e17bc2cd88570b3a1e7c992887325a64ec40fe8e71034638321a3c5350a72001429785271d420acc39a872d0b821ba425e90ef0a2d0d1602080010a6a14e4002852f0a4e3a84159806d00ea011c2fa836f06fa0d1437584ff1a06608439643458032010400085350a72001429785271d420acc036804703da1cdc39a8ea70bde166c2ce83fe8567001427084e709d23a9c1a28e7080030064036804100ea011c0f680050e6e1cd41b7852f0e660df429a85a5000217049ae859b063617242f7860109fe21d480a82b3175a342468181ff047200fc66f86f31cd90ace00c806d0b4a010402387350e6e07b403a80010b82166c9ae85ef05660d1c27383fe868f3bdc17f8e6485673a347824001803201b4020807503da17d439b8735000216f42cd82578bde1cb2000c06d0b4a010402385f504ae3bf47948f470b9e4c94180887510e64054969872d03fe4ec40008e8b080a13841a2425780da1694023825719ce1e7c2e7932510e621e4969840f27620acc0d08e7c85670c044178e8f034638aa12bc00506fa0dbc18e806d008e17d439686eb04ae283461042578e66011c6848eef0c6e341c3b4876b1a0a33bc2a583970a3501d6023806d00ea3a142d282571de63c2c12d85cf264a21d44398879202a4b4c20792c9276220bc7318e810346386212bcecb04b6516c15982570f323b4a12bc5a50e6a38747158885264a0bdc43a9289202a095c97e8469097a1ba42dd863f1c4d0ace12d9407034e397203ad2a10081011e0368041083e3a22020c06d0bea3bbc002838107060dbc1be8041008e09cc15989e1068e11b403a84371c1a38ac2158e190b824d741f48859063638247138e0705620bfc14b8b8688db10dc70a4347886e383a03ac00506fa0dbc367831d0bea09cc0208377086e3834180841f00ea387420883471c160cac5d442b380da17d4002804704e601041b7837d08da01b402085f5000a011c139873317be3bbc1bb837d0d9e1c7c1a482b3177a16a43b58bc90e7a22d490e8dc31dea2bb40c48bd88b5301b42fa8005008e09cc399804117be0df41bb8eef0e3e0d245de839d0d9e2f742d4876f17921ccc5ef873d1b86075457645a98e662f7c0368eef06de1db45ed83db247e1ce45c6862b14190f6e2a588b5117e4874420874b0d1e1592023c1a507b6) (ReplayFast.packedGroup 6 0x25de0f58c5712ed2fae3b082da94670e4cc1445a38716168a516c395305127f691c923e9217242c3b0855703aa1004014801f29b6067c48a89fd145338f40d449fd83d6069cbe28320925b1b3c40a8a2d0641242e5f5840103da07c46b28a2903b6242c51981d51c1224b44bb85510ed238344fe89e90f7a488caf181c32f0a263a519c4010b1e166438e89bf07220d5c4a789770ed2540a4bbca33305225dc2d14d65880207ac62bd7e50d9e315c1904977871625da5f5c40103e207ac0ea8e09172628a449685511aca2fac0b681c326d21f2c0a781db249e0c6c485838b2a1e25da6b2c1eb08022e4c51481d5125a154470481f1137e076c0bb8b9926d20e2cb3b4beb83d610045c981ed03e259c498f8367131e0c6c0a781b50f7a076c91195e312152e4e1cb8b92973326fc4bb920f12152e4ea5b948f1779255e2ab89569377155ca7d49b78ed23b424d2c1ed03d6432c46f8305034241624c5c35312e7530c39e49698a9a580a4abc7651da1254e88a97a322a5252eaa8969129c124ce2a683c1241a204c40d80c1244621040e2856501e611f409c4915872a0e4448a492f829e60aa48cc1c501e604e2487c2bd2215241e2a5874a920735943d74653ae4a240c39287230c225f640f681eb034e0694190834d11be26444ab85950b0e07ac329890f22fe4354180914a92075c94bec824b034e06941d4c1ed07521c848a9909f222a463483284eb250d0ea60f583210e5607ac530803b132a36fc86d400980120ea41b385a291bf237c4818b932129240e19a8b992209237e8a88b99213923760f681eb21b623665f5915291ab18dc2448ef08753236400483a7074a0eac1c78903075226944bb89bf131e09ec17087eb0f962f6c0ec890a8753237400483a7002e00941d4895303b2237c07396a28753240c46e8009074e0ea40f688d529c223840ec975c91c3197467548d5920623243e8956b11c223243e8956b00120e9446a81d911c5235646487d12ad6231c004838f05c24d4446a490380120ea448c48dd878e002246cc40100120e9c1d2838f12e626dc4c589a304f60b8440487bd2a1e076448148d583b22372004c0010011168e0f881eb1a090026004896887931d2c3468564801323541e481ef003e07c41c288d900110f261e488d50b462364483490f8c6e26ea483cfe503d60a5c86d48d9802e009409880e691ab168c71588d52fb207b40f588d924aa24ba46cc38708025f6400b802511b2241c48781d901cd241e0f681eb052e241a487c1ed03d63f647a7824f1fa123664a581d911b2543c3de922303a6243c2a698132d0e24ca46ac1ef03e22352715c1ef03e20f2446ac38503b238aa2d1c03324ba168c46a49418e460d2249fc5950b0e07b40f588af1d3e452a46ac38711aa0f24470893f03b207ac46e81a503ea25044718e2d86aa438a49fc38711aa23840f581ed03b223740fa89079ed2432c12990ba91d7432c7be824f220923860ec88e091ab38b449f83872e4a184420080a903a6240c48388eb11aa122444e4e2d83da07ac136893f83b223622d1c0330b46497249bc9a9091626da2d1c1170b2a163c2c38017003e38b432997e30b461aa4231878f126e5c94055493783da07ac138902d09fa24fa2d1ce2d002e009408b80e7070e07b40f58e392fb2168c7e88fd91fbe093449b83012c55168ebec81ed03d6168c518811f1c8b3df47b4824d1ee538e671c8117002e007c0554e398b2a161c5e386529c6f41848a34e2d8792460a715c017003e009407380089c3b07bc0f883892fea5fbc1c24e1987ea135a6d3c5950b1e1d646d387549c27163c2c381ed03d6184c4574e1181525f62200c401029e07740ea89991c2227140f58e151c2606d4496924f170e205444b89149c2b0e54ad24e11938a1d8470495a4880307742004a1186a62806ba896c4880326640ed81d5123227141ca801f03d600940868e110ec215ac2b883c310262054911921d249e22dc50894cb2d3e3c840b686eb140206a49a596cb080138461ca81eb1c220f0a709c2271c232054707d24f116e5ae4b664e0d8a823b4424a852d0aae383423b80c1036e493c40a8227142138363159586928307b40f889409c173c844d24e09872a0e5c4964e0785c20c221a8c1ed03e20ebc0cd870f06a1369e1da8680978f1844b924af386aa0d644d344df831e137a574c55103da07c4a2e81c32b6e26423ccc55b2ead1ce63c785048df715342a98df28b7b5f441e245a3819624ba167c5bd059d14ee053820504d914a633b875c8a132af41bec48b09122b5a1bdc2310cd50cfe2478c6e84af1bec538863514f5013612b836d06fa0e9caf88287070e0decb5285a90796013418f831b04061c9419f94d50a7607ac03d871f1dd23844294876306f606ac1c3850915f22f1c60195cd28b914a6298853709fd142638f85310a6e06ac2848ae90de613fc57945098cba14c429b84f502da14245f79549177d095e1be83a72be20a1c1c3925d2ada095c06087390a52486c108804f0b521e6428d85a301c6369c0e98e070a9660ba703c8010aca15345b94da783a6369c6fa82c716e1369e247885f948e0b1c56c45a383b20a1c1be923d04ae0e9c91d85291c8a486c02785a28edb0b6404c82d28e730e9c1c383cb0eda076442f45a3a612340ca214529809a095c15385a30641)))) (q (q (ReplayFast.packedGroup 6 0x3e674589430ca620841c588cf06ce10040f681f103d62f1c708876f04de09b407c94bb0e4602240d280f311be269c47189370f15208674584011286194cbfa862b0066208492e8733178e1dba410c9430ca65fd41c7862b1d16250c0f681eb04de09b40d28723069a237c4104e8b928607b40f597d9034a069c137800107520f1c4cf4821ab0e269a200c9430ca607b40f5840126fe2082744c7072a793a060f781eb273e002273ed0c51cfa44dc1278fb89cfb09741288f789cf70d648124e79872260a273bc4010edd39c60f681f12cad39be09e80390f4539b6126913c9ccb46ac890825121c5398e7aa82971f8139862aa89b68f4f1534a8a478b8f161e9c0924e5d890e4a8a72ac48f17a1391e17087ea9c7f488c5ed491f876a247a71cd223243a5a7ca5a8f209c5707b40f588ea9813081c9ba4aef895e4d2c577850098074b3402984da90ab1dac42a4755a95653ac3aa4bfb8d6e187c35c490d841e24325ecc109020e00b40cb96f0977318445cdc275009209ba579c13d00ca1dc23d1c065015a1e8a49cc2ef29d124d620c8b9a886b096421a482f8b5e00d4417830104b2513244fc7bf113d201609e93ee8e8b1c0c178834a88b707dcb6440b98172116c40246fd8e5600ec398459d885a1bf21a2c1ad068e0db217cc3970a965ca20c8c1d1075a546c14382d304762f64715819106da0e141c48e5b17960d141d6951b050e0b4c11d8bd91cb60be42ce816d1d6116762ce8b8717e116761ca8445ab8a48121add5c52c610be61d6951b050e0b4c94a859d04762f6432e8e5b05f20e5419384f529c251b446497270f7a204c3e88935127206dc0da87af2aa202b409e803906b601947fd42f9875a546c14382d304762f640c892950b3a08f472d8bbb2e5e2ff4a028c03088a30249b78551072a0eb4a8d828705a608ec5ec819106da08f472d8293056a571469d82f903862f840a7816d0a860d2c0d48703026e4f5457983ed0eda0ab2222d72f17fa0db414982b50ce2076c44d8c0705f2053c26d8af3055a166c34e869b23fd0be62a883952bde4da40da87bd249e1f1c40a885d11820f042b2873f05f213942224345850e396c57842a3855a075eb5d847483230a1c72d83ad2a364a5432e82d3047638ac0608bd9068e06b41c28389068a25bc15181b72ea21ef4463819117ea5b842a58af103ae2fc20c8cbf5075a5b843a2874b0dd60e5c1a5819115d50d161d6951b050e0b4c11d834701be036407180c1252a167472d823b2a9a0d1431a8be0868b2ee4b978bfb02be12cc0c083448807100c8684e2b875a1cd439992950e6e0a1c16981fd13ee192c9314bd9875a0da417782f1068e2f622cec38b0b3938362ad8e0c9c3b1d7c99587090cde19cc44d872a95bf2b7c7f1436387320d8a1b7c73506dd0a8600282a0899738fc2654427835658f2013c42d004d0f3621383cc9c1b063cba745cb8b963b0a705c00526cd112e29f844a9c131a6cbd441938aba064a6d3c3892d3914a61da85289acb14fca424115860a04521c0c37307012e1e3b08b86808f16e40234b998c8e538a112c1e504490cc61cc83308a4f0eb429347ff86a61ffa43ac3ad10e92e4e2d98ef895e73aa49ff46018b6644321c0c3810c0117ee3af85fa95d3156c388875894f30bc43664a1badc2204a50bc48f17e528061d5876305b527761778181263d26fe0719612935f0334aa649a3876a0e124cfce1d001126661ca854d17d20f0c08d9226932f0d4c81248d3819a234a4cac4db097526462a59514931f15349154977a49e217492b496d95e6264c1ab899092d307b40f58fd11fb209347ef494f872e0e4c4c7491f8aae1d6a489c69f05ad234e5ed80fb0245233e01489928afb1b54369857c904307c40f5838b06350d461ab83c0805300a425e890b134625a4410885b10ba488c92788b7036a1cf40a786cf06a2267c2a488cf03c2234c4898395038a48140328171114d20864b484bd123e2084367896d0e79247e0f6814f036a234c3de84df1226488c90e899f072a481457484eb0762382a410c969123e20840db491f92d2247c410c7bd2446253c1a8c351095e48c438789130a422084281491f92d212f44b6891f0e7d25b646781ed03c222d491188d309be244c4cf83950a9a0714902806502e229e24b4c99107220f0cac395a5102a206c0a7924f116e21040db891f923e253e4cf850f1329247eb7c85210a86247c4cb8913089a5f2248fc58f031206a49e594948053161c2cc86e9129e00a44cc48f9872a0ade3ed83c2805300a400b816b056d234e0f681f11c8d0adeb9781ed056e0d4c4d784df142e143c4ee42b7ae5e07b40f88977056e259cb4a891f1c8e26ba15bd72f03da07c40f58813102a493c45b81b5036e1cf439f815502a20bf415b81d11c8e23e44d7950f140225b215bd22311a6078448f83950a9a25a40e2880900d60adc05682952b5125de0f681eb217a414488f494f9216268cb978a1a925b0e44b4a892d296d24be367892e922b0f0c4969462921707540f6890b0802137c48a894f12ee1d842aa87071b4d253e0ed81ed1216100426f81eb0aaa163c00f81f10ed23b44b548d65129e1c1c16d836706361e3c0d08504929f005c00f8653129e26fc05581ed03d63e345c9494f83d6253a4dfc9bf06ae2e626b2c1ef03d649224a7cc57129d) (q (ReplayFast.packedGroup 6 0x2ba40df854b07aa0f4ca8c885d0aca11f440688bf14161f1c0da81b7029e030439e873f2c721b3c315980308a6417c0e9891688a70f4c1ea81bf0a96203445f8ae90e7e546442e8565118e53841d187d30d1a114c3b581d912112ba64e381bf07aa0f4ca8c96f494ef1b944b14a0b837e0f541e9854b0a3d2746948841100fe24024e6c7290c1629e401449c58b361ca430596e5005126b63d296210dca1714395873107fe3404308866f17324b324d4c70b0e0200a24d3c28d032d250e1ea83d31285265e1c88996934b12d4ac9499f895e157c281499383121e624bed31b08ed073e2a79234833315740cc81ce92eb286c1e1496d8ca61e2c5d483b50bd21a024b4c7cb28b925764e8850b139906fe0df8a0a92b75e2495e49558ce601b24a7c3b72581226e33b97428e2b05b4b80445387aa0f4c405880d118e22fc38a8748837f06fc44d43cf879e0f4c22947b7866a1eda4a1d07f036924be45b924f036a24bc39e49418aaa4d2a47ac0f9004a0fbc26b41bf83b606fa46bc4eb1e4122a6000853c837f075447a88a9037e204a454d7df123506fe48d9223037e26b45c38a132ad65b844c041bf92360e541ea83d3037e22a441b41bfa446517450387f70ec201b416d87070cba0ed446b898101f60b0c0df8335065640aa49fc409256e15fc00883f4923b0fd46b247658eca102445d891c926f17b4192492d87e60fc40089410923b19cc719490ba49e5262473c2e913f1238e17493588e371c6c28248dda446204cbef47d387aa0f4c28f87d30f8e071408d81b6919f2054bef48cd8f1a5f7a454c5531425226e0ee89c69123155c3b08572910b1574a4a4879998e03ec5b84061866a0182306c2070c1a09da429c46d039d21461cb884d84f639d241ac28706d20bbc155925b009e0092217c42f238e10648ef442f885e108c8db4831944e20b694289e8904f080cb2347e587a60f5440546f7875a53da34bc69711225382300c24d2215176630482032436180471a828b0dba00a2168c2d1016a57721e8c4632fa90cb61b082951ccd0c361c9927880df3e2c1299114808f13ac27390a2800f0c3402387250bc21794037911322224414003904e80df0c34023872510a617842e4806f20c645448c484c504a64fdc7c481a5213901be023830d0e4a0cb40379059229e1314426432d808e1c942ef85c9065a0f42289c2e92fb50f4603784e726c220c441a88510fca176437c822f0d7619948c24007898a0c0c003430d808e1c9442985e10bca172443c806f11360c34129832d1a7a0d340d188271f0d0c3644d804710f207941e8872510a6182430385df0afe17244428f7d229a3b248a7824f26ee139c35d90cb105a20c4029958f251249cc428830d200a1bdc8a187430cbe51049b984bd0b4e144c8a5856305420f1c3b748858bc21794442489b90f2214c2f091510bc2179412988851f1121e62f085e52226011c39288530bc217942bf910510f222160d1834d11be34f243ccf7300c621e4888884d097a1304a20981890f3018c12c884d218e12f426090bf00aa0fda029c0532dcd21d66578ef51969011e2f185e510a6011c43a8f80808f214c39285e10bca178c8a2910922ce093419690cf1a7a011c965834d05d20e2c6584875a28a094c88443c990362104409921d072e152c1e4958690af1d8471948538c122f52414c6352b0d209e273882726c1208685184e72149201618287c9a5f207fa3cfc6cd260a148c2998477288900260048bd8868b00241a2478b80122ba23bdc0091c390b3e00482ce8e23002448e465380121c422fdc009172101ee004807a8b9f00243e440e1801203820bec00902f916960048f3c8b470024aab45a1801222a22cdc0091135065e00481968b3300243bd4595801222122c7c00910f1161e00488748a4f0024429451b801220a2236c0090f3d101600485fa880300242e743ff801216921f4c0090b410d1e004859a83e3002429341ef8012146a0f6c00908d907ae004840483c3002497241998012066207cc00907fd03be00483e881cf00241a3402d8012215a014c00901dd0096004802c802f01ac9b240098012005c014802506ce10040f680f903d622bc125858f0b0e07bc69b861305aa1c943af894f1c7a0c82014c01706ce10040f680f903d622bc125858f03de07c47158e13220a1ab4350914705aa1c8c1a4802908364f2c8a2402981f225f411189a8804b005c1b38009077607b407c81eb115e10040f8894112d9007e1ab892c802f10040f680f903d622bc0f88c2b03d607bc0f680f9115e100400b86a705561a843568689001216542c7858703c21664391890b0e4a007c1ac893f228e453c865914d220a45442d381f50bae185c35d88cd12ba25d4919847f10fa4e3a00fc0290011005e0f680f903d622bc125858f0b0e184a004c00903b22712004c401001207b407c81eb115e07c400b83890e461c9418e83c7133e400c53b81a512a9005e00485a3001200940f581ef27120aac1b381ed01f207ac45784010496005c00f81f10e460d240558652804b10040f680f903d622bc0f78e8105520ab41b3838b0e4a1a9c4c98e771ce21c8c4b689a7134a453a004c0f9002e0094004895b01ce239c06589688ca725b4715440191ba03e21d4c4c5007e201207cc1ed03d6250c13681a7034a03e41d497251285) (ReplayFast.packedGroup 6 0x37ac41c8ad316f627545bfc48b1b5527560e989d515a654546354b7b90722c1e1c4967e93ab151cc0b876729f120e656988392d3637fc3b18e012d2e074c1638b7a90732b4c41c89d493671fb441e49a5827a21d63bf883c90730e246d381d30ec6605c44a885d0aca123c5be82c71c0520b64d98564866320b42b240cf819e20e46c28ad30ed621d466981d316f603ec4d28c7b04f6543c3de92230662604cab58d630a8e536c70049a5871219341e5962906e638044cdc2af1a0a55aa43acad303a621d44d8899b183254542458cae93372694245899a936315345b649a596ae2f6c3e5924f2a1e31524cdc5652a2a216c71f8b0690eb1dac1c4864d180658a41e5981706e60abc06081b70f7a493c911921d10ba15942458b571a822f6c43a498d8916545241ccd8503a62b4c4c6899b13620e8c41c8e6b26421dca41cccd32c8a37fa3c8c7911071263656983ab0ec65a6cba9898d134a153466a8c7d283e604a469c203203609ca067c8d3019e3612501c111204e27d69e48b6c819f2b4c0e98b7f1406334c6eb8c7b13ea52440674a0398c22db49e48a0324112dfe3b58ad307120f2cb14837116fe334c6eb8b7b1c0239a6ab389e896ff2dfc65d8b6317b61f2c8a98f092d7234325bfc487105a289c5bf8cd71c7b033407d920898c303340658c60978f15349418bda91a72b4c5e38dff1b2e33546ec848703a6234c5be4bc795a638f40e98bc72d86375a4d8c9b116f5266e700899b16fd2f1e5ec8877178d38f6b618d7a9113154c1ca88292b0e518c1e1863b0c5e204c90e94cd29c2174c35d866d111220e2450d21d1bde53845b646d98db2228441d4e358e6a443a716c397072a2dfa4e0c395138138ae3208af38f7e20e225dc4bb07ed064e0c98af28f47064c3d1457d832615f24f0c19313c1229e0c988a69c53064cb774225832608923bcc1930ef1003e0c9800e8f07064c3c1477183261dc241cc193107120f60c9883c9c3b064c9b9483b832620ea709c19324651dfe0c9877e8eeb064c3ba4e118512065a58dc39507262c6a682c90b0f9532c6aa88dee9857181cabb4c0387120f525ecccd52d8632ea5e3cb7d2d862d8a5c8c6d70e81283630583f6819f09ec067473b876606ac326838b050e4de4a07956d13ee03940f795f11419048e091955085f722dc17d873a96730e4c1de88150c6e09ec17d92e695d34afc1138cd6943f064c2438cbb1bb627cc1c992bf0a965f94ac388130b4e48743a587490cd2199c01e86bb2431284ebfe8dee9417217443296b928d5281e3088ffc9407121c6e449f5aa1e27a463049df81825d9a4eacded27ca31aa4e8c5650a9637ba4e3c76b13ad27061c88b38913f4e3c44f86d890d3064c1d185650ee6216c42e921d116e3c8439e873f0d76174c2d3863110d126664cc8e6893632c6c5be8e2116fd26962a688771caa30624cdccd710ee380a4c6cb7d091e263458385470c6e416c32e922e931b2c1c72a8b7c930b07d47164981a43a58ba3d5c7ab247d25fe1d981870e8a08f41a58835868e20d2413c611104e1cba25dc015097525961c5820305d23412349c397242e4d6a1e4c3c9257d0f6e91683db0d2525760f782d892870194490c0fd1237493c45b8193036a06dca16813d00725072199c3a3244648741998808922f0e1c1f5c2e91e120faa10bc21728ea300a3f9c2e90fe522ce0c9855307460f0c409921d0e961d242e994632b0e0f2436986d511651f963f281b692130f2411348cd9066077a3f2c1931cde06d228fc36728d90fae3e588c71e425a7c375816d1c510f563b593e2879f150c07083ef27a908562f689d0837f12d4014419387d6284c1e78a030a3e0edc0df92c10e0e54f499684b503260f543f2972f257e26044cd846d0a4e058c10a898c87ab23344e343d3864e218c46f41bf922e0f3c3f288cd037e0f541e98909106e25743de88b50e7a4064ac689b0922f24243f2851f0e120f3c46681bf07aa0f4c41b895d0f7a22d40c38e830e7a53f480c92bf1309242648481be879f06fc1ea83d3122e248448d83cf0a9220dc47fc7bd10b622d40db96390ac90f3e1e7851f03a223fa490c1bf121206fc1ea83d3106e250c3de885b116a053c0db85650e7a1cfc060847d0d9e18aca58491b837e27d428789d4922f264c28f47e5922e205445b924f0fc9245e409851f037e0f541e98993106e24262a48a0691f7080ca5148f1934a00a228fc51f1235233628f81d312350f3e0df8487079d1f4e05481388a3f06fc2a683d507a61f4c28f880d0f8e22fc3f2c73d2032280a3e9c3d307aa06fc2a6880d117e1f94a6787d28fcb06fc2a6814f12851f4e3e983d307aa06fc2a6880d117e526a3e9c1bf0a9a0f4c1ea851f0f8e06dc06098030fca21742b2847d101a22fc82f873f037e15341e983d50a3e1f1c0db80c10fca21742b2844d119a27043e9839f12fe49ec4b2950f11e11f4e0df854d0fca21742b287d311e3076447848cd87a60f540df854d119a147a229c5c107e10fae1e983d5037e152c40688bf0e7e06fc2a583d507a6203445f94cf08a62ba40df83d507a6152c40688bf14161f1c47d89090ed61bf41f589de91f706fc2a583d507a6546442e8565101a22fc50587c7118e123c34694e10e7a406449081d111f524261e983d5037e152c40688bf14161f1c1f58a1e88a7))) (q (ReplayFast.packedGroup 6 0x26ac1828563093e00ec773854b0aca216c90e87770c9a289425b85c701ba0394012816b1a4a152c0c48c8f0e921bac2828079035100ee32689ab1e02283401d8da08eef0624326855d07664b0449b87770b8e0394429403b8c16181c01d86a3265a2e640df4da18d621974bfd85111bd128364d58f01031219342ae86ad144a12dc2e380dd01ca00944298a0d1a4b137c11b96de944b06242ae932d0a021c2ca3b878f2f6e06a2506c0c10a226094a978d611a4a0d4c90645c7ab560ab2182c3051dfa26ac773854b0aca217445b8dda860b3bf44d5855d0b8e06247808305258224dc25b8a0d10a637ec77d4a0d860a283496043058aba171c77e81891cee26ac780851107663684bfe83048b8f3bf40c4855d144a24dc25a84b7141a0ecc4298dfb1de6163c39186b3054607bc1098eeb0b8d283649b8efd13563c04b7e85110a66148c6d0864d1e0a28342384a2593563c0496083b31d96193451285111e0b54bc1824a258c9a0dcc1b386110c160a8c5124ecb8a2236867658da1044d26ae3af89aa926f06242ae932d126e1402780d7fd1d713bfe1fb92009dfb3bf41bec37d091e36ba77ec563094a3be43b791749df73e4402587469df31c1c77bc94f2a7a4e1c779c1c70a093bbe02793089dd7511c1564ee98aca270642e88650f1a2702773cd932e5e33ea182ceb90916349466883932b4a518c1818305241a434406097f29dc73b8c56e4da18a96206c4208565144e122c3ed8da085470394b8d82a29dcb012c4624ee3ae5e2a72770d72f15253b7e56e8adb1a522a2a76dca85158a34a45614ed986ce4fea76bc7070edd3b4e66796c319713b3e1a98e069d9737546c9960d19a13af63838ebc9d9328f4b978a489c7f38fc06e80249d8f2b5c2428ac693471ccc14389a29d8715fc374872c9d7f1ab412f4ebd8a0a3aeea9e938712013ac67d68fb10d163eba757d31510f24082754c6252eb51d6eaae875a9aff15345af478b891e121c6bf469d876e191432586530f161a74a9e4ea785ea162c1234ea595ae19945444ea3a73a4a8426f4dbb872e216c6dd88649d43148ca094e9f8a9634ea74ec3792769084610895992b9d3a6e3278647005138fe71f80249d2b2b149a28a429d27123cc1a4e8fabc200624e4c0052cc90f36a8483cd139246ca746c397191f0e846474e8b9c960aa2740c4871b9d39de325858f0a0612d41a386e90c0e1c9a429c3b310a539d625a85029ce31b14396442f80ea14f220bc42f082d39be7db903b02323fd2735d51d17313926257859b13520fb4c184e3f85664d8a716c48b090e367a701c54b144e15942478dcc9bff1c3cbc64dfba5424e1c9354ddb99e6532c6c14da7896a1b326ccc18f2829350610180a12a0131560c68c549a3f1bbc41e4d05850e0aa266bc4871aed32c611196b0994712bc2a18e4898fb19dc9e14c558306009260cc6eb2caa0b5a5ecc2312e8d131e7f98fed098e3f2a5bfc3ff30112dee0bd8b1b881a003a574c3972421287e37f8526942b49c433b83b50c221d7ca3387570dfe0d1a509c5ef0e39281693282f494072f7c79049f584660284bb149f38c225caa4e8c6110e5e209c39891ff2e46591a4e0d6b912cd26962d38c54904b5ae43d742c597b6488c42d854d1049033e06781dd05890f9e39586fd07ce1cc2450cd032605213e315958290734994bcb451787de136a162c0cf0a2e20e46c2884f15a60754716958728c60f0c31585a71026205492781b7036a228406080c30192185c4d28ded136e125416249a59c5a0f0c40988a1244637bc90e8b6d0cc25544b4f8f21140a03dc09e891f8d7621d2427cad303aa38b4b05958728c60f0c6ed8b6313e6169c40988150aa62f7c911924f1e421d2c0e281c3036e06d435d85d30c2e03dc07a80c9134920e61da8761170e247ca2a867907fe07dc0ea8d851382518c36787308a2f033c56985171b0a20e45748813244607544fa8cb116d920e656989571072330a28bc517109e2ba440980cf03aa39ac450484f8a2e033c5698d991b2e328cb2281d51691145e067876115a6075450140cf8a2e0eec06745179bd6077c6c28ad30a2e213c1cb8dee909f0f0c40d884116fe27421e2d6b90789145e28b8ead0a2e361442783911aa627560c38e830e1253f2427d58728c60f0c31586cf102a493c6f688292b4a06dc6e4814f16f5145e6f580cf15a6275428b8b1b0786204c9118b6d17b6330a28bcad30a2e2f649088c6a8a2f2b4c28b839707260e4466b96431931145e14994632b0e0f0c367862b102a493cb0595a5036e053c0608c1918fa287c1e18815249e06dc06095a5029e561c31594630d9e145c2a19803142611f423b451787861f6cad28813243a561ca3185a71a0a332c6fd8a151a3e122c2a5874b0da6145c3348667109e20f2682d7fd098a37ea63ec4051a2e3724b9796dd1bc53066149960b2b0e18ac1e188152b4a053c63e94630d9e0e2ca5e924f036e0304b0d80c310321f9c40985a70d123c2448a82df03e6202430d864110fa1fa45098d5317de047c1ab9626943f287c60c4c7d98c61012630c6bb0cd2199c62acaf3271d27564ea80ce98335ff46ed49d593aa2f661c98cc293ab2b4c4ea94632b0e56941e186cf0c56053c40a924f036e2dee06084c52ede378a4eacbd9107358346e44339844a0ce2067c0cf1b0a) (q (ReplayFast.packedGroup 6 0x492a469c56300761dac25382451a061ba439189cf0002234c957850491a700ec1e382451a06074c3b58a01071205b40c781a103063bcc469826d099e0a7c1c282f526aa3a4c7808e9e8dd300ecb3d803b0ac65cac3b584a71ce21ba40d381a51bfe1c3c38f97f92c8d37fe257872d1d42257e3708e188dd300ec1e3856300761dac2538e7101420e240d381a50dd2080cafe831b05d23c3a374c03b0ac61dac2538e71071206940d3972b07e602840e989cf000228044af93072e2e008c14483851bfe1cb437485bb24cd257e4af857f040e3c3495883792781257e374871f13520a2c157895f1d26131e7698511098e033465446e98e5a1414374858b0f1d39c6b95800107124dec13b8275048a0a9caac8d03053e03a41e38385004639c47518f0f90fe4c4c2824e71831e09247384af7978e2be4470c3a111c21dca502c3a707124c442c68a0524ca498c97581fc940b0e9c1439443262200745024ae595f22b946948af69e1b0abc2df82a89e174954b74825e9e0f1b0cb684f05894a091229ac5352e920e12780c54d0aca216c911969f19913a7e5908b1f1d3e2c52749ce931e022dc48b7866516e53c0607d90209dff12d4ba495f700513bf64d4978d2bed3bce43f87230bca5e942824c618c221ac42c7872e956f1844bb2417d886e10ac7cd403b8ac6077c01d8c6102f92a0e5418ab715722ac4775c4851a513b5e2ae818910a53b2e6518d009d7b122c6b64ea588c2231a0bec17d1d1735b42888d829cef335c2a583311aed376e2478d88944b28945a24aa38c9a2e6435888278c0e00a222cc6b70d6a181c1a34363871649120cec523289d06560ce81951c7d08461c883931501072e2ff82232f7905f62b181df02fa00ec143838b0312502c2ae8853041e5d34108417d8076158c0ef88e71bb60d8c108817d154639dc0e588272c6e0624c1286eb0c9a157452e8e8b0d9e1b8c39089a908763af4a3b85010a463a94008923708e211f422c4ea59d4a5bf40554ebd83520c6492a4e8b8e621bf453083571541072e0c4855d1d7a1404299852311ce193438f8ac12c6e158c74587232a860e2c52e81cb1d96253475f902d288211c2765c1892582021c1b881a72025072e0c4940b07163a9415980ab03964c3c4e481a89d7b239c326871f158258dc391947704be297273bc2111bb6158c01d817d1cee077a752d40b07164b0471f8373248939de99684b503121414750864d1cee1cac39786e30c0e4abc014801117320fdc35192009cef06242828ea1265a3a2c25a864d281639dc2bf840707ee38fc08780dd2b0539de1928e7725820dc4af04e8b8716083c07281631d1539de32680290f1e2e6400886a51dfd376e1088aa31bb6158c01d811317323b5c4d486e31c9307dc3984ddb8ac6077c01d8563265a12d40c485050ede1cac39786e30bc600a46d0c11317312a8e2b18da0842308442b1803b18c2077a2ffcaa108fe2a8a108c56303be062401d940b0aba39242b1849f0421116639e952f116e17fc53242118ac600ec0ef88e71bb60844413963703123684c1283632fda297422c94a10dd617fc92788b7036e1cf4b1c86cf0dfa2aea2ffc8c7102a60041a88aac88b357a48e185ff154d084601d856303be06246ed88e71b426094aea95430716000473b92c12dfa4c2422c870b0b1e1c7cb0d8211129a006474e81a89cef0e2c1b8957088b3502c1c5850500fe0acc957838508b20aa26edc5630076077c0c4940b0aba376c724c2870766214c960816320465f3a6edc5630946158c6d083631d8e044c6ed91f31c0b3a9456c4ddb8ac61dbc6d0cef903bd194e3a78652910b12bc27f8083269505f62a184af03be06ac2ae8e6b095e059c0c4932d25264ea40be888486c7158c0ef836300763186257816703124cb4442947703510d8e2b1836303bd2cfe1cb8391167d1a76262946286c700ec6d0836307660a1c1c581ab2ada4de40f782d50e760b64ae983470be217bc77943639b421a2414983630d3a0f0c34e8e490886318234ec397072633221b1cda10076253c47180f31bb60f0c34e8813102a493c45b81b7036a0304b0d96410fee33046a88bed04460d8c70282c298c3205492788b7036a590440a88b7102648744ff8de919821cf439f854b0e9660042d38c609c930f0c40a924f13d21f6c6e34e03891e5ff26d0cda10076380c4738e490fb639dc24783c32ffa0e446ac4e77844e37d2724cde91212379a701c03b071606ac143894f13460424083890d24364e241544ddb87220e4c64a4da18076239c77c9825078600ec77c8da10ac61dbcaea8815249e06d40a781131732062463189a900521cbc2f185049b4300ec4738da1304a459401d88e71b426094b058e031b9d36864a792b31d79194e5cc86529a4b2a5cb978ad0991f5cbc6c1403b80762acc01d8c8f152e349444b8ea31549349640a924f036e5b1c6924817895e205a692c8b715a22ed4b1c8543158d323e2b193bd00762a5c523972f15a212bc40b8aa5112e206c42089930aca152c56c4ba9895e156c38387990ebe26ac5d4403b8ac600ec0ef4a2581f63282506c503135713fc0c693c48eef171cb88403b807612bc2ae81ab031224dc99688850e1651dc3c7801b00221ddc2b1849f01d209123bbc5431cd6171e3858e48807700ec2458cff060b5cbc6d4403b9dfa) (ReplayFast.packedGroup 6 0x141e03b81a51e1d0f1e38585f281730f3401d80070712273c1e38abd017206940d380a701420f942888edf095e141c57288671e720aaa1f2ca01007502e64e7803b000e0e2403c947727e64f143c7826f0806393c1f2820310ce02e40d281a71d42144426b8ede879b001c763856309461b1443f80070076280477982771db6219c1e646c580760f1c13a826d040e1c8c4338203000e3b1c1c48a010e4a18243628edb0a223b7c26a84db03423a82030c5db00c12e765ce82a099cb0c0c2628ce49c3306940d380a129d238fa100c44f040137ee1d583ca9b4f3e0408c8fe097af03dc07a877e8f130c043c44835847620d42678384973b51bc17a4377850e0e241bb483585e208f441a471ba84258dc0c7871a95df16ccb6d4ae586f2053415949d189162f524a9c2031c96492a253c18f014e129a492c195124924e61248500924b0d341a582ef046e38fa472c8e5055d129e05084a68a6b148c2908ea128ee1402253c1a7127238fa233c71f09b102e625b82b30a69001e01d8389000e5a7405c4377a4f63bbc15540b9800e00ec2b1892501720ddc305861107120f2c1b986a90d46127c93e82af15465754b7443778076001c1c481d302224f8c49280b90c2258dc1e5838f06e60dc450083770b1e1c8493e86b5055e5ba432e831f034e0684233848b12a634f21bbc0b9000e1cac253803b000e0e240e9811127c6249405c86112c6e181c1e5838f06e60dc4500824506ee5754a0596a5068e116493e865d289206a40c68e3f1c5a119e4698ae486ef5ab4326824522ea3c2cbde40b98076158c003838903a6249439787310b1e49f42e186b90d620f2c1b982af0172197423e804f071e0ddc1ba93e31402127c42c80dd08ce31549c189d1095e135c0d38aee95ef2dcc07d8cc895df105c3b98db093a31cbc2c786b10cba1ae423e89d12c6e1dcc6648bc712a62cda572caf70ee62e9a50bc5810439066601180152eb20662502d6eb055d24961be8563094a001c8ba48d3afd6451a436c9a90b361caa3eec70b0e7307dc30946c58a6e3bfa263ce65098e095412d90c88aeb43442ba825b049a44c22bad1a104a2446a263ce6d21f9101ea1a84fe8807081413742d183521ba471f42a7ad862da20d8c57f2729001e751800680e714dc29a400780761dac0008073000e0e241d382a70362074c026828714020b44971840300fa3a9c937838488072f5ca3d825e85a300ec3b5800100e6001c1c483a7054e06c40e9804d050e280450b981f0aca21749718dfb05a20e14bc686c505ea1cb42c1858b0c250b460d785370a6221b42808c55009e5d42153c28729aa02ac024965283633a8c2c683a7009a0a1c5009443031a06a4bdb8a050a622bba003c03b2cf6001a0a1c4610f95001e01d876b0ac6129401d8a010ed601cc0e980072dbe58dc0a1872306fa06c425382451462039406e96e90b723154a0586130a0a101c71f414380761dac1be803b078e28043b5807303a6001cb6f80010712044c5cc8143034e06940d884031daa0124be980ab0a0a0074385870113523a6c2e28c6308ea5e34a1e41b195ca2f1c5cf4143ac6e091412f80c101ca0374c0f8c552cc206c2003c2d102861c8c4e782a72dbe58dc7498007094f0694013d3f30a09001e518824510ce16e468198190c264abc013800719650b464e782a72dbe58dc12f84030092219cbe980ab1a06063428281a702263a4c38f8507098d0a9e5728bc7174e20c45ce4143a63a34da039c00100761dac03983a7054e074c0a184a701ca03749718c55050e16a40128dfb05a20284282872304e9129e1c4926903a60e9c143927b10da3414323838513524b8c1aec04d14023a8c17a86c524ca1cb41ae8bd682870e9c02682870ed60e240a18d0326120054b95853b0b9e183c118862b0ca200cc2c882f525d5050e1d38287071249ec4368d051e1a19441c285910c3e5d0c5eb82f5028609941f1c18303510a9e1d3828700020e24988858d0bd608cc04282a701ca037471f8c550dd25ce40d48e9b1c824dd2153c2871a0a2f249b182052e720092042c2871cb616341d3804d00021dac1c4810b054e183c1ae808526e90a9eb95930701d20e1401186c52e75042e1d38287071249ec78680858aea1942039c03b00020e241f18085054e01cc0e9979925de249408593191e1a492c1548647035e09ac13289a909be1cb436283c707090a9e04283e3014e028471f8183054e1c8c3048738854f129c04280a707c6028471f8183096e00ec0e9876b1402158c0d3814d05de3c3c13782a7022612941be8eae894f02140d38085014e0f8c0508e3f030612dc01d876b071205341bc82af1e1a18ac32389a90e5a140c1be86cf0a8e52742b2429f855a0aa474d83791b4d021601d967b07c600ec3b58563010a1c94391860f0c123c1406080e501ba31540d48ea12a2212940a78c5500761dac14f934b0a8e0df40d8c1b10ac90a7e1fb84711d365754179816a810b00041c4937b04ee09d4b958207094e037414f8c5503520f1c3748e3f02d608dc04294950a0a14c477e46e9835a1f72253c76b1e090f8e01d876b07121ba430788d304d60f8cbce947305590f8e37488d304d61824391803b0ed6273c2b184a714020e240e980a701424c2c1f1878f1d26141458b816d1e01234e01d81d30222234a6ffc2032b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20640db81b5244648743f380c701a65a7c0e294e11e4204f403281930cd2199c15d82bd0efe003c3c987eb06661af441e82e703f20d6413182610bee024a103c60f040e09da7a1c0a91e8514ee118978b0a7624927a4caf506ae2cea7a3c3b12ea93d0e2ec937a92730274012420d8e125eb405497a704625e2c1368b9d0dee040c10680248a770414081853b00490dde14383768cd70ec4335942712721d727a0c15d02c6009279ed82918d90dde6a08376866f1b5cb6388c329d9089617081510da60c0c36a87eb066e0a0c1124f3bade634aa79cd6fb2fbd07a60f381e91011083e10780249e6b199450e4f318c0e0d1c5024f2d8cee26f438295769e571d7ca6d4f29875a08c40f597469c77154c71d928e9e4f14fc26c4f23ae96259a76aced528b93c7e305864b0d710d461c983509e3718aca594dff8406492c6ff95fb1c95159e2b384089e335f5420586b89e2f5b1c1ac93ba9c9f393c3e5484d87260d4c170884c90a30d4c17088509e2756c44634f0f8ae24682785d1b9085a3eb22b3c5671e0b17a495082d6864716e41914f01827a229a77fc76129fd3bf638388569ddf0d644b34ee382da250276fc60b005120162d78804911f15fc33982ce812f1c24a9e888f0bd60ba40d583b10e66025a76dc54b0f7a493c3e3921d10ba2304a7096d90ac92ee61468024908f54ac61f431d871606ac1d782e9297a5a8418e95f72bc20c4c0f58bb8836706cc4234ed58fa22324b424e4fa49e22dc7274ed38ce600a250ac75f0cee285499592ac9d9351746174ec7aa5629d2106c20d0a4d3afe39983b52be20a1c1c5896f2952040c1a280e70f3623b2749c4851bd938463b193e294570a34749442787160a1c5158426863f0de41b5831e90770b9c41d4bb99c224e124d3c2311772002472d89a72ded3abea958a6c9cbf397c42d4c1984623064bd344018e5e0d2c1a486110c0e572a1c1c5491bdd0cb61cb94511b860ccc196873e80f710041c1807a9d4f0e441ca8b349d3f60a462e4639959a543c632429d8c720a7271dc4a9106d066e0cd8e3a853b5ed41b0829c9d3b4874911969f129605b4af64e93875a4bda740c103020a0092042c005010939c61b388949cdb55e45814e65890a2dc214ed52b01aa0a72727d369036e053c060831f2c0a0aba70cc47f090e2af26fdc47f090e29ba6d0c54b16e532c695e8b0a98c34a84bf8435d8c96559211cc34b069a0de417782f1047208dc1a3835c921f45bc4879020927317acae544ff927213fa5ecc0cd01aa29f257bccd71565272657b8ad886fb0df42844313862627225e4c38b1d392e761d68bd8967f0e2ca64451782ca145a4d6c75f13592b961ca8b3e94a3001c06749558ebe2552492c2871cb50dee1d6837a8bf70eb42fd405d8b820172491c3952c0523862a5892280f70e2c03d487587260e5c1ca8b2090bf0e4c1ca8b1e907302fc01248359d022b62327cd7708fe35b22c6d52b188514c66c484851aed11bea958c4c88ab1cf435d81b70e7e034c063862f0c7621d21f2c54d16890f3641692bd0c7e147422a41cb83962aca1bbc0e724950d7607382ae85a32b345678665150d0a863328d88839735dc9948c42821755e453940b9958e18fc539403babaa1b8c014400780760e2405c83a7000e0f2a042c2871069001e01d80b9010a001c0e9876710bd021675180b9000e00ec2b183e5010a01340e983a7050e042cbcd81cb095e0a840d7853124de315403f85008543074c08592e3009a0e9c143838905a2193c77e83772d120aa41ae82a086ef499423782f5262e13fa168c3a7050e0e2493d89f710725a220e5cee31d9226e45688905152d042e02683a7050e0e24988858d24c649942f584a500023a6c5e482a30556037410e8ce718aa08cc1684085807602e402681d3074e0a1c1c4808506ee4b8c450836d1e1a2e741544085874e0a1c0858d03010a510a05cc03b079a074c05c84af000e280447085f302220e243b583cb06e25e1c1b98c0314ba249403781a703961934b5693a883972a240e58a9691c3001c01d80b914021dac1c483cb071e318432e86110e5e163cb28847d0ee62b620e5c8e10bfe5ef40e596b0924b2a3c54e8aad19622992364c49f2ca1129e75f88d2879b001c14fcad10a222af20cac2f1005102e605c85f307ca129c00380b92dbe0a7c0ca83cd0b8e158c28484a511a6069446f8aa480df01bc8a946c5871237ea2f9d6df2c6d129e1f28007094d141e7528ad0894f142476f85111db5097612e90da8807012c1fc43cd94c6294453292df1a510a7e6d081959d8e065205cc0b9000e158c284976a832b2a2456c8d2915ad02e601d967b017200ec0ca83cd094e0e241d282390e1e2494072820504ee1c9414f43cd832a141c0ca8ef307ca065405c8277040e081443f8113173226a4b1a8e3f00463154787419581720f34253826d04ea0814391819506990f3605c803b079a17cc304803b01720f3450080070a1209bc201820303a6069c70c98152e92159476d851110ba3b7c45b8543299e13622f9c5f327e61c8c99745f39402044c5cc826f0806081c01480a1034a38643c786c90a090f3601d82751402182400380b90076074cc0a85090aca217445b924f1db6044c5cc827504da081c39182050e4a00a41798e3f0a22063476f8ea12df102e675183cd0172) (ReplayFast.packedGroup 6 0x5942808c75f05d21c241d88400a01f32841ca900f11f23282807cc173052333a806ce53199d11de383872d2a223a8423b84712cf25f9a804c95513e201b4337803aa00b1c3c0c796df01521844b4194a2a007054c3d14fff890e0cc27fece5515113feead78f0180ca3c040da4e3f813a38fa789c54d24463b3490281c5241a2ef40b78f129ff300340464ff386e2596a6eccdd910b93c4e01c87a29e1328ec2478b1e983f2a3c60f8e5519b9072e42d885d243a22dc77a923f181900360e5800d03a63282759c2290585072e0e5800d0d97074c67942f58d960bd2749c48f1a352e6e45793f504bd087e1378b9b043d12b62568a969d13427c8b484ef23193a0e5598d891886123c9054e67891e3bc42b2862b10ba242cac146e784161b9a427c1b70e7e0304427466b8e1219aa0e5c1d1039538ae9f586b28397074c0e54e258a162b4270ec50b1bcd072e00681cb019e143c6b641cb800e072c29ccca31d150a4629c82909bb30e1cad04c8d8b4e38aa006c1d1001920ee68e854b1a3a1a4c68d413f827e20ea643c0e30c9a5fcc4df4c0b918e3bd42858c96980b0e2c46d416185d605840a493a8920f241c6ec8e930ac9241e2a48dec889b399cac3844d24f11e7e14493628bcf038c1c5948b06ba0de4145879f0cba1a1c48385e70bbe231c45b958894ff038c1c5948b06ba0de4145879f0cba3c4c483479f81c612643268475137e30149f686070e461c943cf80289103123c66346958a9631c21e9c5492a29003600683d31102294434a8a338a1e2a4a34ac549091e1a5448492a31de232341c783910c56321c38481871d063f3c1a58901069a0da41bc807d0b9d220600683d3110229a45198a7e910300341e9888127ca302a440c393305230921e9c3d3133a22041088c91878630ce3898814910329442a4848f1de2159431595a710b91a761c88e528d2b152444043d38d3a30cc75983d314ce0844c1443d38d3a3acc619848f07a6033c2a492a31caa0e4460643d391c606243838e8907a6197434a8c0c98671a741c998291866033c2a48e5314e530ce47181890e0e0f4c61a4881891e0c3234ec69d1212307c9f28a8e8d3b158c34483bb0ede0e4c1e18813243a3894c148a7d091e5daa18ec3972ffa142c243869c801b00346448881133a3244546821118660c745474c919102267452888e71866143c65948e7b04a025c473499d871606ac1d782e9133a5784afb81ea92f70e2cad888c71dea221e2878c90910322045468c1d24220e5c1c88cdd1d663272440ca8918662204067888711cf143c65a4887872e025a440c8e7304a025c9088c1e812f152ca319587044e5ff42d38813091648743a598010c2e174c35d866d110e25ec70e400d801a294404b8881152d298e38196e491030e4c95184ad891633fa04bc00d072612b44408f09012e2aac53182031229298e1c58a632b6220541a84f0987760e2c0038a510ac61dbc46d850b15b5236e372978728561cc439582ed2d792206256800d18662204528889f8a1e2b12440c393063b2944a3187870a1e1b3c379831d15411a762a483c328c6561c34e88128f631b94bc3942b0e561cc417686070e3912b600684ad14a11a7690e869c895b0e2c14992bf102a493c1c985490a16518cac385a72546121c40d88132b4a3c240db82df0192030c40482830c8221f444087ef0f622034256815a8d3b169c3c3874b0dda227a006c69d152e1a7456b8c3307260f0c4098815243a493c45b8ff311b629f4a3195872b4a06dc2a5874b30025ff42d38039098a19a433386bb2c7200327f9c3932b0e18c4a3185a707862b6440a924f102648741c9854b0e96600447986690d76406436c469d8d3a4afc40a924f2a1e309234ec69d18664afc40a924f2a1e31ba619c4050ebe56d234ec3bb0ac61a743b792bf102a493c619950f190930ce95f8813243a0e4cc0086eb29411a7634e921318e11a7634e80cf1fe6152c1c992bf24f2204c40a8487243a493c77a98010dd62674a878c329fe70e4c95f8813243a3bd4c00850b0dd626749098c37122a1b940b48ffd140e502234ec55d03124afc409921d30021bac9a58393257e20549279213036a1a746344feb89321934b2841d78932038c32681d7137d3fa62ad93c30e0e28327f0d5f528d93f7e3af86770d6d3f761c082d49fb35144a59970d241923d62a188f49e2f0e5478b4219893208627ebd36d0afe49b27e7c3b10e123f2e0c097148f9b51740bb87cc9f6315447d6c395257e204c40a9223038a250c0e14f9d875a51b2441c62b11053e4eb8f83c285f70bec40a4f8d802a00440cf4f8981e21c8ca9e4f0b871a0e120becf8902fa3c2a7c4c425086210cc7ce4f879f5a107c7d24f7780aa0fd27b3c5e700511f9e40988152446493caa8969f036e06d403280d1018a1f9a7aac7f90ef13c16782878e9e9b040ca8b4f4b85de057ca534a1b81c2286a74ece9d1be50cf60bb833d28b93ca679480289d3b19946624b7b87fe1ca259fc7491bd61bcc6aa4a1b88ea11dc1f7843d004926062a99706907b279c6b347e782a62dea3c9c5511bd51db607e8cc48d7b0bf49a845f782be03e40709362853709ec95f954705350dde1bc82ed0ed90af605486112a51098e50d83c084c302a4bb141f986ee057459f40d393023a72049c553072e0f0cb968813102a)) (q (ReplayFast.packedGroup 6 0x29344e3d3e51619260e116885c92f74f945b848a78c221cc23f3c6b50d6e14e630380ee888b0e2cad8963287570eac0b4800d088a14e44bd8b6c8a730eac6c24445875614e46e443ab8a720eac0b4800d0fce11144bd8d01114d1f9e6808e8a888b35dc5af89831a0240143f388fb1b8e35242228be09307153466f8ac692f70e7c4bcc54d089925cec138a7289ff21fc27f47a5aaf2310a2f3c0072af229b229cc3ab02d225e429c80cf1b0a0e7c4b9897b1bde58843d285e7204125ee6c289ad12e725cc6f1453992f614e23f3c869130640144e38f372e5a1cf43f3901918d11f9e1cf827b257e204c40a833311a21f9c6a849c792e637a24c1c54d19be25cc568497b92f205a41cf897b095e150c0b397c509b125ee1cf854d12f6071490292bf102a1f6c92789ff1e0125ee9118813257d25e60068b6d194600340b488a716891c9e305872692a35f3423a48698ebe40221d5c3ab1bda0eac0b4800d10d225444bc854d1a7635ea4bccbe9090a12246d1495196922d8c48ac393105121a61d580cf02d200345b6839f1b0a32442a683c324f25694409881508fa053c911924f240a06dc0b680c1035202a45c68914875700341d588691b122dc443cc4cb17d121a60b483ab1b12328c95f87db1bcd11de43c8ad6875705a4006886908ee0eac2a6839310ee25441498be9090a27bc7d6495197d2121474f43ab87260eaa473c48516bd11de4738393194611dc4a889738fb64afa23bcca317d2518cac395c508fa1b3c315920502da11da4a8c3c91bd124c6c148a7291cf328c453c393110f0adc5b54869801a2d1429c854d108f34ec6bb47df9d4a53923d8c8b5117e488c3e287df03851b6631b8f348cd70f9472a45c9945a3eb21f5c8471ad50eae4148b5e84732dc42448b528397038c24c81d70c2202a41308a3527da04e49f5870f031e50141b4823882d3322404bc00d012e0e1c1d5816903961dac0ec8c03138e001c528837106e60e3cc0b87b107d656c460543eb9642327ca2e81771c9d072e0ec85c9039605a41c38a5107d659ac44345c9839605a40ec854b070e2944784856510b6217490e8ef52b422c3a0e5c169164233740ec854d14a22a3c247856510b63764911945d193d05a60b4868903b22c5c2a681cb052a2a2c60b8cd1130621a42458cac852b0e1c7f99786839730540b48b170a9a07643b581cb07463a943a485110dd61cac9208a8483972c5c2a681d9151e54542458cb482d317240ec81690a9a307c14a8a67183a305c418848f02ce304c2b28a771946072c06742958a9a0a547fe8a8d091632ca0b4c1d902d10a562a6856517a2216c42e8dd9249e22dc64e81b70e7e0a5419941698cd615347528c1f29c23c842e983a312a2299c60e848f1db6197c2b2893d113a06dc0da8dd90c6600e40a9816917ae347a335ca890a9a2204a8a45c995f62c8458f854b1caa076451d43ab812e0bae3b183ab13ad05a66068a8127ca327204bc00d012e0e2c1758ca110ea172415b86d902d2229c33588e705d25e1c6688ccb2b62231c3e59024922313ac90248e7993e25ec64c466b8a9a401464f8c9714fe3934257866b1925229e15b854d0716158c3b788a711b633444848cce914f3a8c64b8c9d194634ec6494169801a025c1758ca110ea172436c816911f615341c595b1118e1f2c40a920512ce3a1c1978749174d05a6006809705d6328443a85c90db20adc2a688a719ba239c0b448a7801a025c1758ca10b9221d436c85630ede0adc6e1873d0e7e1b3c315872b0e623d0c3758a6126664d141ab8ecd02de05cc49887bd114d239e66e8cd11a76328c65f46d9856e15341c580070db21a2448888e705d25e1c4cc8a8a91cf29444738a8092232944193966b11ce2a3a36cc5630ede236c58845c985d6003404b8ca110ea0e2c4888b210a9625e458c81672c421b94bc3980318c6080ca15837905da2c3cbdf94b312e61ebc91a862b0c2e169c409865d0c52487401498010b921bbc36c49798a222c4a335d28f11fd0bae0068097162e328433582eb135a1d7c80488fb202225e464b8ccb17420d5c4ed497992f2142c64c49798a162e8c222c7db1d0d0bae0068b1719420e542a6844511f20bac4bc95c5240a3fec0e242eb801a025c58b8ca111f219ac80681691e7233520b4c3950a9a34ecae29205038a51740b680f3199632ec17581670dca05a471f81a8a01b003458b8ca111f20e542a695c5240a07140b6816f02e61e644c195af114d11161ca894702da1112335c66b135a3304657c50b14a119ae52883950a9a142c58881671c9a1b94494866b1e7232747298a8098235714a2e4b11a01a2a2a04bc00d0ac6404c5888ca1072a025cb1087a50dca4b346088a0704920232608c76f0dfa3044c148cb2812f2c44006901319420e548078097203632bc6688ccb28a2488c90e902591ae4812657c50b0a2232ba80dd00511f2305c668832d192d025e00690131622403c6508cc9072a2a243448096962300348098b1115f62c8443a9829163e406c15b8b19204758843d29021a59a281c124c26101520924a93501b96222becc1480971475404e58b854d19420e5480996210f4a26b4966901b06b702a41ad9526a0370df45f45013962e32842a6900f0ebe402480888f91996325ca2e81770f96248c07588b706ae11f439f8ba10c56) (q (ReplayFast.packedGroup 6 0x510cb0b82d905a619e413383ff0e5903c636e80f0810f49fc2b24069820e04247a097ce803f007c174941b03a627e4ae180cf0a1632b471240498a1e315a00fc01f038e074c1d981ab0ac601240d3800100d23404b0b8321063e151496582650e621cb416982d50ede073433a8ea90ce2168a034c1d3038e012400f80a71926028495b8383019e158c24f86cf0dc61b9420180690aca217445b80870e8e305a043c6dd0dc61b3c2b1876f0e4a07bcae086b280d338b4283815c8093007c12581c70ac6012415f8c9300d21cc439586111176340424f97ed139e47648fa91c31f6e018c2ce4069857e324c0e983b30356158c3b7976313ea1844a968277117a324c06780ed07665f3c18f81a905b2166435280bf048a600cbf684fd0a162afa024c01f038e03b42b18c630dc61b7437280cf0a8a012410482770e42182401480690c22127c0d0808680d35fb41d982b50ac65f3c0d4836f1622392c4ae9435139e128c3d9862500d1012637286e3076606ac3928bb904ee0014590401f838e012400f8b97003e071c02481d3019e570c0e487310e5629841878af72f7a38b456441c9803e071c02495c303a60ecc2b1876f0436058c5c6959903921a8461541c9819e1cb42c183f9039213f42ca830e84370eccbe781a9063e59f20e4c3b3256e22ac20485e902120b720aec8351c5a3bd42ff4087939e305200fc0870dc65184ae181c703a60124067801f061d021e0e395c300921b8c36e85630a8a03b41d981ab047e0f640e4815d02c6068418b831108da214c975852f00520e14303828d0e5e17b404341c98dc61b740f795c3076606acbe781a906de06140e488710436392c16e8a131e06091a11fc6dd0dc6071c0248383019e0ecc0d58725062a05740b181a1062e0c4418c885325d614bc0148385051a3d0411f902d160a5ef42b243158dc6158c0e395c3009215141d981ab2f9e06a41b781c910e2086c64c430f8a1611ba10dc3b303560c54187821b25d650fa024d5c303a60ecc2b184e103124b046448c9301e604240b197cf0096012424f85d50b62007e57b97bd1c5a007c2ff45b1a386434483c85b128ca3bec21592af23dd175604486cf0e3e1c9428288ab0baa20d4bf28af68bab158c24f8575300e152c32a8a5c8b2b38b455e43d98cae158c4e784a323e25d0412b41c783a60ecc2b1859519122e2415f81c7034a069c19092cb04ca1cc4396876f063e0b54169867527ce11b20e3c2bf1912033c0d5856307b21bf4398872b0c22298445d90df06fa12948f991f51f6e47642ea850b27ee20bc85b90d1038e382c16b43d9857e32241d981ab0ac61dbcbb189f50c2254b439682771426001436383d9117b0c4c1468f4087b3158c3b780cf076606ac0d497cf275207242cc9517117a1a9422f83d918af142c6d44b898b2a32245c48b97834e0c840248b8c9713570c0e985951912033c5c4850f0a162e346b78c571b712e3610d94090b061cb25c4c59502c62e341d981a92f9e59f2582c85d249e216c90e8b052a1e2e5c77a8b888b2b1b3c372859518c6033c2878c178a163272104c209076606ac002831525560c6460b45958dca1b3c0e985630b2a033c2858cad15ba5f9455a4cad9b06327e6f48ae918d1327655f95d918a53266725967c8b2b0ecc0c492c11926058c0d489372aaa012c29185332b0611cc2c986ab0b2a5aaa5d1c2671745324ea058ed699230df42b24c1f95d23142564c3570bfd11be2a4856510ba493c2378ec7159111be2a4856510b62174432921d249e1e3460f8ef517fa3a1c2374c898aba0624a05885302c65b4c1904c63876615740c492c12816214c0b180a72f9d11be2378d80983f27a46a54c1d9d5e2ac260bc385051a16640d44c15a16e13ac8fb4087834e021c7a043778e660ed4af8838b01c60ddc1b689a286ef0e2c14380e301b61e6c1578f0d06ee0092609c38128512c36526950f16193036384837a98172b941e14087847e021a06dc28d020610f406d80be86ef04141bb49b18a9226c22f7c8ab2c9617bc28245878bf61b8c36e8587070203bc0f7942895f736ac2448dec8707152c1c140f18dc62bec29380f0951f1d8c5474bb9846a182413a4b218dba0c5459048118a46204212ed17b04ba3e2a5d3cf8b2f0645ea5d1c2d705a6177c1c04ba186f20dac5a44b8d86f20dacb504b6394261cba5a4d7e92b212bee37186dd0e3e2bea589d44316260de4b504b21a55619fa589cbb928851b9e1bc86e707012c460d59606960b295477a8a6493a3274452e4afb8a4e54f2034ce6f00d12a3e1c3969c8f370a1c1c5879a94cf56641694069a3b240ec7fa806923e522f614693628e3b37d42478ad88b07160c2bf871c87572ddc91f8b04853f5584780410b8756042c14f47df84f60e7c91f88b5117a22fc40487f50f8a0b7cacf94e703690a7e0ec80ce82170eac14f81d9001a05a43ef8007058a042a3efc1d9000e39b231cc44304ae4f7a14fc3ab03b218e40b48a6707560a5414f854d30262f1c24581431b5118e61d581d914ce05a43ef8007158e1534c0988770f96493c31c47df801a05a41d58a671402328c547839f0a9a1f7c23b814303891f7e43b87df15b12a3e6f3887715a12a2e76d81b494cf00345334a81a85200a253fc48b148d24e6051893894cf2d7c65189ef96d614445a949d7970a) (ReplayFast.packedGroup 6 0xb7617b801f03923fe215bc2f7003e042c04b81c90a1613842b1876f046a059c37295c30e561cc468086092e164ea211ac23504934afc92885448393056c17b801f0216025c0e4850b03b20e1c17497872bca245c56e41c982b60bdc00f810b012e142c0e4829503b2579456e966b154d072617b801f0216142c1c3815b012e0724b10978703e60b7c0ec827b073e1fac40487cb0fe25174af1959f155507261c395e50fbe076456d415b85ee007c04b839f021615240ad81c9128e05b40e1850f2446204c12483c3187d09261c38e108393056c17b801f012e042c00685630392143c28582b70492314a15bcc3f18b20f2462d41e78a3e56820e4c2e905ee007c08584e1070e5e1c48b81c882b7079c17b801f012e0e7c0858549001a158c175850f02b6570c61f835b03bd056e28584e102b6304461b41e785ee007c085800d0ac60b7415b81e70493570c503824903bd0ade16e82f7003e042c04b85630ede079c15b86e52b86143c2c1872b02da1bac9998c5a85bb0bdc00f810b05ba0a540f342dd85ee007c085809703b20ade15b966b14d6591461d42b794fa21dc6424235856e34ca0f3c4e103ce07220b0d2bf2a8e2e02034c2f7003e0034581401f80d2570c372801f1d9608d42c1829f0b3a058211ac01f0ac64aa400f80692b86588410586e502ce0c7c11a85a32af216c42fd896306f63ca416e8b4307d25a622d8c01f0ac623342d1801f00d23b2c0678549046a0b745478c9110b6217490e924f0a5e3bd458645a3803e01a476580cf0a9208d40b38aff106629dc5478c9115fa397c4eb423580d208d4ae1859d0b060a7c372801f1d9605860cf81611a0116760b386e5063e041411990f705a60dc4bc345958a1e30fa2c1c0a92a4d12fe45a88bf24461f1425f4545872a1534a28849f175912fe0e1849fa44607140f48f00853f0ba4118978b29065e3c0128103051a396a11ac01f0ac623342a68c91003e158c954885d116e01a4ae186e502ce08d460687f312c60a7c626423580d2570c76580cf10b6488ca2e885d02ce14bc24f8a8f187a0e9c1c3921d244626e44a58235097d14be45b924f2a1e48fc555450794da27a462044bf8dce1b7c18f43f9939e1592188ccb116cd0b7657f8a410cd62d3215fc75f29f10adeb35850b1b250a7e91f8d9c83cf142cb358c36839331e42858c7e82b731142858c4682af2ddc2858b7c820326641ca8f1303ce0cca068c999072a15341e195a510262054911924f240a07140db8065027a0344062815b02021e843d6406983920afc0ab83f90a9a072403482f705ba12fc4b58c79053e1bac629850f18e60c44aea8c371b76370c2b2873d0e7e11fc367862b18be0adc39644bf80d207241fc815705ba3a940a187db0a2248144b3816d18e23c84375832f282a30c216ec2dd03b231346228ea502863c844a5969f0dd605b4a0a8c2f28ba57e462342dd906629b20abc3f90392055c47c8c79121231da0abc3f9039201a415a84bf03b231346258959188a3b6c5458143036e055c16e44bf80d2072453942dd82a60b7224fcec9188d0fe60e483f908df23e463443f9839201a41fc81d9188a144461f43f994ea29b42858a0115a50f6645b923f16e10e0e33b875f0d690c56aea8707278619ec33c852700765a4c39641c9803e07244f742b78c22182c3038ba103de2a020e4c069056e0724419854d07060c541ec839528a2488c90e9205038a0fe419696e11e42252c2758d5b254223821fcc2f714420fe21ecd57910660bdc6c989cb1af212646b7850f1b1a0c4469983d90f96493c45b81b7036a1cf439f80c1029e1b3c315895087b30a7c37583a30a9a5a7caa8816d00ca05bc28289e12542252a14fd333268a0a7c7904315956a2b741ca9451065a0c5455343838a16144475281430fb65f7c4198d711aea3c84b4f894b0dd631820e4c2b703920ed4abc83830ebe31f4a6c877d137a56d438283ff0702575c1ec8dd11e72352a1fcd5c71e010e0e0e4850b0a2223e463e8d7083930e1c0e442b780d20e0c15b83f91b060e5451694511bfa0cb418a8d5e87f314441fc4403872a51b4a2843f987f228b46b643f98fb65f7c6c4438380d20adc0ec82b515a2050c56b863711e62b64aa68a8b2aa25a7c0689002856f0e0c15b43d99af6142c6bc42b79d160e545169451244648140b6894707b20adc6fc945d1abd0f6638393c30a0a19ec9e58a28870707645008e2515a50dbe50081de80d301a41b7811713320e0c1ec80cf0a1631a21ecca0118850e0e1c182f70a9a31bc247856510b62174911924f116e06d439e84c512d631e4b4f8f012aa10e0e4cc883318850dbe034854d022e5454247836f10660e0c5008e1d019d0e0e034836f10661534a8a950f0f7a55ecaec85a70c6248749118487091e153408b871d141e379c790955129c21b4425f85d301ea26cc41b436f8a9a545424589991ad90c561748f9c80d3007c58180691066007c4bd4069822e01a2188c70f1b310c3e4d9951885bb5a7c3d19550857f007c581423f97ae0a1210dc9830ac9082654a86b0839b0ba4a41815d1e8107263b3969c838f15346d0415d835e28aa034c56303be007e0e883b3003e2754078815d020e04247a08321063e01a4965872d0e621c143a78ce705a901a600f806902bb03c44ea83b3120206140d08321063e)))) (q (q (ReplayFast.packedGroup 6 0x342b184a522ea457c38f84e922e2451c84c8303034241720afc01f0172157c0e880730ac60afc084c15f071a0edc2af873302fe2404083810901f20b7428d83dc82bf150c2af953d0a36145c0af84db09b20fb4258852682bf057c0d08852827f074409f821b06fa01cc16f80b8843704fc05c8e570ebe07441be413f83a2033c2a482b7027e086a16fc4050ebe116a10dc0b903a22acc384821a827f02e415b81d1019e157c15f813e85bb150c26c84db09660a361f78852827f007c1c681d10a9202e41db855f0e6601cc2b1817f0aca217492788b72abe0304252801f03a204fc05c8901021201cc08380f927ae4b14b6590d082ff150c0d5818502fe0d040b092eb070a14cc14680f90b320fbc26d968f094a11c215bc1d10172033c2a48073003e158c72b82dd0ebe0a46a9e838d076e1ccc0d58fd727420a4415b81872d810a461c2829127225d9a16ec0b92a7a074403985430abe158c294851b0aca2174927955f018206d40a784db300612944be42b79d76129414ad15f22e613bc84c421b842249e20b0c5430a7a10f447a40b983a601cc0b081d1019e15740c4934b052a086c05c82b7090e335c5748c5c856f1bac2a585651ed6217492795150a0d02e614a807302c20744067855d03124d2c375821b056e2bdcc0088c7116e02e439f42b7852a01cc0b081d1019e15740c4934b0dd6086c7b585e71561086e0e88295106a086c15b869505310ade06583cd1b9d0a56039816103a2033c124c543035615740c484af0a024d2c3bb873708764e0a0b0c16104920a5415b848718b90a6e53e848718cd0a561248161052a0a6c2438ae903a635da14dc1612af207445634295849207440b088348493074c12481610a92074414c854903a2007c16e829b2ffa0a5214dca6d0aca217414d886485bb308c4188a68853329f41988c668493074c2a4951502c207442b2885d249e3074a9597fd159d0586124829902c2122c62841618a9209242b2885d116e493c42d829900e6150c22181610d1206dc061873f0e7a08b42d384a9106e186432087ef10f90a660e9824905ba0a645748ebc8533007c12482dd05be122c6ba950f0f861fd40659211295e0d8414c82ff060257ba16fcd1d15d233ca16ec3d30493092415bc1d114e50a6e3c68824849305840e881d30436092414d82dd00e6061c7a583af053611f40e981d10a860bac15b8ab3072e5c9cc0094510dd60d2c16f880904f6143c54242b7934e214c4e8852b045a205445882b685d705941f796ff27ad0b76552973f056f143c557429b83a2007c25642498436074c0e897fd1565086e0e88ad882c305840e889cf0a92074c10d95150aca21749278249052a27a47018c64852b20c4620424993d2373a10dc1d302c207444e785490aca21749278c1d036e5ff45ec8ace82c307442a4816103a6092403981871e96158c14a829b056e086c16e8d8915d20cfcbfe42dd9caa38847018c0e8437214c295821b1b122ba41cb833f24f1086e2a1848f04350ade0e8871d2a2a31c214dc1d103a62b6456b8ab3072e24c214ac543002600440b283ef11ea06a429980450b2611ca124caa51aae395461a416183a2074c2a4816104920a5438e973f1bb50a56a8a856510ca1e3444b8c42849305842a482490aca1c74b9f8ab28493216c432921d0f1a3bd444b8ab882c3007c0b0839d0de639cc11ace93152d066e84c84e922bd056e1a98fd880e7066c11a815b1df201cc0cd81d1019e31a47129213198101ce0cd823502b6007c1248073129d09260e880cf0a92066c0ad81d113aa3ab41248295186e1a7463b4295a42239541c88d5e84933ab453a8aa71cf22b6a0cdc19b1df2056a0e4c01f184901ce0e9838d076e27549e18707059a01cc996419b83a2066a0adc1c902b608d60e98d828393056c64f815b03a22b420adc15b2e5e007c365419b8a16033a0adc15b001a05645e2800d2d8e493c40a92bf1991056e0e881c9046a007c0ad8161249e205428580cf1162066c5fa41c9839208d61cb8c01072e007c11a9211184908d600f8a968393007c0ad924f102a058444b8d5882c3007c68e415bad8e2a74a878c2c82af31e46b089971ba904fe54d923f14d101a69d08986803f04fc17b801f02160034287850b16aa0bdc00f810b0a1e055c0ad809700d204fc2a4800d02ce1b94b109803135a07cc5a08393257e49e414d8161102a11f431580c1116e417cc14831082af08d409f82f7003e042c00681572046142c124415785ee007c0858097001a04fc034815b0a1e158c3b781570dca1cac37581c9168109262878b54846b0bdc00f800d02b602320e4c78716b9056e0ec815a82af1384285815716f20eac31b866507420f6a0adc387252e0e1c17b801f012e01a413d813f02161524006815b052a5e1c16f89d7101e0e84b398a4a82b70bdc00f810b0a16143c09f800d16a901a6034813f82b604fc0e4823505ee007c085850b0a1e025c1cf85490492570c4d6858302da070c3e59223116e204c95f923f1ae509261248d6e846b0bdc00f8ff903930bac09fc15b039208d419382dd05ee007c085850b0a1e025c13d839f0a9212fc39f863d0c62092417b801f012e0e7c08585491aea360cae1858302da070c99993690f961bc437688d1027e1faa11ac1c905ee007c0858097056e0b74811850b0469) (q (ReplayFast.packedGroup 6 0x4060328157018a150c034950d1b1635b42878d85176a231c3e5894b1e424a843758505074658c2062c069168a0196068815700ca040406282bf05c60e544bc42e3803e0dec68542bf82020afc0348b17304e2c0a15fc06505c50316080806500d20e1c2a680c5057e0cb4c1383ce865b01a443a83ab19910afe00f8169304e3092062c06910ea0afc62e8dcf018a0eaa15fc01f065a308a080c0d102ae0404147c96f051e0afa1e4c47f19fd0afe33b82bf0ebe14ac2908b7f0c16547c358410180ca0f242a683cd020231741e7c9c10aca11fc6284101aaf2367c15a850f1b9e04046a48ea31b910f3600f8c25003e55e4196cd1319fa0cb42878ce11d4634321e4c069070f2c0c16fcda105be0d84abc8b5086c311fc5af42df8aca0b7c42e42e5aa562d7a16fd24f2a565ff45b4406581a2055c03282df05ca0d841bdcba90ef60dec6d589e71a790dee2878cc31aa621346354361803e2ea467f831f8a1e345a172c06917521dec1b0801f05c90b7e068849905be0196068815700ca0e1c03488750932150c00f831f07565cb40db80c10fa60ebc1bd80c518d63cdcb7c43af8a9a143c1808cff06b22f521d5c16902020eac6618ea319290eae0b4972728a260049118910863f33246d8850f1bde0c7c95f438780d20194084824516da3a8c1b0cb03162e213459b42458a1e2d4a032c0d102ae09142a6849901b6053492787bd2446481440a8689003e0d844b383952446071490e82b5022e0dec44b8359070e3a8c61a80651ab10e1e6f78d5318322fba1bdcd17184a34741968ea319c50d8690e850f09d660046d8424581b61264034801f029a1ef4927921d102a09141a0cb2916da225c7518b36848b143c5ae8b2530021ebc77a83590dd62cccbd38aec829b06d40db814f01821f4c09c809d014606940128f4b096605341b88379288503460688d8901a2310c12280d10a9a0d021adc50f1ae50d0646a8d6c80b3036c384820d00e6028c1f780590a2d0cc62448d6c8523488ca2e8d308317062c0d4424581a2086e0348b4481a3086c637815701a2086c12282910a86331c95f8ded063f2ed440a42918a1e36ba122ccc7304e373210dc21b048a0a420d7c1af02c10916516821a82cb153465b86931b9d034610d887901a2086c0ab831f02ca0c446f64165848a279c28780db0a9a35144e087091f9e159403997ad08fa05941e7431f863e091415a8df502020cc47518d568663153457d8ee8863f091428782b51b8a27ac4594301924613ac48140d18436055c15a80d1052331440e4854d09123ba2068c3950a9a12f408b80d12fbe2fa4ad28813102a12240aa81512446493c90281c5036e27643d1421b80d2007c10d8291165e2c2c175c85f163e0f0cad288150d7a518a148c069160605fe034817f3051086e0ab80690522086c2a18b5b0a1e2df4257822d1fd205aa148c15700d2056cc14829105d60c04188c4af1fd10c064d888d485d701a45a94291872e0a42172cb250a1e2caa171c06916bd0a460348b7282b701a4581415782ae056c6c1427fa446487413ec8d72d3d056e0ab815a84af5cbc67c415b803e5cbc6794157828a095c237827d052209fc0ab80c502b603141758689072a153408b82e52a561ef4911921d240a0714171874885cb0e546a582bd04c60d645f1415782ae056cc138dc682b755e465c4157872a056c0ab94d91aa1055e1ca81571baa0af473d8bfc84ff09fc17280c585d60e542a692bf2e5a204cad281b7244648740f4815502a2031490281c50e9213ac07f8b1b27190b9613f82eb05220b941ca8c9728a20e542a69223243a48143a484eb1d46332a175c85102010b9615a8689072a153408b972728a21d249119205038a0b8e27580648203225c080881284ff110c1488689072a153408b827f19824afc409881517d25694911955f02aa054490281c5018a03fc4ff8e29001e211420684930a1e056c0bd427f893209fc16fc96f051e0a7633b8fdf0ebe0e0c2d98b7e84ff0e5400f815b1ac20af410c979517f9056e170815a84fb007c47c8d1480cb4874032874b0e92174c13e8809053a0ccc17287ba84fb09f413f8584853b0ccc40482e302f5095e0a282570522379c1488be9091236a2148c3951801095e00f8c25003e28b468d4245803e346a10dcb7116be0a74581419980d204220bfc393162d05ae40a83c3072e2dca0a2c069021201a409fd72f16d5042600f8b2881775cbc5bc40b982d606b40a24073af5a0eb47e5802480b351d402c406983a604fc05c83b70abe1ccc0e880730356007c034894f0312383425785010332267c03f978d021e02ec78540698212074403489cf02fe02e2034c1d10172033c034817f82fe01ca034c01f071a04240e880ed027e02e41db87330356158c251865722da45d47f18257043603ccbac824505221d3c0349173030e0ade275909885233e2498a4245819a482c632421ba976091209fc0b91d5a01cc05c8993021207444e780cf0a92042405c81d10aca2174432878d13aa143c927801f027e0fac44b852f1861057e2c68d76827f2a4ca878c208213074c03980b9132602e4039817f003e01cc0e880b902be04fc2b18109067e376c909888082bf02e4039815f02ff10143af845b1cad057e0af81d10172033c039801f0ac60a4410a81d10ac6007c03980b90522) (ReplayFast.packedGroup 6 0xe6469c444f9ada143c6c243e583a2071c1f243eb8a1e11fc6e443e5965205fc43a83db0ac90f761ca835912650f6e42e881d10c90f6645a88bf24461f140e28a19036d0f4e1508ca0879f07445a243cd8e9e28321e2c54b17a50eae3838a0d00d90d8632689bf0432038ca07433f86aa568a0d7d5c51231060e399855b095e1e640c1818d035e23d219cc5b917450cce1258b9a863f150c50d42f5875a53d2172c499190d08660eb821882bf0e540af429b81be1e6a13ec54d130109162a68792847f1624447421782d2322a032c29300c9042e17b810a8297052c17a41c981ba1e7a04bc2f7012d05ae1cc833880d316bc3e4403f807e201202cc06500b201a410b82e502d60724581854d04fa159442e924f116e27a439e8a6f0d9e1dac37e41c980ca085c62e416b80d201941728217053615340b5824510ba493c4f4863882d7019403480590392085c172829b0a9a007c5388c65184625842478877113a1594316885b10ba493c45b81b7036a1cf406480c3029e054436782fd09b608fc962816b0ec6383a14dcb0114725b0c585427d9bf629c42458c4e842f085c0328c50842f072402c82e50a86019428780cf14021a5410b8565091629ca10bcbb510b9019614d806500b255e410b950f2bb255ec3de86cf0c56488c90e8bdb063e1dac398872b0c161bac7908db107fe367c1bf8caa842f019402c81c905ca0a6cabc801f15262aec2a183330ed6085c562877b14022a84067945d0f96493c45b8e0f045a4b144274217842e184439787310dd61b3ca408f20842f2a4c52c8217130a383c55088c70f963a8c13e80ce86670b94032829b0a9a2b0c2848bd085370194172854d0392016414d876b0dfa1b3c370873d117e21042b2850f08fa033c199861117f61cbc35c85c70cb10cce02c82e500ca072400f829b0ed61bf4367873d0a1e033c500854d131a12f410b8ea306660e8c1b084be86672a74532898515590a6e2a688d52af2263456683330a862ed442e85090ac90a6656f90d080cb0164032833f05320b94034876b0c221cc4367829b2bb2290a19fc2e500d22d4c02c8a010667143c0674299803e01a402c81c905ca0a64032876b042e0a6cbd98aec853701643b586fd05361b3c45f873c853701a43e28841067e29fc2b2429996622c9414d8a3c80cb01a45b8806505ca016403482991402033a14cc5491caa143c521406585ca01a414c83330912019419f88d480cb493c3e3885d118215942a58064867f152c586433394962e1414dc48b13210a6619f8a42839307241998c68847f488c1d19551047e20220e4c3332e5e07220b5c29b053105160a2833303920b940b54387887203dc3c1416b94e61534b63924f10ba05aa1bdce551a450cce19982e500d22b445b5854d2a2a122c6d44365ae5e2a5a1b0caa5130a2972199c0690a22142c02c82e5003e0ccc0678a011d723b8475a8361120a488c90e969f17b63c84a70816d0dd6197428292a110aa32aa1b0c01f19fd0cce288850b157a0ccc500833f063f0c7c6d7433f96ba2d6c2a58e5486674c843d38b56863f153472a42eba54213f2172c1d900b10b8e079865d28fd0b7e43985ca857f1c2c39742bd89d64d12122d2570aca121c53d421b9c3215920ccc61d0cda1fb4446416b867e15920adcc25299631a20abc3b50e120b020a1c3672e1102ee1988d8880cb48fc5c2405980b202ec171405980d2158c0ef815b017601640a18065063e055c032c0bb02b6050c15f8065017601640ad81430a8612640798103020a03e46c595510f96493c0db80c127ae0fbc01284b30459050e0ad80bb00ca03cc00f816b191e050a0b5c01f01760194079816b1dce055e0ab805882d7007c1d195510f96488c92788b7036e05acb638c452e26534c39f416b88c233d20a1c54d19ea05a40a195f282bf0e8c1cf8ca680b302ec03483e500b214c42b2885d249e057a02cc0bb00ca03cc74180bb1b1205ac0ad80bb00ca03cc00f8cf32e5e360c198893d03320e6c1cf8c2f181e0a3c081810501c203e402c4199817601a41f28bd082d7056c05d8d89017601a41f2806501e60cc45e8893d074631320adc0bb043504268f391b9089e3fc205dc0690ac6077c03280f3131e056c03480bb02d604245af9827162d04260348b0300d204240cc94d918fa26c41228815249e0b92122c89702fe20b459a419980d20b7a0bfc36116a503162858b18817701a405d8109018a205492796c716d6150c1228bb516d9031603492bf162d02ee0b5815700d22c0c0cc806902fe205492781b7018206d40a78499003e02ec9eb92c529465e5457840bba49e06d445b80bb2d720e5c062873c851f06047a5417f916201a41138c0b057a2be20b5c069160605ac0cc806902fe0baa0b5c069160605ac034828f07b22052147c01f00d22ca444b88b1166e0834578416b80d2368400f8b2902d6206c42082390ac905ae1e2816a82af1d7c24c8677137a1bfc3f34101815254a2068c97713d10196034856300ca077a062c2fd1fb10196062810100ca03440ab828f063f2ea418f8595188d0c7e3bd8ba9063e32846988d85073e09ec196c2e106ca517218fc01f063e33ba147c15701a20a3c080c06502020b8e3d28d76820301a40ab806502022d1415fc5431b1632846218d6d04f6143c6c28ea31a620ccc3de88b52df1))) (q (ReplayFast.packedGroup 6 0x17602e80370046021c2a6805905ca034c42e924f116e06d439e84c51b05017602c8087037600dc04a8543004615340518d8b030603e442d80bd00ba0a4207cc023010e15342b2833106b6365a02ec7090a86038c42d885d2446493c45b822d036a1cf42958533109e053c36794db1e8e0fb41f7872d00ba02a469b40a380b2150c2a685630e8635b4089876f1732028c698966b017a034e05d8564817b21745da8d8481471bf436786e10b361cf40f588b50e5e179471c409581c6193424c83cf20be09843e9843d2a95017614781a9031605b401282b3038203cc05f403780463a2c015c0870a9a008c3278565017a2172001c91b036e000c3d140238046021c0158443072a15340328117014500ae02c802b142a21e2015cbe900560254b978da908fe371a015c395017a0ca2011c08700b2158c02e8023082e1dbc02c8be908fa105c071803701520f9c367802a806f0e542a681ae8047017401180870a9a00dc26580f8806f01645f4847d01a60a6c03d9379006e5754a0581ef1d020b5c22c92a10e261f2c902816d0a0a163c39186b2806f06ec1f5803681a72fa419b813901520534b978de91d46153406988ff1b8d053609c80a917d20cdc2a683eb17ee3ae4b978359060236ca09ccbe9066e11f41ca854d12660f641a981391d46532c6a8413997d20cdc1ca854d08fa0f641f594cb1b5103e62b2885d249e06d442d9223240a22dc1ca854d07b61cf4262849e80bb008c04383950a9a019408b805d0886028ead283c310262054911924f240a07141a081b680bb01745f484e102160e5402c84cb1d460cdc05180a9040e09844f9861112660fd495084fd06a634f2051c05d09c2042c5f483370272028c1f980f906b23c5c8a184491b8d04e602e8be909c2042c19b83dd176203e6b978bec80bb01645f4805d01f223ec19b83eb060903e60e38095866e0124085405d97d201741ca83c3103621046f3850b120d008e04380590ac6008c2578095050e05340718ca30396036c3b78be908fa04e4054809d01460f9c47a80f9282e3154a748369055104e606d84af0272041447a80f907c5053604a8023010e05342658ecb029a0cdc751823908fa0e540b28058812b008c270808700b2158c08581f90396044c5cc85c717d202543b7847d0e5e1cac2cd85e31b5e14140d28f9083f3021c0118be909c2042c19b8ea303f208e6054823906b20a820fccbe908fa0164265839502cb0f74499823906a6081c4f9861107ea05f469e4023810e008c5f48489121236c204ac689012a12244378cff05f236c204ac54d061a15944e0816880bb12140b24023810e158c02c81f90046105c3b785630376158402c83af08fa301420b80db0ace0174054853b1f2237146de966b1a8901760008059075e11f41f386e100ba3e4404a8d0680bb038c1b68543013a028c07c821d27ae0ab422e805c812b3e441ee8bdc8047021c2b181bb0ac207e402c80e306da0ebc23e83950a9a00041e480a9027203cc0e287cb249e06d40a781a92f8e02549d380232f56058418f84b11d350f2623e81f900b2158c1e48169079e1dbc602883a879f150c071864d17ca075a1e4c05905ee075c6d7850f1bd90ebe22183950a9a019408b97c30aca216c42e9223249e48140db81b5068302b401c80d70f3a23440c941f9810e07e40a684cb00b211f40dd8d0105420cdc1ac8239015214ec30894a310ce05f401b43378792342a150c967017a205211ccbe108fe2f520a6c059050e1534be1856501e6216c42e9223249e48140db81b502da03040a781a9014604dc11c80bf029908e6299852512be600a0fcc08717d2132c5f4847d072a15340fc80a90c22528c433817d089a367a0fcc1f902d202f4b1941f997d2071e17b83eb1b560ebc6d8417f80f6346a09fc2a11b15021e1e7813f00b2021c0e88337038e2dacb978b29071601ec0fc8895166e05fc57841c780b2074411c83df102a21742b28549038e0ddc1a043df8a86036c071924f116e2254ba8822d054a12cc4278e4321ee458a19bc13f00b2021c0e883df16be2dc45b583370c6a34ec59480332a9a071c4d8838b062a0304add89a287bf2d7c5b88e650c6a50b469d88bf0a3a071c4d887c508a24f0c0da83df0a3650ca09fc059010e074420b813f1689105e32680e309320d8429d82610c2238ac3e9413f827e021a0bfc8151d0d04fe02c81d1142a071c0bf856510ba02f444a838b16525cbc1ed839716f102f692781b5029e22dc02c97510e7a219ca604087810e02f40e88b45082e11c42a489b10216060c09f8b2888e32c5c11c830c882f105c6bf8b17122a2dc220bcb1716e2239c18643e59ae614446c840bd83a22d140e881c7010e2c5c5b9869316e1021e02c80bd0ebe021c32689bf09323faca068219135a5102043c0bd03a2021c434809713622d140bf830c810f02f404381d1168a01640e8875f08e2217443283e5116e1e345928b230e7a3a1cba886cf15ce219c130861113e24a34a528ce7082d11c60bf856513622d4c5d4851116d50f96432878d112e2c3c1c983da810f07443af8f2b0e124cac11f852b0a8e19bc4e686cf02fe021a05ec059017a0e2c1f2948b06f25e1c17243e583a234045a28875110d02f602c83e50c9a038c24c81d703a209843e9954b017a417c17243e587ca0f3a237ce8d194e) (q (ReplayFast.packedGroup 6 0x25c07e83972e7e0be4b9387490cba1bac04683b324d60b646a4823b00e103f60428e770189025e01b85490046158c3b78097006e15242b1878b0aca2174b5c9422818b021401b854900b200340628389058e59fc0e98214818b021401b850f0a922aec557839707b6086a04bc39707b60fe2042c0fd006d01c6083897e80930a1c1d68e3503de0a1c1d68e3524d608f4042834705550036006803780b200ac528400d8216031404b8071022e152c01b800d00ca016452880490d264afc40d8841144e06fa024c11700b229444e188310a1635dc6c185431d7a012204bc0590056025a068c187069901c601b81d3005601645288065006e0034078807100560342078c0231b1503160e98037805603c458b80f1006e019402c8a51018a05a40ae864d030a0e24601876b2ea60dcc15780c1036e1ef490e8ef50a1e2cca0c2c4430d1206fc5a2415d82ba0164528800700ca1a24011818518061dac6028831166a2c9c77a88c72d72454a0c2c831037e2d0a0b4c0f1148d057602c8a5100ca1a240c28169088619340ae838918061dac1e58373055e03040db87bd243a3bd4287850b1a7d05760ae81bf87424afc3c3831d102a1bb437884e305f25464333803c82d315240b4885b10ca48743c68ef5257e05746018fff16690616528850b149105a6513850b16c1031607880c482bb142c5a340f180b22944078810b8a1e32aa078c0f100b229442a6839f17b60b1407d87cb0fa2232407e93450e961bc4376866709c6202c01ec8b7249e06dc39e873f11a200f207ec50f004636c2078c059012f29442878abc807b030c2d389b2806f00dc01e8b7080930e842a585650ee639cc42e86690cce1bb492788b7045a06dc39e84a901861b54187403d837e152404b8049007a123c2b1856510ba493c45b81b5036e053c060873d2ee21cfa04bc097037d03160118b72812f00f401b80971c42031204bc0230a162de2024c023007a00dc1538e2110622c5201ec023006e292c51d8a4d1a5212245214037806e007c1c58097021600f4024850f01e259ac07e978705d2351207ecbdb0a161f2c28780f12cd6007c1c595a11abd03c60118dc4807b00dc04b8877012e0e7c17b810b0a9a00f425e80f126b6199427a817502e234a424488e913c103c60858023113d00f600f82930216025c2a6803d26b6199446388c909ea1f440ba95510a1603f447b891a807b008c56e850b021500de01e8cc7037e0124078803d006e110c24783a302d215342b28e73127a1dcc42d885d01ee03d432f92232d3e13b441b8439028b493c0da88d11c5103c601e8023006e012466e80f119a2008c66e848f0a9a159442e924f113a18ac2a18563045103c60b4848f0a9a23f42b2403d80922f6c3e888c901e2538407d93452c8a1f2c01b8bc70916199c334806500b229443768d07116e0e7c221873d0e7e234401e40f181e2008c6fa411f804637f4657814481e321dc024ca89037e034456b839f0a9a4d6c33286d9118e13d4468804881a3008c56c4037806e03c40688831196d03462a68023197e034466e40f18396008c5ed82c501f61f2c3e888b7119221dc0678bc71bc234444fd934529c2019437686f10cce1cf439f803d8daa2bcc01e40378a9a00dc5468d3b150d00de2a680f103962b4c0118065006e2b3416888ef26b613d44638049857a05d4490403783962b4c1cf80490a9a03c4b358eeb15560e9401b88fe81e3008c5678d3b15c5012602489cf17d1012654180238092008c0fc8ead001901263998049076a047c00f95f1071605740fc855f01e257ac2368853030a06844948b1282bb0e2c0ae81cd05d24f44a41820e823f00ac02c811f00462944024823503e24a8c1c889d519c5047e01181c119e501260158023001a07c2011c1f9038201640118a51023e1d7c2028e5708b6012208fc2390382008c02c8a510a920df408f423983823624745802300b229442a485630506150c1988ef104721592141c02300b229442a48846847f072405a976c84732174315924f045308b40db853313bd08565258d3b1489084e079948c83f300ac0f8c1c10119072e0038058823f282c2b24071872639742a48393257e394c40988151036561ca3192a3249e1b5436995a5036e07a40aa815105fa030c08f811b0fd60a0c320887d0fde384c3b8883707fa08a42728070838f08d400380cf0a9207164008564838301641c49296837f294402c41af873208920cac6dd104d04e615c81388317190c1f48f031389060ebc994dc82cb123c2438b66829b0bdc0f996bb286602ea09cc2e107360cf2089c72f0e62170c1ff40f98e0e1cba075c06d0cde25542ad860b037e0eaa069d32b0cde08fc38483b129b25724200860b032902f643384fc81770c1c0da40b181de1ad435c80a38cde3b7a043c2151cad01ce382962280bb204c7774037a44648747f081c505765382015c1d90047016402e8037082e036c0158023010e153403281170176159442e924f116e028c1bb83e52ea2225439e944106d20a94367884f06fe01cc230854d0aca217445b873d249e06d442d89cb19ea34cc17e839b01d605cc404893d0162246a039c70900e61b3410981f0814715342b2885d01461c6477340a3850e15342b283c51ce22172015c05900ba008c043854d0056105c1ef885d01a502566c8850b1b2d) (ReplayFast.packedGroup 6 0x55417e8809015e035c3ce87710fd2384c07f86631d6502ee003811703b605840e8818505260234aba80bb048a05341a9977f136a3eb20a6c007048a259c40981e91f5a070466940bb800e5cbcaba8b1d16762dd495f835305c228444c58813102a48340f986cf0ffa20fc05780bb029a053c0aa8225015256fa046c00703b6023468c4185800e56f4c148b0918f6306c4b88fb0811b001c0ed816103a205a43848199041a02341d8818506b25ae45ff8af503221f2c2a88212830b022c1228184811b001c0e38a2d011a27f20ccc16902c207440ed8199000e0a4cade83b10e120c9c3a1811703964afcac3946310262054315862d0c6a18cc36981e9249e5ae40db81b522a203040a8815505fa202413c8281055e035c1b4879d069222943b88e13251a1be41fe91448397001cade8117163a334c4c485512e5e33340e083592d722e943e580a92926070c3d880f302da50b41a5834d035232f41bc82370bed070600385511246259c0ba8813102a246c911876d2925066600395bd1e7905a600381db02c207440b481c1033234aa0e0c0072f425c9c045827d167e001c41e8e0082d3001c68c86890ede070400397a13052022c0e3853b02d2454a0e3c00718d9070600386891d3a5c720b0c1db02c206fe0038df0830b248c38a8f2282c3076c0b2800703b637ac0e881db006e05843bd808b13ce01620b0c1db000e379406980071d9e3552069c75f01a500de0ed8037018f0594b978093800e379201bc00703b60744bd080370ede3704be286fc806f001c04981db006e031c6958c071bbe075c10c97951905031e0038165017a075c10c80c717fe5e5463d40c7800e0744063818515e902f60038dca806f001c0ed81d10ac25e8405494a304c21844110928d017a00dc0b08f3b1ace34ac7008b8305c21f320b0c0a903a2076c0df40378932528c002828f2f5600dc18f84cf01de12c40b040bd800e02f46d24185af2a2c22049c1db0125031e113827f1025024e00381d12f42045c0c281c72d6e070425c957903325c9c9068bbd078248d4a5994b7299a031c17e88130ba6024c31d862f0da620240f48790838f001c6f981d1022e059404981c5000e0744bd0957916de05a413141c5800e3312049c00714122dbc0498bf0830b001c0548185037e07066958e01107a2e0a0dfc0072f4212e40cc9727299a1bac0df86cf0e561cb4308876e837f001c39e898b0f622cea0ccc0071a4e2cb4b358ce8830b001c6f9800701525e8422184b902ca5c9c3a594cd0cba1bac37b971929460984308928d0e5a1b3c433873d09fa1ec45ac4169800e5ae41ac87cb172a0644079815c8167153c1cb94512af2488c90e969f2aa23c84a7086f109da20dc059819882cb001c68c415d8df6523208fc465288d042e0038dac81fb001c56a40f1a8be00a2062c0071b0d025e30888a72a0e47fc5b140958e0629e2046c35915e9022e0038b6e810b0e5c4ba4071800e022a02cc0071aa900de05082372ec500ae2a88cde804737d456c848d1b61007e0038df2801b1c3c1604007801a016400f838b050e00ac03881ab076655b400393790e7607bc93582d900fa574c083862b2b020a1c1c58427121a0aa2003c059003e00dc2a4829305ee021400383970046394c18e4023800e02141cb80370046485c77a402380b2007c0158071133a2a92003c08500b2007c0158007006e003402680230ac61dbc0468097073a1bcc739848f180a025204bc059003e00340268071133a34c2046c059003e0034015800700e2267401b804d0716008c54f8ef51d4a236c55a408580b200dc2a4801f0056001c006804d0046158c3b78085011a025c1c88e53180a047a04bc5630046016400f800d009a1dbc0468071133a00dc2a4838b01fa35a2046c059003e00ac00380370046142c6028adc810b016400f800d009a03c2038c0590056007c006804d0119019607780290c161aca02cc02b012e003402c8b07012e019401b808502161a24038831d0189042e01b80711465025e04b8071001a071c02c40fd912a123cc08409780e2019401b809701fa042c18e8cf88217025c07e803700e2380c2878cee81fb025c0388a9115365ff42448a92812f00dc2a4809700e200340118563153a34b467d8fff091e3bc44cc8e531a2615943158b3107222174676924f116e0a3c0c381b5036e1cf40a780c10d9e5d9c26e852d0519025e038800d010a152c04b8a991a4603f41bd848f038a309a07eca9919ea380c69140c580e233ca04bc50b006d02160118d1d00e300ac0068059006e1524287808500e2025c06283892cfe074c163889510ba15942478b5a818b021403880370a92003402c8287000e0314326844f072e0be4b9383db0e9219742b286eb173211f435a82a327da1844303860b0e4a2814b73802906ce0ab417985a8818b025c01b8549018a0e5c1ed8c90818b00dc2878549001a3a2c2a18d73091e159442d885d243a09fc45b822d1dea2d0439e852b1cce133469781870d9e0b7204bc0370a1e142c02c800d012e074c1638a42812f00dc2a48059155e0e5cb9f82f92e4e0f6c32e98010aca2e64375847d12122b0c32693ed0d6a181c305872500522afc9dc8aa080e3021401b854900b20034062807107120b1c44a967f03a621740b2856480e302140628831006e15240068059050e))))) (q (q (q (ReplayFast.packedGroup 6 0xae21a5c6eb06ea12bc4d4858f24fa3b64060804f036e08743de95df243a1974a8e85470e990d1639796e30c223cc20f6c611114e3adc8ff86e1068e07b20dcc73d0e7e1b3c3158929267e053c0dc8bc885a75b1c4618b9085370dac1b483a70aa60e8c911921d038655440b680f306965874a3f40df8db211ca05fc07f267101360ed829b0e660ed4af88e81050e0b4c1bb838b1d7e02fc06f8081120206fc02680c501160a2405e40df868a037a277c75f037d13b6267808a89cb01c40b244e3abbe1ef432e921d0e9913762c8858b10d91166143812f026a244c76c82d2870b3c7c0f784588307060c1c244cf81f60712071d3ab01c6492a265c1cd0cfd12c68bb868d22f112b631b8d1a89470b2c9a7430f8196035418744938926247224fc5d7276d124e6b28055305512467e0868b1f85055e24881970742055a248c3970726041a247c6070c1607321eec4c307b9122e4f481b5051e0564172448985025cbc168448780964d7a242c8a307e6012c0d442fb872609ec17d92d688ff1a241e4c76f07925c72239c66529ca13d49108943118d11c67188754887f10fc219843108363e9a21fcf87086e10848e8431f883a0c7a1e9d51d12d9011e023919c84a3447c128800c8513274cbef413f86b6065c1cf82a281b30f4c09f8ca6817f0a2406c80bf087e23920e5c3970f5e52dc40a86cf116e072a230c55706e60a1c145875b28a9117620488bb0bd2215a0e5c1cb0e611146372982a888f5c9c3a485d32fca0f0cac386d5102a185c709924f045a21f40db84a90c82111c40541e783ce089a226c6890899113e8c1979f22f511361bf8657093a47c424080bc88932b84216842122a910f6bbc8421086e45820f3c2e91026079c40a4439a47e346a213c637112648fa20bc703173910060718dfe87df01c407e420b841623c206fc38b070a23b448680df07dd0ff63718e490e5506c60d892d087f3065c11182f283af075c31a820487df0da481e43eb88124a3477643e783b20312176c6ff0dba1df4176872906ce18445a443e58576517417943e380960fda100c297040104562628115202e0c321eec42b24ee207a1edc6171349001e003876c87b3001cade43cf800e3cea1e4c0072e310f160038e9c8783001c7a443af800e5cf21d5c0070a310e96003969a873b001cb5b439b800e5e821c0c0072b150dfe0038c8086fb001cb87437b800e5dfa1adc0072ae90d26003956e8683001c825433d800e358a19bc00713690cc60038970865b001c60d4329800e2c7218fc00709210c760038a2e861f001c565430d800e1452183c0071bed0c160038c9a8603001c67442f9800e3532179c0071a690bbe0038d6685cb001c6e942dd800e2dd216cc0071ab90b460038d8e858b001c66642c1800e31ea15ec0071bad0aee0038d948573001c5b242a7800e2cea152c00716590a8e0038b4a8543001c6be4291800e30a2147c0071a1d0a360038d208507001c6934281800e33da13fc0071a5509f60038c3884f3001c5844271800e312211cc00718e908de0038948846b001c5db4229800e2e92112c0071729086e0038af48433001c5e14215800e2f3a109c007180d083e0038bf8841b001c5f34207800e2822102c0071979075e0038cd8832f001c6524157800e366a095c007170504a60038dde820f001c66d4105800e320a081c0071b4903a61d18553125e231c3e58f2103861bac771404984b60954863400da27243e412691a8801314ec02481032e8603a409481d7020e2bbc1fa820706d208c41d683490e460ab413589250e420034004815707120a1c92580cf03be6104ba0812b0a1a0412095ca492e8a2b72094c04901d25d0c10383692bfd041eba1804901d208141568231275616cc0538270820703a4492812f094103a61d6804906da0a1cba180e703de38d407482a50d3608c413740e9924a5d0c024889b01ce07bc17882ad01d2041c08195ff01e608c41d686a10d4609acba393870dd63e44ba08e9481d3012415682052e86039c0f782f1124a08c498f853b01d1041675a97451d7103a60cb925281cf192cbb440b5816a04a4b8b404980920da449280e728362282073c12b1249012649280b52e860a1c1d680e700920aac604804f03de03a4b9c8e80809318ac32580330091039eba1892504620a1c1d6820d020a0d1407382ef13460e1493193ab13ed083605a8d032e6e4c24b8b85cf040a4eac2d98270840f0a1cbb0925a83f31c5c27d41f187020b620ebc5b32755073639a87370051072e53096d70e790706bdc89e88333032c0668b8e830b1d840c28191876a51520c2ca1f29e505a603c9290829b001c5f84139811a031205dc6f3073e0cb409c8ed4811b001c0e8816902c2076c08b808d017626846938b2d19d2154451689db1f5a517461496b7042e1f2c0549271040e22dc44a9751285a1cf415290f7040a343c367837f01b600a41ff82f3004902ee003816901760ed40e881db011a55d40b08117029a0a1c0c296b706a602a459d8d63048a5cbcb5c8d5d0f96524c0e187b101e605b4a1682d30352353411985f6830b001c08b814d052655d40578b3b05c20c245ba83c12966205431a83df16c905360039575029a0d4c59d8a2d1871053600387ab161202be4b3920d296e52cc40988150da61b5431686350fee07a492781b502a2) (q (ReplayFast.packedGroup 6 0x5b7c1ce813f007601b419682172966251431b82c5175206fa036c027007628040e896df027e0e7438d83bf102a22dc0e3806d060208d411191150ebe10e2036ca0103a25b7c09f8027073a251459c895b05f606fc315875f175203ac35c849905c900ee50081d12dbe04fc38d802705e608540cb827105020fe41709115021e13ba013c32307de280419180c5064621a450081d1004e0c54471813f037e60a40e28445038d009e19183ef0ab601b40fc93c30cf200ecaea85270e0e038c950872d020616dc013844881c701b42ad81f9278619e401d95d50a4e1c1c1da940b02c61cb474085b914cd027e9a584af080d01b619183ef0ab61c1c03680e306ce0c5c3ae809f0e5901b60b1816711c60c8c03681030e0e13841058ef30e4a0b6c0a680272fce0baa013c1a3004d0baec0c842510950b6e4718ef30646040c383860f01520fdc224943511be0162105c72d06324d7410580a902f9038e471832300da1d7c0818707094a038c396831926ba082c05482eb04e5082eb1b88af0299038e191806d0ebe129424e847d11c606fc081855b14021c1c7798725013e1d741b8837306ea5ffcbf4800501c6184c2f1850503461122071c5f50206182410580a9285211243158699286a226446f878d060a4afc179409f91c601b477983230ebe1294a05855b0e0e1ccc3a983cd2732177c99d85330a6e34dc313809f062609b2036c3230ab61c1c03694ff01c603e4351936b093a12944f88a0d26ba04d4ac140e385b60d9c1b8806d02060c8c38388690e5e1cac0df83a50bbe5fa49ae803b0e8e03f4309861f286a038c750920108990c8e38387610646053c684872a86472fac1ba836706e221a477f8efd0ec257542ad870707d615042b9939902060c8c3978609063600a413580052a3a112421fc4f303510c8e3b0870710d22fac1b883671dfa1cbc2ef86130dc60c8a1f5cbeb06ce0dc418d845117d60d9c1b888691dfa1d8438394452cce1cbc2ef861304d6040c224943503510f863808e74874313a4273909c8733425c275916686d32bc407d8b9e86ab535c29e430ba62a0c2c258434b89e613e42354345809e077a19fd0b509d647b2185d3150d1e1a448be417d82fa040a099cfd507d504b62408102800b0014433944108ae40da052c7251c160c8204fc0a5013e04b4099883881c7080c1b883731d22578407142fd87220e4c18089d5042d0b4e0e883ee858f10fc081428f89fa040a121c3e1020505d613c804f054605d41f7804d00f630cc605417584f2013c15184450651042e2a1924f116e08b40db873f0a66220a081c10b020635b2085c1dd0215040e0818db1051e090c344817502150a3e1698caa84870a3c16382fd02160b4c0ea824285fb0b4c08582c702ea32ca173c6450cde1ad2169c2d302160b1c173811705fa033cbef8813244651745c38d3c85fb3bfc08542c7820636c20e5d6b9015d040e1738c1f039633fc1cb83c305ce205492788b7036e27a439f80c10c560b1c081855319be503c65442c782160a3c1638d3d1026487477a80cf0aaa0bf44db8dae858f0b1c0e58cfe858f0e2c1cb95d083970a4c17e828f072e042cb979727058e072c4f58db716b614fc2a98a0329c203a406786ed088d072e08583970ed23e4c0e542fd858e0a3c55e8b53072e0f0c40a88b7249e204c0f4921d2446154ca4681c31e42538407b80f50cc2197c0db81b50e7e1cf4064813d0c66247a173c28f15790b4e08581d516a50b1e0ea810a851f076c085427f8e563c1c397410393d22d444f481d502050976291983e84872d4c4ab8abd1b3e2e1c69e89e90f7a493c6559223102a578c44b80cf10d233fa0bac76102ea2e1c69e83991b3e20a46d741758a82224424b81d5056a044455e961116a5052e0a58f0a805728b4007c551072a582441483c32b4a561ca318813102a18b491181e9249e070c0db817502e202b401c800f12361dfc3bc802b050a1fe43f5880b0d7e0bf4173423f87ea350c1f9402da46e170401682c908760fd210ed08304aa21ea0e0c1d90271056604681de821f09ec0fa865a809f043c0ac81c5003e013c0ec80fd03a61dac0df96450115056600f81d3058e022a087c763009d041e11f810e809f0ddc02783a48177527c76c404f871258a405d824300e20e240e9967f2ea6041c194837106e60e3c0ac8553068a1bac22d81c124fa3b64060804f036e138c10e41c1822e19342c782050382033a121c38927c659fc18240bb87124f8c0e986c501760a9c177956b1cd25d4c3e5825d05f102ee362807103a65d4c12180bb054a09fcab5828f0f9609764858a348177007c1b9837107124f8c038811703a6056419f83450a86116c05d858f0d9102ee08b80cf01760da2121c14d07124f8c15a807105a6090caa9947904b90b4e111811703a60ad40388781054a0d5488241598712074c0ec80fd00e20c2c0ac82a52cfe5d4c16982168617074c1c481d901fa0b74b3f9753058a0b4e1b9834b133505661c493e303a65b1c16981590dae1ef43e0862b24461fecb3f927d03e60c2c17082a72ad60c121a5c1d30c5619341a5837783b203f21a5c071051e0b4c16e8e6905c90a3e1528e69051d0cfe1b9837107120e941d082b500e20d1422d834b019e02ec1b4821b29d60cfa1b4c3a50c22229c8ff86cf2c3e577c551862b2d6a) (ReplayFast.packedGroup 6 0x17684d8235213100de832915d068245ea004c009008e007c0e38397242203f40e88047003e00dc1cb808b28a21bec90e94cd0dd60e5ca2892232d3e05b4174941528da07141b39615257d00de1cb921101fa3a8c0464009801211440048047003e0b4c0b28397040e0a4c1d7972f0d120f0cb0594630126205405e86d3102e5ae42a184b9088e48d2004c047003e022c0f380470736022c00f800902ca5cbcb93809329c2150c02e81c5078a5cb472c8f372df200dc07e405d803e5d140a6835902c50026023829301a2022c00f81c5075a0024143807b137201740b240d18116011c103801f017a1becb968f37036a1cf40688903246a248c2de85d3027a03fc22a40d18d9e053c181851302c9011e02380c4817f22dca16923f05420f7c1384047804e011cb2194d920220562023c1bf07b203f401380cf07de09f438483b127ca5b0c0ef97052a7a061c06880f3017e19742f58745044201f4023839305fa0cb4102972f1d36041c16240478786518c40988150fee493c16181b5042e0c0c02343d984fa009c19381bf03a20f6409c846d305205d2236d7df145a20540078713058109f60df8027064e2754236808d00f609f4045446d93aa077a22ec35712450dfe32b837f2305098613092a1058d11460e880fc861f0c3c076842c889b34040b04449ab0237fa222d15d22d209fc7c54437858e15c420dc41b05ca10da21ecfb704fe476221cc73d0e7e543c64644379f56095c8ef44339f160b948b4418383560e340c1437b85ca09ec7bf436f86f60c4c1b74431a13e13a48b441f583ea0862216c76b1fc903c61a380f08013053400481c688570bfc83b4429a8621a8c16b44258e6248c40758d6488473d4c12b8ff088433ef41898fa2883f34141b39294883b107481c82912069107611a82db2065106e7de82db1f5510660c69842882b3fb41898ff085c7154c46387cb0e9a0b8caa843eb8ec206421e7c37d02520f3ca444189876606249609525126e12dc23643ab87560bec0718f7e87573e0c0819156862f0c5c7c182e522bd0c5e14882fb1f01094e7c582fb22e9086610e8f690432095c8694219843a3da418b9081268243641d590cf21960cbc17d810321a24334a1d94311fa2401c08c92a1217609b41a6825325da086424d8a54862f0c5c869821d1ed20b94a1a90ce862f087412b8f68843b087486782db21a60a4486883eb043a433c18b82910b26434218bc21d219e0b6c869827b219a21ac0b3829121a2115c7428e99092e104c18b80ce8827155481b4317862e4f8210ed3cb082643449e390d70bc617c486990bb0626069486690810c2a43542cf868b043a432a209c23527e6434a18bc4e1062d101e12e859687f3005c19a882287d71ab486d4047904213a402343e383ba03f21dfc7310e5e0efc35b427d945a003c635422584fa0d5c1124307a57e031217cc27104fa0b044ed827885bb09c4160960904f108561128215145a086a082c1052af204a2107c2dd058a0b6410783e3060d0af60a680c506ae0162106c13f041a0a8417c820505720af41f1c55106a305dcb00835087a73b6494a43cd8ce219d40f7859b0e4d0efe3608f66874b14fc269402d8aaa00b4a4a437ba2b209ec8b0436f85b6455205dc37306ce02ea191c23501c6456218fd10904f6441a18bc4e920020d3c8674103885a040a18ac5f902050c4e2158102811f023c08143118906040a184c48d02050c06214810285f710cc08142ed8a1a040a175c42302050b96210810285b7107c08142a5883a040a148c41b020509fe20c810284f7105408142638826040a12bc437020508d62188102816728b405940b18ebe02c2087c75f021d08762e8821c84471d7c176416187760582105c39526d107e6013845c823b047418f41f3a9e211c2046c3bb0119072e033849e80e71d7c0394197b04a11ba0b3c5b707c5058e1d18262821f0ed479640f99cb2222200cc1cd003103ae2db8f76805b14fc2aa8941095e60ac2f684d70f1e0044016403b82061124205843c804f00ec5f583751dfe3bf43b080270ab61c1c075810f0ae603e42ef86a30d02189413f40f980761d8407c410f80763bf42ad87070a4626ac75040eb80762fac1ba8eff1dfa1d842ad8707175214fc49584af27320f4a071c425020502be12b8d9080771c1c77b836f007602bc0138a011c1a122201dc1d101160e540138117007631f40df816507860e5440a9829039502be01d802714020c4424480e300760c44057972f06a60b62071c02702c902be0e8835b007631f40df81170f5602bc08782a680db0a041798e0705a100ee013803b01d606fc0b18ea303a201b41ec8293022e038c10b837b015d03ae3af80eb01f1058e0e8808a821f074401382a506a60b8418482dc81c701b40e883d900760a4c08b8027257e20540e5816480db2804062403b9402031401d80a9004e1c1c0718291021e01b41a9827c821f3834b97823881c700ec0e883d9004e038c0b1810f054a300416e410f821e1d7ca82416383a22ea470681bf145a0a9a071c1c504f600ec054802703a2156c383832700da0d4c07182a51752043e51681be81c7038c43f84ff2ef614149cb85230a6e063413f929d1de63b0a071c0a92ec609b421c84ad03e64c9a036d1511efa0eac8a2887f04da4b14081842d228500ee0e880271402))) (q (ReplayFast.packedGroup 6 0x493c0da81511c8e1ffc19d861b00d619043df8778812f045c0ef8145022e01cc45386e50d9e034c308872f08b610140b583b303da062404b416b81a6065ca3180c4828b051402781bf27ca071a0a2c0c500e205941dd811703be034c02c83bb075e045c06781bf06a65a5440a88b7249e204c3fe839105c21cf439f93e5036a06dc0f487eb0da61b54316815502a2030c0d78179028a1dfc2be82850dea05aa0d7c1550daa1b4c17083910fd60cec0d786f50f2101fe03f92b4841312dc2cb41cd895e03bc1a3951f2fba0734310938283fb45740818f8a809304b41b38ad6801b0944024800c83e7478c16d91f883a3478c13d91cc838b121cbf341958842095c08191c6830f0bec14880e31f31060e8eb82db23d5055e0ab8f3304ae387a0abc2fb046a388a0a1c187058904de85984eb23c904d652d824314bd048e3b48611092a03ee5fd83be818f481c0db40bb819a032c62e408f811e007c0dd805301fa11f402781c70176048c27680f3074606dc3de87c3249e488c3d4842d2cfe5a7c093980f06d6050c14d80891e0a0b8c3518059065e0baa05dc0cb01f9023e029808f137603f40dd847d03be013c05d836b2c5102ee4dd896f01e602ea047c13500a6009c0678551018e1d9409b81bb0222125423e8157072a060c65b80fb13da39fc0658089011e31745f0819504fd060e063813700a6009c067818313d21ef4911945d170e32520c1c47d1c79055e6508d772bc651f43e54137818e2e1c02980c7092a04d4563813702ae25cc559415780a62a2209bc0531512014c1cf8ab3154a009c067855113ce0d440bb945d152e297410587cb029e493ca4c8952826b0774063c05303760d14029847d01fa133c05dd20b038d02c60238027067901b619480d30609014e24d8499017a55e424d81c7026a04bc0368053016219dc1e940b1893204d403682ad10ce04dc05892a103060a3ca3c95310022031cb73406d825e04d4058818309361a7c355864b0c8a014c03694c7059e07ccb2682410022393405d401987160db415786b106f2181c00c40b188b2126c0e2849b009e0314058849b009e002424d959d00b102c60c1849b0299021e1c0839b0545014e24d8183093211f409a813700a6021c0a680b1094e01ba058c38b254202c417483a1051e031e174836d0d5217942478ed92b961d1474740b186ba0904a3c801107ea0a3a043c135010e04dc097849908b24a840e8405380a6126c0634053810e126c09b8135009e060c24c81fd08b204e40a6804f018a055c26f839d00a602c412f92af00225b9a058cf1b0559014e0298867055a1aa4355864b0c8a0f1c4364053851e1aa43568aef055a014c26e80b083fb021c09b812f026a126c027818309324a840e885f3027107461e9841f0d520742043c137026a126c0c1869f0d4a1a8c043838b06ba503c1578ddd051605340fe8ba6810f126409a869f055a219c0c1808725424f142f484590022285c3434183830604d434f8499055a219c09b86a3010e4a8413a4183826e060c24c861129460746433828e832b183443388590aee09da0c1c49b2542060c09b827528620b5c67581c4830704dc95086ad04e9044e08980e3062645aa089d157046a4562069c1d30012031204cc6110fce1ae43248099043d02c630386a30052517c299852509ad0066af0801880e70fbc063406d804e01cc06780fd00da0bb45b580d305b20fbca2e828d0f96279c92782d12a1e013c11c4073804e01cc05184990ebe02c420493d32e6a0822058c1370075028e089807301621d7c11186b50d7219cc05140b1822602c41eb80468163044c03981d90446060c08780b12faa0652058c75f016219cc3f34195804e01b4062835b041a083c12182bd2285060e3af86111fbe1adc5fd8b931da5043e08786230539044e0ec802700da1a24023816105e60a8c16882bb2f760a02073d2a104bd01ce02780270ebe04e41fe8183026a039c3be807281cf0e2c3af83711db2039c18d86450d52044a0c1c75f05ce0ffc1df81950e5501ce1ae836d071601cc00c8347124d039e1ae838b0ebe0dcc76c82a90c8a1aa418c8b7a810f1a8c09b828e80db009c0e981d107de157c1db8733008e1d7c75684051d2e395c431858103ee01b41ce8ab703060b34a5d811304e501b60e981d107de011c03681d303a20fbc06780fd008e3ab41a483bd102a493c245950f036e030404382ed0471021e1ec80e70ebe009c04382a481cf045c1f7864d01ce5aec156425184a24382073c0e708090f6608b8344875f009c1d743a190ce608a1ccc3a107310bae8a28f7d05d645221e2c4350fae24d20c8c5df0c2651ec45c81f703210ec6359830b037d0d9e18483111b990d6613d90f48603418410e42fda24646f40e5902e85a7455c13d915e858b10f48e142c3806a50dca1742a185423f1213fcf57203a09fc80f42a5a2d209ec8ae42a18206473213ed14304f64512131c5db07f1081e1038f9b05ca46ca10bd3831175081e7c1827f22bd06467198191273103467bb84d1003715fc068801b0f1d08164f2809e816736246f68c6f016637d20f3d0891ec6093c8494187830e098c1528fa2830f3eac18091b682c7580460541598b420e343744107a3ce0b6c8e940ffa34a3e54152919c81a316041f684408127024c8e182fb1f45024e07181031f6d) (q (ReplayFast.packedGroup 6 0x1c41384087800606fc0368087044a28b41e0408780da0d6c00181bf0f560be2037c04f01fa001c029806f050e0ed402680872d9e59f4013839d00da013c07e808d05460bcc15d81772129021e02780fd00de001c026805300da099c013808d05460bcc15d975112d101be0299479000e009c02780fd0272000c02780fd0e2611242008815060e075a029c003009e03f4029806f011604c457781a50c264fcc2f08505069a021a045c053009e02a407e406f80a6013c07e80a900dd021e46f8399067901ce00180470edd01be02c805300de001c01390f32596000c10c81bf00da0854043839d2b86059c0394087800606fc036821500a601bc003802721e64b2c53082f903ea454c3929151228a021c27381a306420a0a037c0532596000c10c81bf00da011c10a876f11b1014e0328059000606fc02780fd09be011c3b7806f00a609b4045813308fe0eb414f8417258a0ce4097814280a7011c00181bf00da08541098053243e086a045c04f01fa2594751813880cb01640368065027e001c02780fd004e04e40458713102a0f0c062408b809e022c07e8007004e04e400181bf00da01c40ba82dd065a09c419881bd0b91022e02780fd000e009c09c806d027e000c0df807102ea022c196827106620b042a885c881171c4c122966e810f454484a88df09d602c2032c05900da001c00181bf009e03f4013807100ca023415182f305761224a2e80bf0f9501c600181bf00da48fc45a922300e20f941514071800606fc036835b3051019602c8007009e03f402681c680a7000c0df806d009e086c11b822901be084a004c219001223aa01cd819003f0dec0818f808013093412c8f728007016400180090071000e001804f01fa014c4d680a28007000c013804f038203f2001c08700b2007c02780fd00065b7c09c401f809e03f40ec801f009e03f402980710706001c0438361012a19c41d6808b091e182c350806503d61cac17886dd0e8a5eb4251838d0e225ec2045c0d3009e03f402980710706001c04a801f0ace036c0438361075a0b1c04e8939000206044ee82cb02b24f640988810803f013c07e805300e20e0c00380950cba034c062809700da007c045808f1439025e344807b02c10256069804f01fa014c03883b12e6a031402780fd00e2014c1c180070762025c35a872305ea08ec1d68fcb012a3d3449c8689089a00ea04ac05300ca0384408809481a7013c07e805300e20e0c7518006812f013c07e80530d6a1c941d84071810e013c07e805300e2043c0ec800680e300e402780fd012e08f411d8071075a014c1f480ef01b63f2c1788939280a4a4404682c70b0e1a9c3954071812e08f41d68689009e03f4038807b068e0584178940480e35364315873f116a034c03681052dc201c2069d4d900da04a4b7082b8812f025c386867505e9025e1d680d7012e182c34d8fdc812f0eb406b80d3012d035e381974681a71974a6c862b010e01b40f785bf115e086c50e8212812f013c07e83ad010e014c35b82d524d60bd41bc836b0e3e4ebc199814c810f013c06980fc80e355e413c4059809e0dda01cc04f07ce03f2004c009000f001c00180c5010e0f0c37d82b5009e204c40a922303d2493c0ae87e50385000e001800780da022a001c6fb009e03f40018053018a021c0368071052638540b197df00b2204c40a922303d2493c0ae81b701e6001c060803903261f4c3ce814d01ae0d5c301914680e3013c07e800300a601c40549553029a025c45794612fc215fc2c086870761025e02780fd0006014c06292cb27e6086404b807302ce042c4674071809e03f40018053022e01c40a683ab259a234c17d8e44822f013c07e80d3000706fc23f80c5010e01b402c808b056a1bec0df804f00da28b40b197df02e605bc4098815244607a4927800302b9019630586070a7207bc609806481a702a4029861104c102f644580998022181204bc219115e21ac04b80e30c02451a04bd143049a441a043c06d010d023e0e3863f017901ce13e824d063d01c6a3c887f2aa60b1a036c451009f034c039804f028a01b4038808b00b2071ca6c83d5003e0a6cb274071828a01b43b580d300e60e9c0278117064e025c06583cb06d60c3c216980f2606510c04581450c2201b43b5804f00e2023c8ff809881a7074c036407380da01cc0e9808a80e70514036876b00e5025e02781c680e706ec08b8111099e409a027c04f00db031408b93bd09ca025c06981450d1201b4038839d077a205445b924f10261ff40a7811700e6059418e812b05de0f3c4f481b5036e543c39f873d0492391c0aa80c30b4e1b4c067861b02a21bd421c416589ca025c06981450d1201b4038839d077a205445b924f022e0594067973f0f0e073c37886ed066e27a4a87816b8e7e0f6c39e4165812e034c0a2806d00e20e741de811700e6205492789e9176a150c05e40d381a64a2a0a7c145022e01cc3bd814500da01c404b811700e60e741de8815249e059420286e113d206d40a784db07da02f20b2c097028a045c01380cf00da01c41ce83bd1026488c02c945d011501b60b2839507260e440368ead29b20a9a0b2c39b01a60df204bc097018a05143af928b01a60df4344921100e218441e1960b2b0e518c40988150b4e1b3c3fe81e9249e1cb40db86eb0192030c02c816502a3) (ReplayFast.packedGroup 6 0x2a403981a727e600da001c0a1014e069400194770f1e03bc0264003814e000c03981a502a200b60b392370e61000e05081e1022601240318ea3014e06940d3808701160254044809d012601ec000802d02a214140a3800302ce0fdca2092370dd620440128321018202dc06e812524c605640618c0b015e360c5598309020e060c34584c520e9030e75180870116025440a88b701862b5c07d863702b5030e40c87a91026487409380231e42030a092c751029500b600080a103c2029c0d281a70f1e00b4026411382720122054c0930092069404e819d029e1402024c0a7034e04ac054807300920426397947706dd0126054809500910356530906f215a44a426280c7860615e205ad1b705b6471a054c095015202d406a8ad6816b02a40d380a70256050405a80d51b9902a604a80a7034e04ac0a08689008e02a4563802701263a8c05081a5010e022c04480c7022635e4b9793e519e2310410189290bb20422089c24b01123a9c1e18813102a206492788b70f52049409380ad019204b41358112825b1cfc31990d1013a4f9439e873f2d964b3c367862d0faa0c843f78e3b164d031e04a8ac7010e022c6a78dd516d236047678a2d1a26319c063940b04060e2c15995ac821309bc227871f2bf103b65ef94e081bf027404b84af01be069c233882a8153024c221812d0c6a010405491ba81ab0274047807b034a14d2054c0a9016a090c2218041012604240768a75053203549658414821302a47518aa70126058c15681092e2d058e13582031532058c1a983e31569058e18991a0821302dc049816305562a641c48a11156902d6221804104960c4405a826b21a2455c1218109052611a43ec927309c20c32084c0a908860c440768aa8816b028405a844300820c4408493c502e904262218041062202d405091b904f64f148e840b58622110c0208093021202d4066841482130c4422180410152092c0bb90d102f204249508175030309ec8e8410988860c4c08491e9226240e407681cb05261a120bcd1bd237646e40ba92a105fa1a0c16f41778622110c02082650d660b5c487830b199e090c8ab417585b60c4c8d940c3968a030c5814173836613220a2c097028a055c009842e82df2b94a31414f813a51dc41540c395ca4842049c14f011618ac049816f02e603a4010c3a3013a5534010873f135e287406180c9116a360c9118e3b03d2054caa8861d070d05ce1d1958682df024c013808b0c5605bc6c54093829e009c0498087011618ac0b98b85169e5b0c4e38b692b0e0e3c5728875031e137c3a2823d1d3505ce0458087168a18ac1cb9586829f021c04580950c5603ee013873f11821e3455982272fbe2932049c093034a03ec35393f3029d03e65298ae717762eac07c8bae81f7023c39885bb01f505062578140812702740498175058e055c0bb8097095e00042358173118905debea94b9090e00041a54175813a1a9c06f80a51e3105ce04e8013090e13cc1aa416f872a561a049c17d0d4e024a0b2d03904ae3d620b1c0ed016e486a0b0c09d05910576169829101c645520acc159046a0b6c8ea4159a3b60a448f440038412000a091c123000505560c8800282a3610c001414f880e000a0a6c4190005051e2cb8002828b0e940014143884a000a0a0d047000504fe209800282770fac001402d805a000a09cce61000504ce81f800282633c9c001412f84ba000a095c23f000504a62498002823b07e4001411788c2000a087c185000503a6074800282173c3c001410590ae000a080ce33000503f6448800281df250400140e1936e000a06fc44b0005036e5c3800281af24ac00140d38276000a062cd65000502fec15800281634d5c00140a59da2000a051d30d000502762aa8002812f14fc001409583b6000a048c5570005023e3b48002811b1564001408b83ba000a043c1d50005020624a800280fb1d84001407b8ae6000a039c571000501c62b7800280df15b4001406d8ad6000a032c5690005018e2a0800280bf095c1898f7e80b3000c2aa844b0e46027a029c5dd0005013e1958255177d01362bf83f680931844250404786ce01245634035886e000a003d0a709d2467a001c035000606fc02780fd00ca016403980472e42001c026810108fd013601a8003037e01b410a831522f5001e02780fd0272000c1e4804f01fa01ec0268006806b00d402780fd03b2011c02980030791014e01a804f01fa076403980530bca000c118861300b707dc2da872a803f007c1bd9154806b013c07e81d900a6021c02d8233000e0ed4045806f1d5601b402f8f8d033e06b40a08147029201c494691691f16000c027906500a6454c1338219049606fc01a80632a6a0f1416187950102405403e918281030ed400186571c121d5c390915b275252e2038c0530c1e17943928723014a1b341c684ca80bf014c0438267009e0864003805b076a092c0378eab000606fc0388f8b22a6427c02f803501220b0c3ca918b202a01f48c18e090e421d5a03ec6330c6e4b3a038c08b00a601bc39192a100e1016e0458053010e099c125806f1d5617942fa804f01fa21fc94e805b010201f410c813905ee02343918071873201c4160408d800606fc027837f1f1645a48138443006a02443ca8797202a210c0fd811d084d022e0138006810f01bc0038027010e)))) (q (q (ReplayFast.packedGroup 6 0xa24523400d81160264011808f009600b404a800d0132008c09c80cf01c2012c0d283ed1c9a048c4a680ab2d7624ec03b83990246069c047812f02621b6c36780e11c9a12f404a8139019e02342a3806301fa1bac390841d010a1e1c4e481ef0d5e18ac0c58ae50e8222fc46087c50f1a06d41de82ff097e2cc2042c08d011e02545598a25070a07bc357862b2c56046c06585751715008e006806301fa02540568003010e033c042802316e2000c0258d89012a033c2a78ad719be331cb358d570166280cba286eb2f5a02aa042c063010e03f418480950046291c559854f2cd61a4c5528a89010a2aca056c1a5000602540cd80ce801b025402580411dca181443383f51a02025c2bf86e101fa037c0b480cf034e0694398808f008e43440068d1b24c6041c0ac868b23a213a485a40a98b9a17f49748016801b00344f140a59ec20c4c7b140898112095c0818f108113388c1898e1680eb02741024059a7a61ada002c00505ca0162002c005007e016417d91d280b3001401f8fa905223eba01fc005007e01cc17291e0807f01cc7e04005800a00fc07181031f5d00fe039800502063f02002c00522ee00fc03a800500b23b742f19735255e50d400897e7013604fa01fc005238a178ca1a90ab2e6a138401f92a1224e01d403180591dba0224040809b2706460405286130496098c35d91c90e4a472a052c5b925e6439c35d824f04c5026e04e83e1087654440fb80288113026c01f4075800a016401f8edd00ea4714044809b85f646ea044c09509421ab48e54075927e0274044812b002600443c780750afe0fc4164812880b33cfc78a85b70b4900fe0028f9f1f7216dc2f1803f04560fd201fc5b71c4e3b74b9a92af00220fdc09f845700b1001676e85f504ae3e7c7138095046a3ebc01f8fbf26ba3d74054806308ae029495091811ef2026c270809d000a14f473e84f30f6e3d92054c5c108a60fd40098011127e01d40b0403f846a3ebc7138edd007e4604053c785014a17b445d80890f1e004409540a580c6115c10b403f846a3ebc04a8e270bea3b7435d803f00c6115c9508f790136138404e80050a7a39f427980691ec9026e067946909d63d9201fce270bea3b744338f6f125a12f49508e7d007e3d7449f809d0113034445140798bbe16cc9b6810f254d01ae03582fb05ca4762035cfab05223eda034c6bb04c5017e1ff81008067017c8ac81031f0900be039809300f201cc019804f118a00bcbea84bd28e2219c03587230d4e1c940d8824b012a011c86881a9010e3e34193806923ae0b947d940698f124ae403486bb01fd00ce03c806b0b661c8c353806d00e201cc315800110d61c9432885910c4200cc29e8095008e033c14a81a30292265203cc07300f2022404cc0031fa9022600d817c80f301cc049973480d701cc01b8ee50069006e00d8099255d006e035893f000212bc04e809702ae14f400d83f51eee00440a2406b88160fc402083f30afe08ac1634067809e010c02780cf0e4606941cc404f830e081a022c067013500363c4842a80070114027800d0086069404a8003009205440b3804b034e3a8ca2092370bde430489690912256415412d83a8808b013c0068043034a0254001804902a2059c02581a7008a01aca20923706420b6c861913905fe131468a406b85b6415a027c00d0086069404a8003009205440b38ea30bde446416d911c801b069404a8003008601240a88167009e003414882db021646aa006c04f0086069404a8003009205440b3804b034e3a8c16d9441246e0c840069045211242e417f824d1a8d0036190822106560294126800d19ca4132027c043034a0254001804902a2059c02581a700d63a8ca209237064201e4027907121da477412683a880f3410c8579087216209546da406b812a000c02191450093012c9f840458006069475185ee8087000c0d281a7010e025427080431d4622ac024808920ce428488b8045066a51dc8cb404580d65f4c86e81e3027a01e405580451fce00bc9c687b50f721dd43f180ad205259d49c382b50152464a044c049012a010c03c8003015601140178ea311565f4c0d381a5010e13840538089217e42147e981e500d604f4195817b0f6a1ee43ba87e3015a402cb3a9387056a43a4054c5d7045d022604a808b010e069c0d280031d46010c02481412fa622ac05380270112096c12693f32249022617f97d301122ecc5e683210d9e05ba044c079015600bc17f81e3011213140b78a5715d60d7c0a98803100e40545eb8121266d029e820904920a60934052c32b177d01260218095034e069400197d31d4622ac03c80ab008a012405380a500e651dc39740a58626038c7518141012611d486880a520e9029e9f98042814b038c26182ff014a3f6c1009132814b093409a8be3178203341958fcc8093010c9f9831301c6069c270810b235641ac1ee9198808706940a384b50a66148c28281a70006021c0458095013a3a8c2f7836f0bc21f74021807b014a4d2435180270c161c844d480f10c524b2c725821d04fa0c0418f81e3049a03e2021c7230a0900de01b823502e900de01b829101c646d201bc1812371000e0d281a70092110c00180a900e600dc282824b009a09ac134872114c2074406a85ad06b236fc021983703fd013605a827b20e60d048ef40378006) (q (ReplayFast.packedGroup 6 0x2f7c9118837249e03dc07a94e1038606dc32f817101923d52021c095013a010c067966b1a624f94b618c431aee0116ba280091795010e0098d890026023404885210a56010c6f3822d102a0202021c095013a033cb3582b5013a004c0488d5701665cbc0bf403fac16373201dc073006306940034017ad3e37d2008cb3d01b62e12003c011000e042400893f30026025400380110086033c744806b04d2001c04a80110086033c74480130e420744035826b0496005a003c095002200340088007049611ec03b8031098e002443540318012219a003c01100de000c0678065034e019c22b8fd50062510472084bd0002427c27480071e5e41cc8978039018e478a018c0110006019c7ea845700de033c03281a70096000484f803127ba13a400b8f2f0072478a018c00109d23cbc87a907300720ea40f94017a13e0bb42748007225e13dc87a401184a6005c008841b0062065400080a6806338bc12b8f448023005c0ca8095213e011427580cf013a14149a5944107a2047c01f803108a648dc024801125424f1401d8fbd1ef612442cf80a88077095c87e8ff7227a16ac14b8060806301142758195006200ea022cfc704ae47ea01dc03b04ae3f147b88f5f1cc6045201dd1f921fa3fdc83d8297022900c64518049254200c412b913d00d247e2018cfc5011e3dea00bc01707f6111404a909f09d2033c0a881c4802f004c04a909f002e00c4222805500ae41cc87a8045019e04dc01d89e4808b427c28287dd00771c8412583a923c500c600b8011255d005e0298031020600ec04e84e1088a50c47ad80130bc6000484f80170b6a1c84309934b2a223a84125857b1f8e3e5c02285db05ee4cd405c8f5e802f040c01d8013088a138471785e3012a000484f82a109820c34424868309424a84031809b00123dec9c180171f8d014e84f91690c0a16dc05197e708c6115ca1d85f5002611f404a8001286250e4b9a811d013a027c257813f0b8e298438781ab1ca23b14430832b15ae19745568697147d00c6009809509421114a189031213e3e8c2f18f1d0002018c95097352252138404e809b270614f48e780090952005c19a82630fc21f8c35d840d24e6103cab1830d006205ca027c45700731b0c2e0853d059212ea016c03905b600b201cce2305ca3c92016c2571c35007e7da84e71f49002e06b80532fee2042004c009003e002c004800d062d002e0058009049600b42e296bb28824b342328463071601cc0278059007200d202cc00311b5013e0098117055d00e6009815500ea2e6402f8c04805b002400fc05d003d002e02e80590012002c02785b70026092c30985e5005a28c2005c059012a002412580830112025c0678ea3031a002c01c409780b2020c270804c8113092c009808313ca141402640838026092c2db80830c250166004805d006900ce0098d888013025412580092fa600ca004c049001201640018033809200240194059a5423f5445d9469012a033c02c808909d60c4c12b8fa080134a84125973527e6178c04e80970b72002204bc0e10c25012612580492e6a027404b4049849601240734099856e45ca04bc0e125d9012604a8048811f13ac034405d80ba11f4047800d0645017604780950006033c02e8fd5012e458427481a52135025e0018fd505b601cc8b4405d812a000c067808f22d60b6c8af834f034a45cc275805c811f025404784e121e606941cc87230861011e04a8013008d023e00180ce803b3b0400e94de8113079c2758fbb2276093c87d4081afbe089c5c2406b8bc21ce2033c0130941006e0be801b058d0136039819500775cd42224037826602c403385e32e6a50d404d4019812a033a00ac08b1565004e0478037009a0204035860500260254205808700220434433801510d603ac00c86110352067c531803b253e0222047c037009a02040358605002602540438011021a219c354943b055a21ac00c9735011e369c80f408f85ca02ec7a7406b809a006401b97350d5a0a92026c019011e013439788bb00690166052825703cd0136047803701021cc4026804b2959013600c8fd5011e069c02640378032023c02c800d00d600dc1a7872e80d70164006801921e6057202cc08f00320164b9a806a8113182c3038611011e572c1a183cd03e10166047801900b20b1a042c0851fde0b947a9408585f60a447a840838bca0022020c083111500b614882fb1f1e3dd41268f6c803302740478041012e12bc001802d0032135414780890db61b8439789a90e1654740e686b0805b04e404e860b013e1c840944019811e04e4020802d10ce006415f878e805b0274008888508b60fd200cc0410006021c00c8139004e3a8c04a815101a605340168247205a28dc0748a64808304e40428041081600d409c892d010b000c04781fc8077002452e4019811e006400181a1010a50d401d8097095e035c39084d8807704e401d40858e5e104401a402d811e18443978411051e219c13b4019800606a40478019114e18449ae8032803304e40168085003100b60d4809d011e04e404b934b02864d7439081948033022c04381a9013a0f840478139004e3a8c04a84850066016c1d5803b0d46181c04792af11560c9468197b7085200b41dc8018805b563c0048369005a3f22042c0932faa1aa4019402d8332293a011cac715ae) (ReplayFast.packedGroup 5 0x2540118095002a0094043806b14e50096015811d00260094015873300c603f4013807d022e00c4016805b0086043c02f85df274200a421d8445001e5104bfb84bb25e20ac2016c00f00c60dbc398802d009d00c6015807d0061017e5cc805e808701f402d864700ca017a012c00f012a01b4034809f00561ccc03180fd00fa041409d8e570eb21cac03280610bbe04441ba859b039210ec73582c9008612cc072802501420132036c069005601f4397406980d21c84015806301fa047401d4069812a00ac036847d00ea01bc2fa872303ee036c01383ff021e2b4c5cc865d012a0054108800702da01dc043806880ef004c04a8ad728a6525c3e74075805622ec20880c5000e0fb4329406f80da00ee01d803480db00ac029c06301f900ae0438053002a01b4009809515ae291c0748ad32cd600aa029c053012a3492029c095010e291c0098095002a014c036806f15ae154c3498a8900ea01cc9268ea3000e2974552816d08b901d6009800f012a01b456b80530aa600543498a8900de2f7c79086eb1b322a946e18075251e00243de81b914b901d604a828701260d8ca0588110012037452e8d41004901be00a8013012a0e5c4988ad680a702540438a47012a01b45688095002a2b4c0378053012a59ac00a8aa5075a0ba4201406f812a0d92036c09515b1014e009809500a501ae009809515ae28b45234069812a291a00ac0950029019e0098bf2803b13c400e405f80fa017a032c69b00f10186009815480bb004c5b84059802631ba02bc0131aad01560098cc68097022c6bb40498026283a021c06308f1003e045800e807b004c6fa400f812a003c0468a47001e02345a2809500860274067854700920e5c11387872c16204c40a881b0de21bb490e874b0cbe0254007809d019e02342a385210a5600f4116880d09562daa024c091011a003c5b94043811a004c5b8800f812a010c048800f02be027400980cf011a012423b94932446204c910808101b1012604a804b0086003c04e80cf0a8e1484295964519420124bef8cc1045a2052025c0950086024400780130095014e70280ec80973814a7088cb0f1a014a021c095001e010c046809102be151c4e49228808702446c5400f8122010c0098df50122010c6c580950086024456c8095013a024402180cf2fbe204c40a9223249e5174007950f18e1003e149800e8087025402588130086014ebef8ab28097025404e80cf008659ac1d1854724464874a4981c329c23c84079816d00962a92021c3a30a8e010cbef88132446070c0b6806d000d012e32e86eb00da497c9468e88809312ac1d197df2c16204c40a922b11a2))) (q (ReplayFast.packedGroup 4 0x1c0048001001e006c00a8003034a069c006801906de4a341a7803106260cfa007c00f000600347ea836e801f01f4038803502ae05f400780130e5a007420884cd0351004e299935d087e00aa007c17d02ae00540078025004e10ec016842302ca005c75885e9002500c68c890a9237241b489184eb115a470438f91be8023001c008917500c6011a003c073000e06940189435086500c6039803b08221cba007c00f115100b604a807e8057003c01c4029812a00da00ac3090029009e007845e804b003c2354023801e140a009c0130cf9005e08c80148023003c03d4009804200540098009002e2c2c9088013072e0e440084017872a005490880588013004c00a805d072a00fc00a805d001201cc00381a5002e009c06d804d00461194af340178026001c0b688dd002d0026012806301fa00f400a855319be110c149804900aa288c01480572e8a002403340299406174c6e186ef02d500960098015072a00fa010c08b0066022c5a28095002a4f94b61804b004a59146508c430042033cb3580451a61008600a85530746000c07480211b0618acb978cf30f62002439e8bcb0d9e2b02012c025004e362a012c0152d86012c01280531b150096039800728d2069422284651b16036c00a95e70047025495d40158116025455980870026) (q (ReplayFast.packedGroup 2 0x26049802301de07140ce40058012001c00880010e46005400c8099000e00040d28041062d000e00880010e46001c0048015000a000c0d290f3052a0062002c0210012001c00880010e461c9401780050756005443385b7081603ac8688051017e340471b8019017a007c0428635002e582459340018022) (ReplayFast.packedGroup 0 0x21c003801100021c8c00180050126002401494350015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38571 : (runProg 6 (evenMask 217) (s38571,get4 s38571 0) p38571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h62 h64 h76 h80 h88 h92 h100 h103 h108 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38571 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3581,Z7054,(R u1 Z3 1)⟩,⟨Z908,(R (R Z4622 u39 39) u103 103),Z908,Z908⟩,⟨(R Z1787 u39 39),Z5404,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2652 u60 60),Z5856,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z128 65),Z3814,(R (R Z7308 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R u29 Z1056 29),Z4814,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2042,Z5499,Z2042,Z2042⟩,⟨(R Z2836 u103 103),Z6256,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4028,(R Z7563 u64 64),(R Z323 u39 39)⟩,⟨Z1322,Z5213,Z1322,Z1322⟩,⟨(R Z2237 u108 108),(R Z5610 u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3028 124),(R Z6524 u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4391 u39 39) u103 103),(R (R Z7680 u24 24) u88 88),(R u76 Z541 76)⟩,⟨(R u93 Z1497 93),Z5303,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),Z5724,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3326,(R (R Z6820 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R (R Z7110 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z936,Z4669,Z936,Z936⟩,⟨(R u44 Z1827 44),(R Z5433 u100 100),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2713 113),Z6000,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3847,(R Z7343 u92 92),(R u76 Z175 76)⟩,⟨Z1128,(R Z4839 u100 100),Z1128,Z1128⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R Z5534 u39 39) u103 103),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z2871,Z6366,Z2871,Z2871⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4227,(R (R Z7587 u64 64) u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1357 u92 92),Z5234,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2313 109),Z5633,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3080 124),Z6570,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4449,(R Z7706 u92 92),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1568 29),Z5333,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),(R Z5754 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3382,Z6846,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,Z7178,(R u1 Z44 1)⟩,⟨Z983,Z4773,Z983,Z983⟩,⟨(R Z1920 u103 103),Z5455,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2757,(R Z6098 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z247,Z3879,Z7492,Z247⟩,⟨(R Z1170 u24 24),(R Z4862 u100 100),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z2150 44),(R (R Z5559 u39 39) u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2921 113),Z6442,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4276 u100 100),(R Z7631 u64 64),(R u65 Z434 65)⟩,⟨Z1402,(R Z5258 u100 100),Z1402,Z1402⟩,⟨(R u109 Z2357 109),(R Z5666 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),Z6660,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4519,Z7746,(R (R Z746 u13 13) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z5356,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2556 113),(R Z5779 u100 100),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3454,(R Z6877 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R Z7235 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R Z1010 u24 24),Z4794,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1961,Z5475,Z1961,Z1961⟩,⟨Z2792,(R Z6192 u92 92),Z2792,Z2792⟩⟩,⟨⟨Z286,Z3998,(R Z7519 u92 92),Z286⟩,⟨(R u29 Z1255 29),Z4894,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z5589,Z2189,Z2189⟩,⟨(R u124 Z2986 124),(R (R Z6478 u24 24) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z495,Z4333,(R (R Z7654 u24 24) u88 88),Z495⟩,⟨(R u29 Z1474 29),Z5278,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2433 u103 103),Z5692,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u124 Z3296 124),Z6769,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z830,(R Z4564 u100 100),(R Z7790 u64 64),Z830⟩,⟨Z1723,(R (R Z5382 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2603 113),Z5813,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3503,(R (R Z6973 u24 24) u88 88),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3589,(R Z7084 u92 92),(R u1 Z10 1)⟩,⟨Z923,(R (R Z4629 u39 39) u103 103),Z923,Z923⟩,⟨(R (R Z1812 u100 100) u103 103),Z5414,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u124 Z2663 124),Z5964,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z141,Z3821,Z7314,Z141⟩,⟨(R u93 Z1076 93),(R (R Z4818 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2047,(R (R Z5513 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2840,Z6272,Z2840,Z2840⟩⟩,⟨⟨Z343,Z4035,(R (R Z7569 u24 24) u88 88),Z343⟩,⟨(R Z1330 u30 30),Z5217,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2241,(R Z5616 u100 100),Z2241,Z2241⟩,⟨(R u124 Z3032 124),Z6534,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u76 Z545 76),Z4401,(R (R Z7685 u24 24) u88 88),(R u76 Z545 76)⟩,⟨(R u93 Z1528 93),Z5315,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),(R (R Z5728 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3335,(R (R Z6827 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R Z7118 u92 92),(R u65 Z31 65)⟩,⟨Z955,Z4690,Z955,Z955⟩,⟨Z1831,Z5438,Z1831,Z1831⟩,⟨Z2731,Z6016,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z184 76),Z3855,Z7354,(R u76 Z184 76)⟩,⟨(R Z1142 u88 88),Z4843,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2083,(R Z5542 u100 100),Z2083,Z2083⟩,⟨Z2878,(R Z6398 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z380,Z4236,(R Z7596 u64 64),Z380⟩,⟨Z1362,(R (R Z5239 u39 39) u103 103),Z1362,Z1362⟩,⟨(R u109 Z2317 109),Z5639,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6584,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4474 u100 100),(R Z7720 u92 92),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1582 93),Z5340,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z5761 u39 39) u100 100) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3395,Z6851,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,Z7205,(R u65 Z64 65)⟩,⟨Z988,Z4777,Z988,Z988⟩,⟨Z1936,Z5459,Z1936,Z1936⟩,⟨Z2772,(R (R Z6122 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u14 Z258 14),Z3885,(R Z7500 u64 64),(R u14 Z258 14)⟩,⟨Z1186,Z4869,Z1186,Z1186⟩,⟨(R Z2161 u46 46),(R (R Z5565 u39 39) u103 103),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u113 Z2934 113),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4293,(R (R (R Z7637 u24 24) u88 88) u92 92),(R u65 Z447 65)⟩,⟨(R Z1408 u92 92),Z5262,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2383 45),(R (R Z5672 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6688 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4524 u39 39) u103 103),Z7760,(R u80 Z757 80)⟩,⟨(R u80 Z1648 80),(R Z5363 u100 100),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2575,(R (R Z5790 u39 39) u103 103),Z2575,Z2575⟩,⟨Z3460,(R (R Z6889 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R Z7240 u92 92),(R u1 Z101 1)⟩,⟨Z1025,Z4800,Z1025,Z1025⟩,⟨Z1966,(R (R Z5481 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2805,Z6216,Z2805,Z2805⟩⟩,⟨⟨(R Z295 u78 78),(R Z4009 u100 100),Z7527,(R Z295 u78 78)⟩,⟨(R u93 Z1281 93),Z5196,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2198 44),Z5593,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2997 u126 126),(R (R Z6486 u24 24) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z505,(R (R Z4338 u39 39) u103 103),(R (R (R Z7659 u24 24) u64 64) u88 88),Z505⟩,⟨(R u93 Z1485 93),Z5284,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2470 80),Z5704,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u124 Z3307 124),(R (R Z6794 u24 24) u88 88),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4572 u100 100),Z7804,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,Z5386,Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3517,(R Z6989 u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z7094 u64 64),(R u65 Z19 65)⟩,⟨Z927,(R (R Z4646 u39 39) u103 103),Z927,Z927⟩,⟨(R Z1817 u103 103),(R Z5421 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2672 124),(R (R Z5982 u24 24) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z162 u12 12),Z3826,Z7323,(R Z162 u12 12)⟩,⟨Z1091,Z4827,Z1091,Z1091⟩,⟨(R Z2052 u39 39),(R Z5522 u100 100),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2852,Z6286,Z2852,Z2852⟩⟩,⟨⟨(R Z350 u103 103),Z4197,(R (R Z7575 u24 24) u88 88),(R Z350 u103 103)⟩,⟨Z1343,Z5224,Z1343,Z1343⟩,⟨(R u44 Z2253 44),Z5621,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3037,Z6546,Z3037,Z3037⟩⟩,⟨⟨Z550,Z4422,(R Z7689 u92 92),Z550⟩,⟨(R u29 Z1554 29),Z5320,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z5734,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3347,(R Z6831 u92 92),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R Z7136 u64 64),(R u1 Z36 1)⟩,⟨Z967,Z4708,Z967,Z967⟩,⟨(R u44 Z1835 44),(R Z5444 u100 100),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u62 Z2743 62),(R Z6028 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u1 Z206 1),Z3866,Z7367,(R u1 Z206 1)⟩,⟨Z1146,Z4850,Z1146,Z1146⟩,⟨(R u109 Z2115 109),(R Z5546 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2888 u88 88),(R Z6406 u92 92),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u80 Z390 80),Z4257,Z7606,(R u80 Z390 80)⟩,⟨Z1374,Z5246,Z1374,Z1374⟩,⟨(R u109 Z2321 109),(R (R Z5655 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6600 u64 64),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4487,(R (R Z7731 u64 64) u92 92),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u93 Z1592 93),(R (R Z5344 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2532 49),(R (R (R Z5767 u39 39) u100 100) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3417,Z6859,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R Z7216 u92 92),(R u65 Z68 65)⟩,⟨Z993,Z4785,Z993,Z993⟩,⟨(R Z1945 u46 46),(R (R (R Z5465 u39 39) u100 100) u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2781 u126 126),(R Z6166 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z3942 u39 39) u103 103),(R (R Z7504 u24 24) u88 88),(R u14 Z264 14)⟩,⟨Z1193,(R (R Z4876 u39 39) u103 103),Z1193,Z1193⟩,⟨Z2180,Z5571,Z2180,Z2180⟩,⟨(R u62 Z2952 62),(R (R Z6458 u24 24) u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u14 Z465 14),Z4313,(R (R (R Z7641 u24 24) u88 88) u92 92),(R u14 Z465 14)⟩,⟨Z1412,(R Z5268 u100 100),Z1412,Z1412⟩,⟨(R u45 Z2395 45),(R (R Z5680 u39 39) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3244,Z6722,Z3244,Z3244⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4531,Z7770,(R u80 (R u76 Z808 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5369,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z5796,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3465,(R (R Z6947 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z113,Z3774,Z7259,Z113⟩,⟨(R Z1038 u88 88),Z4804,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1971,(R (R Z5487 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2817,Z6240,Z2817,Z2817⟩⟩,⟨⟨(R Z299 u78 78),Z4015,Z7536,(R Z299 u78 78)⟩,⟨(R u93 Z1293 93),(R (R Z5200 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2229,Z5599,Z2229,Z2229⟩,⟨Z3016,(R Z6494 u92 92),Z3016,Z3016⟩⟩,⟨⟨Z525,Z4349,(R (R Z7664 u24 24) u88 88),Z525⟩,⟨(R u93 Z1489 93),(R (R Z5288 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2481 80),(R Z5711 u100 100),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3317,(R Z6805 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4593,(R Z7811 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1759 u100 100),(R (R Z5392 u39 39) u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2617 113),(R (R Z5828 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3527,Z7010,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,Z7103,(R u65 Z23 65)⟩,⟨Z931,Z4652,Z931,Z931⟩,⟨Z1822,Z5425,Z1822,Z1822⟩,⟨(R u49 Z2687 49),Z5992,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3832,(R (R Z7335 u24 24) u88 88),(R Z166 u12 12)⟩,⟨(R (R Z1116 u24 24) u30 30),Z4831,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2072,Z5526,Z2072,Z2072⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6354 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z354,(R (R Z4222 u39 39) u103 103),(R Z7579 u92 92),Z354⟩,⟨Z1353,Z5228,Z1353,Z1353⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R Z5627 u39 39) u103 103),(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨Z3043,Z6560,Z3043,Z3043⟩⟩,⟨⟨Z556,(R (R Z4438 u39 39) u103 103),(R (R Z7696 u64 64) u92 92),Z556⟩,⟨(R u29 Z1564 29),Z5327,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z5742,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3357,Z6839,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,Z7146,(R u1 Z40 1)⟩,⟨Z971,Z4769,Z971,Z971⟩,⟨(R Z1894 u39 39),Z5449,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2750,(R (R Z6056 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z3875,Z7385,(R u65 Z227 65)⟩,⟨Z1161,Z4858,Z1161,Z1161⟩,⟨(R u109 Z2128 109),Z5552,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2892 u88 88),Z6416,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z402 u88 88),Z4263,Z7620,(R Z402 u88 88)⟩,⟨Z1382,Z5252,Z1382,Z1382⟩,⟨(R u109 Z2325 109),Z5662,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z6622,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4496,Z7742,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨Z1604,Z5348,Z1604,Z1604⟩,⟨(R u113 Z2552 113),(R Z5773 u100 100),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3428,Z6869,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z87,Z3756,(R (R (R Z7227 u24 24) u88 88) u92 92),Z87⟩,⟨Z1003,(R Z4789 u100 100),Z1003,Z1003⟩,⟨Z1953,(R Z5469 u100 100),Z1953,Z1953⟩,⟨(R Z2785 u126 126),Z6184,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z276,Z3986,(R (R Z7510 u24 24) u88 88),Z276⟩,⟨(R Z1198 u88 88),(R (R Z4882 u39 39) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2185 u108 108),Z5577,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2970 u60 60),(R (R Z6470 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4325,(R (R Z7646 u24 24) u88 88),(R u14 Z478 14)⟩,⟨Z1424,(R Z5272 u100 100),Z1424,Z1424⟩,⟨(R u109 Z2412 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3260,Z6740,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R (R Z4557 u39 39) u100 100) u103 103),(R Z7775 u64 64),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5376 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),Z5803,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3493,(R (R Z6959 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R Z7271 u64 64),(R u65 Z118 65)⟩,⟨Z1042,Z4808,Z1042,Z1042⟩,⟨Z1975,Z5493,Z1975,Z1975⟩,⟨Z2828,(R (R Z6248 u24 24) u88 88),Z2828,Z2828⟩⟩,⟨⟨Z306,Z4022,Z7554,Z306⟩,⟨Z1311,Z5207,Z1311,Z1311⟩,⟨Z2233,Z5604,Z2233,Z2233⟩,⟨(R Z3022 u60 60),(R Z6502 u92 92),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z532,Z4373,(R (R Z7674 u24 24) u88 88),Z532⟩,⟨(R u93 Z1493 93),Z5297,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2494 49),Z5718,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3321,Z6813,Z3321,Z3321⟩⟩,⟨⟨Z898,Z4604,(R Z7841 u64 64),Z898⟩,⟨Z1763,Z5398,Z1763,Z1763⟩,⟨Z2647,Z5839,Z2647,Z2647⟩,⟨Z3559,(R Z7035 u64 64),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3582,(R (R Z7056 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z920,(R (R Z4623 u39 39) u103 103),Z920,Z920⟩,⟨(R Z1788 u39 39),Z5407,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2653 u60 60),Z5859,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z129 65),Z3817,(R Z7309 u92 92),(R u65 Z129 65)⟩,⟨(R u29 Z1057 29),Z4815,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2043,Z5502,Z2043,Z2043⟩,⟨(R Z2837 u103 103),Z6258,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z329,Z4030,(R Z7565 u64 64),Z329⟩,⟨Z1323,(R (R Z5214 u39 39) u103 103),Z1323,Z1323⟩,⟨(R Z2238 u108 108),(R Z5611 u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3029 124),(R Z6526 u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u76 Z542 76),Z4393,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u76 Z542 76)⟩,⟨(R u93 Z1498 93),Z5306,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),(R (R Z5725 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,(R (R Z6821 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R (R Z7112 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z941,Z4672,Z941,Z941⟩,⟨Z1828,Z5434,Z1828,Z1828⟩,⟨(R u113 Z2714 113),Z6006,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3848,(R Z7344 u92 92),(R u76 Z178 76)⟩,⟨Z1138,Z4840,Z1138,Z1138⟩,⟨(R Z2080 u103 103),Z5536,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2872,Z6368,Z2872,Z2872⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4228,Z7589,(R (R Z377 u16 16) u24 24)⟩,⟨Z1358,Z5235,Z1358,Z1358⟩,⟨(R u109 Z2314 109),Z5634,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3083 124),Z6572,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4450,(R Z7709 u92 92),(R u76 Z593 76)⟩,⟨(R u29 Z1569 29),Z5334,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),(R Z5755 u100 100),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3385,(R Z6847 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,Z7179,(R u1 Z45 1)⟩,⟨Z984,(R Z4774 u100 100),Z984,Z984⟩,⟨Z1924,(R (R Z5456 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2763,(R Z6100 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u14 Z249 14),Z3880,Z7495,(R u14 Z249 14)⟩,⟨(R Z1171 u24 24),(R Z4864 u100 100),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z2151 44),(R (R Z5560 u39 39) u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2927 113),Z6444,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4282 u39 39) u103 103),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u65 Z440 65)⟩,⟨Z1403,Z5259,Z1403,Z1403⟩,⟨(R u109 Z2360 109),(R Z5667 u100 100),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,Z6664,Z3211,Z3211⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4521 u39 39) u103 103),(R Z7747 u64 64),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z5358,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2557 113),(R Z5782 u100 100),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3455,(R Z6880 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R Z7236 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z1011 u24 24),Z4795,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1962,Z5476,Z1962,Z1962⟩,⟨Z2794,Z6196,Z2794,Z2794⟩⟩,⟨⟨Z289,Z4002,(R (R Z7521 u64 64) u92 92),Z289⟩,⟨(R u29 Z1260 29),Z4900,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u44 Z2192 44),(R (R Z5590 u39 39) u103 103),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z2987 124),(R (R Z6480 u24 24) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u76 Z499 76),Z4334,(R (R Z7655 u24 24) u88 88),(R u76 Z499 76)⟩,⟨(R u29 Z1477 29),Z5279,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,Z5693,Z2435,Z2435⟩,⟨(R u124 Z3297 124),Z6773,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4565 u100 100),(R Z7795 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,Z5383,Z1733,Z1733⟩,⟨(R u113 Z2604 113),(R (R Z5817 u39 39) u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3505,(R (R Z6974 u24 24) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,Z7085,(R u1 Z11 1)⟩,⟨Z924,(R (R Z4631 u39 39) u103 103),Z924,Z924⟩,⟨(R (R Z1813 u100 100) u103 103),Z5418,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u124 Z2665 124),Z5968,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z147,Z3823,Z7315,Z147⟩,⟨(R u93 Z1077 93),Z4819,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2048,Z5516,Z2048,Z2048⟩,⟨Z2841,Z6276,Z2841,Z2841⟩⟩,⟨⟨Z347,Z4046,(R (R Z7570 u24 24) u88 88),Z347⟩,⟨(R Z1332 u30 30),Z5218,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u44 Z2243 44),(R (R Z5617 u39 39) u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3033 124),Z6536,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4402,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u76 Z546 76)⟩,⟨(R u93 Z1531 93),Z5316,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),(R (R Z5731 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,(R (R (R Z6828 u24 24) u64 64) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7126 u92 92),(R u65 Z32 65)⟩,⟨Z959,Z4694,Z959,Z959⟩,⟨(R u44 Z1832 44),Z5439,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2734,Z6020,Z2734,Z2734⟩⟩,⟨⟨(R Z190 u100 100),Z3856,Z7357,(R Z190 u100 100)⟩,⟨(R Z1143 u88 88),Z4845,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),(R (R (R Z5543 u39 39) u100 100) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2880,(R Z6400 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u80 Z381 80),Z4240,Z7599,(R u80 Z381 80)⟩,⟨Z1368,Z5241,Z1368,Z1368⟩,⟨(R u109 Z2318 109),Z5646,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z6592,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4476 u100 100),(R (R Z7722 u64 64) u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1583 93),Z5341,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z5762 u39 39) u100 100) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3397,(R Z6855 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,Z7206,(R u65 Z65 65)⟩,⟨Z989,Z4780,Z989,Z989⟩,⟨Z1937,Z5460,Z1937,Z1937⟩,⟨Z2773,(R (R Z6124 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u14 Z261 14),Z3886,(R (R (R Z7501 u24 24) u88 88) u92 92),(R u14 Z261 14)⟩,⟨Z1187,Z4871,Z1187,Z1187⟩,⟨Z2170,Z5566,Z2170,Z2170⟩,⟨(R u113 Z2939 113),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4294,(R (R (R Z7638 u24 24) u88 88) u92 92),(R u65 Z452 65)⟩,⟨(R Z1409 u92 92),Z5263,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2385 45),Z5673,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6700 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4525,(R Z7762 u64 64),(R u80 Z758 80)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5365 u39 39) u103 103),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2576 49),(R (R Z5791 u39 39) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3462,Z6909,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,(R (R Z7247 u64 64) u92 92),(R u1 Z102 1)⟩,⟨Z1031,Z4801,Z1031,Z1031⟩,⟨Z1967,(R (R Z5482 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2809,Z6224,Z2809,Z2809⟩⟩,⟨⟨Z296,(R Z4010 u100 100),(R Z7530 u64 64),Z296⟩,⟨(R u93 Z1286 93),Z5197,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2199 44),Z5594,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2999,(R (R Z6488 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z510 u78 78),Z4341,(R (R Z7661 u24 24) u88 88),(R Z510 u78 78)⟩,⟨(R u93 Z1486 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2471 80),(R Z5708 u100 100),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u124 Z3308 124),Z6796,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4573 u100 100),Z7805,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,Z5389,Z1737,Z1737⟩,⟨(R u113 Z2614 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3521,(R (R Z6991 u64 64) u92 92),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R (R Z7095 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z928,(R (R Z4647 u39 39) u103 103),Z928,Z928⟩,⟨Z1819,Z5422,Z1819,Z1819⟩,⟨(R Z2677 u100 100),(R (R Z5984 u24 24) u88 88),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨(R Z163 u12 12),Z3827,Z7326,(R Z163 u12 12)⟩,⟨Z1095,(R Z4828 u100 100),Z1095,Z1095⟩,⟨(R Z2053 u39 39),Z5523,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6288,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z351 u103 103),Z4202,(R (R Z7576 u24 24) u88 88),(R Z351 u103 103)⟩,⟨Z1350,(R Z5225 u100 100),Z1350,Z1350⟩,⟨(R (R u44 Z2263 44) u60 60),Z5624,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3038,Z6548,Z3038,Z3038⟩⟩,⟨⟨Z551,Z4426,(R Z7693 u92 92),Z551⟩,⟨(R u29 Z1555 29),Z5321,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z5737,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3351,(R Z6836 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z7137,(R u1 Z37 1)⟩,⟨Z968,Z4718,Z968,Z968⟩,⟨(R u44 Z1836 44),Z5445,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u62 Z2745 62),Z6036,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u1 Z207 1),Z3868,(R Z7369 u64 64),(R u1 Z207 1)⟩,⟨(R Z1147 u88 88),(R (R Z4851 u39 39) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5547 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2889 u88 88),Z6410,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z392,Z4258,Z7607,Z392⟩,⟨Z1376,(R Z5248 u100 100),Z1376,Z1376⟩,⟨(R u109 Z2322 109),Z5656,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6606,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4488,Z7733,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1593 93),Z5345,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),(R Z5768 u100 100),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3422,Z6860,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,Z7217,(R u65 Z69 65)⟩,⟨Z997,Z4786,Z997,Z997⟩,⟨(R Z1946 u46 46),(R Z5466 u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2782 u126 126),(R Z6168 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u14 Z265 14),Z3947,(R (R Z7506 u24 24) u88 88),(R u14 Z265 14)⟩,⟨(R Z1195 u88 88),(R (R Z4877 u39 39) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2182,Z5572,Z2182,Z2182⟩,⟨(R u62 Z2953 62),(R (R Z6460 u24 24) u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u14 Z466 14),Z4314,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u14 Z466 14)⟩,⟨Z1414,(R (R (R Z5269 u39 39) u100 100) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2398 45),(R (R Z5681 u39 39) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3246,Z6723,Z3246,Z3246⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4536,Z7771,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5373 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z5797,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3467,Z6949,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R Z7264 u64 64),(R u65 Z115 65)⟩,⟨(R Z1039 u92 92),(R (R Z4805 u39 39) u103 103),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1972,Z5488,Z1972,Z1972⟩,⟨Z2818,Z6242,Z2818,Z2818⟩⟩,⟨⟨Z300,(R (R Z4017 u39 39) u103 103),Z7537,Z300⟩,⟨(R u93 Z1299 93),Z5202,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2230,(R (R Z5600 u39 39) u103 103),Z2230,Z2230⟩,⟨Z3018,(R Z6496 u92 92),Z3018,Z3018⟩⟩,⟨⟨Z529,Z4350,(R (R Z7665 u24 24) u88 88),Z529⟩,⟨(R u93 Z1490 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2482 u108 108),(R Z5713 u100 100),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3318,(R (R Z6806 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z883,Z4597,(R Z7814 u64 64),Z883⟩,⟨(R Z1760 u100 100),(R (R Z5393 u39 39) u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2626,(R (R Z5831 u39 39) u103 103),Z2626,Z2626⟩,⟨Z3528,Z7013,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R (R (R Z7107 u24 24) u88 88) u92 92),(R u65 Z24 65)⟩,⟨Z932,Z4654,Z932,Z932⟩,⟨(R u44 Z1823 44),Z5426,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2688 49),Z5994,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3842,(R (R Z7337 u24 24) u88 88),(R Z167 u12 12)⟩,⟨(R (R Z1117 u24 24) u30 30),Z4834,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2076,Z5527,Z2076,Z2076⟩,⟨Z2867,(R (R Z6356 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z357,(R (R Z4223 u39 39) u103 103),(R Z7580 u92 92),Z357⟩,⟨(R Z1354 u92 92),Z5229,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R Z5628 u39 39) u103 103),(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨Z3044,Z6564,Z3044,Z3044⟩⟩,⟨⟨Z557,(R (R Z4439 u39 39) u103 103),(R Z7702 u92 92),Z557⟩,⟨(R u29 Z1565 29),(R Z5330 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z5746,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3359,Z6840,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R Z7151 u64 64),(R u1 Z41 1)⟩,⟨Z979,Z4770,Z979,Z979⟩,⟨(R u109 Z1905 109),Z5450,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2751 62),(R Z6058 u92 92),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R (R Z7489 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1164,(R Z4859 u100 100),Z1164,Z1164⟩,⟨Z2133,Z5553,Z2133,Z2133⟩,⟨(R u49 Z2895 49),Z6418,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z406,Z4266,Z7621,Z406⟩,⟨Z1383,Z5253,Z1383,Z1383⟩,⟨(R u109 Z2326 109),(R Z5663 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z6626 u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z724,Z4498,Z7743,Z724⟩,⟨Z1606,Z5351,Z1606,Z1606⟩,⟨(R u113 Z2553 113),(R Z5774 u100 100),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3430,Z6872,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R (R Z7229 u24 24) u88 88),Z88⟩,⟨Z1004,Z4790,Z1004,Z1004⟩,⟨Z1954,(R Z5472 u100 100),Z1954,Z1954⟩,⟨(R Z2786 u126 126),(R (R Z6186 u24 24) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z277,Z3989,(R (R (R Z7511 u24 24) u64 64) u88 88),Z277⟩,⟨(R Z1199 u88 88),Z4885,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2186 u108 108),Z5580,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2975 124),(R (R Z6472 u24 24) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4326,(R (R Z7649 u24 24) u88 88),(R Z483 u12 12)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5273 u100 100),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2420 109),Z5687,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3261,(R Z6747 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R (R Z4560 u39 39) u100 100) u103 103),Z7783,(R u80 (R u76 Z821 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5377 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),Z5806,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3495,Z6963,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R Z7282 u64 64),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),Z4809,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1976,Z5494,Z1976,Z1976⟩,⟨Z2831,(R Z6250 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z308,Z4023,Z7555,Z308⟩,⟨Z1316,Z5208,Z1316,Z1316⟩,⟨Z2234,Z5607,Z2234,Z2234⟩,⟨(R Z3023 u60 60),(R Z6512 u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4381 u100 100),(R (R (R Z7677 u24 24) u64 64) u88 88),(R Z536 u12 12)⟩,⟨(R u93 Z1494 93),Z5298,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2496 49),Z5719,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3323,(R Z6817 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z904,Z4605,(R Z7842 u64 64),Z904⟩,⟨Z1765,Z5399,Z1765,Z1765⟩,⟨(R Z2649 u60 60),Z5842,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3566,Z7039,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,Z7082,(R u1 Z5 1)⟩,⟨Z921,(R (R Z4625 u39 39) u103 103),Z921,Z921⟩,⟨Z1789,Z5408,Z1789,Z1789⟩,⟨(R Z2654 u60 60),Z5865,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),Z3818,Z7310,(R u65 Z130 65)⟩,⟨Z1065,(R Z4816 u100 100),Z1065,Z1065⟩,⟨Z2044,Z5505,Z2044,Z2044⟩,⟨(R Z2838 u103 103),Z6260,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z332,Z4032,(R (R (R Z7567 u24 24) u88 88) u92 92),Z332⟩,⟨Z1327,Z5215,Z1327,Z1327⟩,⟨(R Z2239 u108 108),(R Z5612 u100 100),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3030 124),(R Z6528 u92 92),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u76 Z543 76),Z4395,(R (R Z7682 u24 24) u88 88),(R u76 Z543 76)⟩,⟨(R u93 Z1499 93),Z5309,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),(R (R Z5726 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,(R (R Z6823 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R (R Z7116 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z953,Z4676,Z953,Z953⟩,⟨(R u44 Z1829 44),(R (R Z5435 u39 39) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2719 113),Z6008,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z179,Z3850,(R Z7351 u92 92),Z179⟩,⟨Z1139,(R (R Z4841 u39 39) u103 103),Z1139,Z1139⟩,⟨(R (R Z2081 u100 100) u103 103),Z5537,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2874,Z6392,Z2874,Z2874⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4233,Z7591,(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1359 u92 92),(R Z5237 u100 100),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2315 109),Z5637,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3089 124),Z6578,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4466,(R Z7710 u92 92),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1580 93),Z5335,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),(R Z5756 u100 100),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3390,Z6848,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,Z7182,(R u65 Z62 65)⟩,⟨Z985,Z4775,Z985,Z985⟩,⟨Z1927,Z5457,Z1927,Z1927⟩,⟨Z2764,Z6106,Z2764,Z2764⟩⟩,⟨⟨(R u14 Z255 14),Z3881,Z7496,(R u14 Z255 14)⟩,⟨(R Z1172 u24 24),(R Z4867 u100 100),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2152 44),(R (R Z5561 u39 39) u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2928 113),(R Z6446 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4288,(R (R (R Z7634 u24 24) u88 88) u92 92),(R u65 Z441 65)⟩,⟨Z1406,(R (R Z5260 u39 39) u103 103),Z1406,Z1406⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z5668 u100 100),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6670 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4522 u39 39) u103 103),Z7754,(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z5359,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),(R Z5785 u100 100),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3456,(R Z6882 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R (R (R Z7237 u24 24) u64 64) u88 88),(R u1 Z99 1)⟩,⟨Z1018,Z4798,Z1018,Z1018⟩,⟨Z1963,Z5477,Z1963,Z1963⟩,⟨Z2796,Z6200,Z2796,Z2796⟩⟩,⟨⟨Z292,Z4004,Z7522,Z292⟩,⟨(R u29 Z1261 29),Z5194,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 Z2193 44),Z5591,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u124 Z2988 124),(R (R Z6482 u24 24) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u76 Z500 76),Z4335,(R (R Z7656 u24 24) u88 88),(R u76 Z500 76)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),Z5280,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5698,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3298,Z6774,Z3298,Z3298⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4567 u100 100),(R Z7796 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,Z5384,Z1734,Z1734⟩,⟨(R u113 Z2605 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3506,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,Z7086,(R u1 Z14 1)⟩,⟨Z925,(R (R Z4632 u39 39) u103 103),Z925,Z925⟩,⟨(R (R Z1814 u100 100) u103 103),Z5419,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2667,Z5976,Z2667,Z2667⟩⟩,⟨⟨Z148,Z3824,(R Z7319 u64 64),Z148⟩,⟨(R u93 Z1082 93),Z4822,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2049,Z5520,Z2049,Z2049⟩,⟨Z2843,Z6278,Z2843,Z2843⟩⟩,⟨⟨(R Z348 u103 103),Z4048,(R (R Z7572 u24 24) u88 88),(R Z348 u103 103)⟩,⟨Z1341,Z5221,Z1341,Z1341⟩,⟨(R u44 Z2244 44),Z5619,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3034 124),Z6538,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4404,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u76 Z547 76)⟩,⟨(R (R Z1552 u78 78) u126 126),(R Z5317 u100 100),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u113 Z2513 113),Z5732,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,(R Z6829 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R (R Z7127 u64 64) u92 92),(R u65 Z34 65)⟩,⟨Z960,Z4696,Z960,Z960⟩,⟨(R u44 Z1833 44),Z5442,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u62 Z2736 62),Z6024,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u1 Z195 1),Z3857,(R Z7361 u64 64),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),Z4848,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2096 45),(R Z5544 u100 100),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2883,(R (R Z6402 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨Z386,Z4250,Z7602,Z386⟩,⟨Z1369,Z5242,Z1369,Z1369⟩,⟨(R u109 Z2319 109),Z5649,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6596,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4483 u39 39) u103 103),(R Z7724 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R Z5342 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z5763 u39 39) u100 100) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3412,Z6857,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,Z7209,(R u65 Z66 65)⟩,⟨Z991,Z4783,Z991,Z991⟩,⟨Z1940,Z5463,Z1940,Z1940⟩,⟨Z2776,(R Z6126 u92 92),Z2776,Z2776⟩⟩,⟨⟨(R u14 Z262 14),Z3915,(R (R Z7502 u24 24) u88 88),(R u14 Z262 14)⟩,⟨Z1190,Z4872,Z1190,Z1190⟩,⟨Z2171,Z5567,Z2171,Z2171⟩,⟨Z2942,(R (R Z6454 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z455,Z4296,(R (R (R Z7639 u24 24) u88 88) u92 92),Z455⟩,⟨(R Z1410 u92 92),Z5264,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2386 45),Z5675,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3237 u61 61),(R Z6708 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u80 Z759 80),Z4527,(R Z7767 u64 64),(R u80 Z759 80)⟩,⟨Z1659,Z5366,Z1659,Z1659⟩,⟨(R u49 Z2577 49),(R (R Z5792 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3463,Z6924,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3771,Z7249,(R u1 Z103 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4802,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1968,(R (R Z5483 u39 39) u103 103),Z1968,Z1968⟩,⟨(R Z2810 u39 39),Z6228,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4012 u100 100),Z7533,(R Z297 u78 78)⟩,⟨(R u93 Z1287 93),(R Z5198 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,Z5597,Z2205,Z2205⟩,⟨Z3011,(R (R (R Z6490 u24 24) u64 64) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z512,Z4342,(R (R Z7662 u24 24) u88 88),Z512⟩,⟨(R u93 Z1487 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2476 80),(R (R (R Z5709 u39 39) u100 100) u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u124 Z3309 124),Z6797,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4588 u100 100),Z7806,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R (R Z5390 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2615 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3524,Z6993,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7098,(R u65 Z21 65)⟩,⟨Z929,Z4649,Z929,Z929⟩,⟨(R u44 Z1820 44),(R (R Z5423 u39 39) u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2681,(R Z5988 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z164,Z3829,(R (R (R Z7332 u24 24) u88 88) u92 92),Z164⟩,⟨Z1105,Z4829,Z1105,Z1105⟩,⟨Z2070,(R (R Z5524 u39 39) u103 103),Z2070,Z2070⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6292 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4206,(R (R (R Z7577 u24 24) u64 64) u88 88),(R Z352 u103 103)⟩,⟨Z1351,Z5226,Z1351,Z1351⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R Z5625 u39 39) u103 103),(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨Z3041,Z6552,Z3041,Z3041⟩⟩,⟨⟨Z554,(R Z4430 u100 100),(R Z7694 u92 92),Z554⟩,⟨(R u29 Z1556 29),Z5322,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z5738,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3352,(R Z6837 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z7139,(R u1 Z38 1)⟩,⟨Z969,Z4720,Z969,Z969⟩,⟨Z1837,(R (R Z5446 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u62 Z2748 62),Z6046,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,Z7371,(R u65 Z221 65)⟩,⟨Z1148,Z4852,Z1148,Z1148⟩,⟨(R u109 Z2121 109),(R Z5550 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2890 u88 88),Z6412,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u80 Z394 80),Z4261,(R Z7611 u64 64),(R u80 Z394 80)⟩,⟨Z1380,Z5249,Z1380,Z1380⟩,⟨(R u109 Z2323 109),Z5658,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6608,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4493,Z7735,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1594 93),Z5346,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),(R Z5769 u100 100),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3424,Z6861,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z7218,(R u65 Z70 65)⟩,⟨Z998,Z4787,Z998,Z998⟩,⟨(R Z1948 u46 46),(R Z5467 u100 100),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2783,Z6180,Z2783,Z2783⟩⟩,⟨⟨(R u14 Z267 14),Z3982,(R (R Z7507 u24 24) u88 88),(R u14 Z267 14)⟩,⟨(R Z1196 u88 88),(R (R Z4878 u39 39) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2183 u108 108),Z5573,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 Z2964 62),(R (R Z6462 u24 24) u88 88),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u14 Z476 14),Z4318,(R (R Z7643 u24 24) u88 88),(R u14 Z476 14)⟩,⟨Z1415,(R Z5270 u100 100),Z1415,Z1415⟩,⟨(R u109 Z2409 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3258,(R Z6730 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4555 u100 100),Z7772,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5374 u39 39) u100 100) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z5801,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3488,Z6950,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,Z7266,(R u65 Z116 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4806,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1973,Z5489,Z1973,Z1973⟩,⟨Z2820,Z6244,Z2820,Z2820⟩⟩,⟨⟨Z302,(R (R Z4019 u39 39) u103 103),(R Z7538 u64 64),Z302⟩,⟨Z1304,Z5203,Z1304,Z1304⟩,⟨Z2231,Z5601,Z2231,Z2231⟩,⟨Z3019,(R Z6498 u92 92),Z3019,Z3019⟩⟩,⟨⟨Z530,Z4352,(R (R (R Z7666 u24 24) u64 64) u88 88),Z530⟩,⟨(R u93 Z1491 93),Z5293,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),(R Z5716 u100 100),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3319,Z6809,Z3319,Z3319⟩⟩,⟨⟨Z894,Z4599,(R Z7816 u64 64),Z894⟩,⟨(R Z1761 u100 100),(R (R Z5396 u39 39) u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2628,(R (R Z5834 u39 39) u103 103),Z2628,Z2628⟩,⟨Z3531,(R Z7015 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R (R Z7108 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z933,Z4656,Z933,Z933⟩,⟨Z1825,Z5427,Z1825,Z1825⟩,⟨(R u49 Z2693 49),Z5996,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3843,(R (R Z7341 u24 24) u88 88),(R u76 Z172 76)⟩,⟨(R (R Z1119 u24 24) u30 30),Z4837,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5528,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2868,(R Z6360 u92 92),Z2868,Z2868⟩⟩,⟨⟨Z360,(R (R Z4224 u39 39) u103 103),(R Z7582 u92 92),Z360⟩,⟨(R Z1355 u92 92),Z5230,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2303 45),(R (R Z5631 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3051,(R Z6566 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z558,Z4444,(R Z7703 u92 92),Z558⟩,⟨(R u29 Z1566 29),Z5331,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z5749,Z2522,Z2522⟩,⟨Z3372,Z6842,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R Z7162 u64 64),(R u1 Z42 1)⟩,⟨Z980,Z4771,Z980,Z980⟩,⟨(R u109 Z1906 109),Z5453,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2752 62),Z6080,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u65 Z233 65),Z3877,(R Z7490 u92 92),(R u65 Z233 65)⟩,⟨Z1167,(R (R (R Z4860 u39 39) u100 100) u103 103),Z1167,Z1167⟩,⟨Z2136,Z5554,Z2136,Z2136⟩,⟨(R u49 Z2908 49),Z6428,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4270,(R Z7622 u64 64),(R u1 Z408 1)⟩,⟨Z1386,Z5254,Z1386,Z1386⟩,⟨(R u109 Z2328 109),(R (R (R Z5664 u39 39) u100 100) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R Z6628 u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z742,Z4500,Z7744,Z742⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),(R Z5353 u100 100),(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2554 113),(R Z5775 u100 100),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3451,(R Z6873 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R (R Z7230 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z1005,(R (R Z4791 u39 39) u103 103),Z1005,Z1005⟩,⟨Z1956,(R (R Z5473 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2787,(R (R Z6188 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z283,Z3990,(R Z7512 u92 92),Z283⟩,⟨Z1200,Z4888,Z1200,Z1200⟩,⟨Z2187,Z5583,Z2187,Z2187⟩,⟨(R u124 Z2976 124),(R (R Z6474 u24 24) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4330 u100 100),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u76 Z488 76)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5276 u100 100),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2421 109),Z5688,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3263,Z6759,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4562 u100 100),Z7784,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5378 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),Z5807,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3496,(R Z6970 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R Z7291 u64 64),(R u65 Z126 65)⟩,⟨(R u29 Z1050 29),Z4812,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2030,Z5495,Z2030,Z2030⟩,⟨(R Z2834 u103 103),(R Z6252 u92 92),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z314,Z4024,(R Z7556 u64 64),Z314⟩,⟨Z1317,Z5210,Z1317,Z1317⟩,⟨Z2235,(R Z5608 u100 100),Z2235,Z2235⟩,⟨(R Z3024 u60 60),(R Z6516 u92 92),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z538,(R Z4382 u100 100),(R (R Z7678 u24 24) u88 88),Z538⟩,⟨(R u93 Z1495 93),Z5299,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),Z5720,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3324,(R (R (R Z6818 u24 24) u88 88) u92 92),Z3324,Z3324⟩⟩,⟨⟨Z906,Z4618,(R Z7847 u64 64),Z906⟩,⟨Z1785,Z5402,Z1785,Z1785⟩,⟨(R Z2650 u60 60),Z5849,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3572,Z7040,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3586,(R (R Z7083 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z922,(R (R Z4627 u39 39) u103 103),Z922,Z922⟩,⟨Z1811,Z5411,Z1811,Z1811⟩,⟨(R u124 Z2659 124),Z5956,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z139,Z3820,Z7311,Z139⟩,⟨(R u93 Z1070 93),Z4817,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2045,Z5509,Z2045,Z2045⟩,⟨(R Z2839 u103 103),Z6262,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z340,Z4034,(R (R Z7568 u24 24) u88 88),Z340⟩,⟨(R Z1328 u30 30),Z5216,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R Z2240 u108 108),(R Z5613 u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3031 124),(R (R Z6532 u64 64) u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u76 Z544 76),Z4396,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u76 Z544 76)⟩,⟨(R u93 Z1527 93),Z5314,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),(R (R Z5727 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3331,(R (R Z6826 u24 24) u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R (R (R Z7117 u24 24) u64 64) u88 88),(R u65 Z30 65)⟩,⟨Z954,Z4680,Z954,Z954⟩,⟨Z1830,Z5436,Z1830,Z1830⟩,⟨(R u113 Z2720 113),Z6012,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3854,(R (R Z7352 u64 64) u92 92),(R u76 Z181 76)⟩,⟨Z1140,Z4842,Z1140,Z1140⟩,⟨(R Z2082 u100 100),Z5541,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2877,Z6396,Z2877,Z2877⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4235,Z7592,(R (R Z379 u16 16) u24 24)⟩,⟨Z1360,Z5238,Z1360,Z1360⟩,⟨(R u109 Z2316 109),Z5638,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6580,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4470,(R (R Z7711 u64 64) u92 92),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1581 93),Z5339,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),(R Z5757 u100 100),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3393,Z6850,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R (R Z7203 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z986,(R (R Z4776 u39 39) u103 103),Z986,Z986⟩,⟨Z1934,Z5458,Z1934,Z1934⟩,⟨Z2770,Z6118,Z2770,Z2770⟩⟩,⟨⟨(R u14 Z256 14),Z3882,Z7498,(R u14 Z256 14)⟩,⟨(R Z1173 u24 24),(R (R Z4868 u39 39) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2156,(R (R Z5562 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u113 Z2933 113),(R Z6448 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4292,(R (R (R Z7635 u24 24) u88 88) u92 92),(R u65 Z446 65)⟩,⟨(R Z1407 u92 92),Z5261,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2382,(R Z5671 u100 100),Z2382,Z2382⟩,⟨(R (R Z3233 u61 61) u64 64),Z6680,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4523 u39 39) u103 103),(R Z7758 u64 64),(R u80 Z755 80)⟩,⟨(R u80 Z1642 80),Z5362,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2574,(R (R Z5789 u39 39) u103 103),Z2574,Z2574⟩,⟨Z3458,(R Z6883 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R Z7238 u92 92),(R u1 Z100 1)⟩,⟨Z1019,Z4799,Z1019,Z1019⟩,⟨Z1965,Z5480,Z1965,Z1965⟩,⟨Z2802,Z6212,Z2802,Z2802⟩⟩,⟨⟨(R Z294 u78 78),Z4006,Z7526,(R Z294 u78 78)⟩,⟨Z1278,Z5195,Z1278,Z1278⟩,⟨(R u44 Z2197 44),Z5592,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2992,(R (R Z6484 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z501 76),Z4336,(R (R Z7658 u24 24) u88 88),(R u76 Z501 76)⟩,⟨(R u93 Z1484 93),Z5281,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2469,Z5701,Z2469,Z2469⟩,⟨Z3299,(R Z6778 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4568 u100 100),Z7803,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,Z5385,Z1735,Z1735⟩,⟨(R u113 Z2612 113),(R (R Z5819 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3512,(R Z6982 u92 92),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7089,(R u1 Z18 1)⟩,⟨Z926,(R (R Z4633 u39 39) u103 103),Z926,Z926⟩,⟨(R Z1815 u100 100),Z5420,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 Z2669 124),Z5980,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z160,Z3825,(R (R Z7320 u24 24) u88 88),Z160⟩,⟨(R u93 Z1083 93),Z4825,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2050,Z5521,Z2050,Z2050⟩,⟨Z2846,Z6284,Z2846,Z2846⟩⟩,⟨⟨(R Z349 u103 103),Z4190,(R (R Z7574 u24 24) u88 88),(R Z349 u103 103)⟩,⟨Z1342,Z5223,Z1342,Z1342⟩,⟨(R u44 Z2247 44),Z5620,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3035 124),Z6540,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4418,(R Z7688 u92 92),(R u76 Z548 76)⟩,⟨Z1553,Z5318,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z5733,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3341,(R Z6830 u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z7129,Z35⟩,⟨Z962,Z4705,Z962,Z962⟩,⟨Z1834,Z5443,Z1834,Z1834⟩,⟨(R u62 Z2742 62),(R Z6026 u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,Z7364,(R u1 Z200 1)⟩,⟨(R Z1145 u88 88),(R Z4849 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5545 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2887,(R (R Z6404 u24 24) u88 88),Z2887,Z2887⟩⟩,⟨⟨(R u80 Z388 80),Z4254,(R Z7604 u64 64),(R u80 Z388 80)⟩,⟨Z1370,Z5243,Z1370,Z1370⟩,⟨(R u109 Z2320 109),(R Z5653 u100 100),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6598 u64 64),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4486,(R (R Z7726 u64 64) u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z5343,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z5764 u39 39) u100 100) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3413,Z6858,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3730,(R (R Z7215 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z992,Z4784,Z992,Z992⟩,⟨Z1943,(R Z5464 u100 100),Z1943,Z1943⟩,⟨Z2779,Z6148,Z2779,Z2779⟩⟩,⟨⟨Z263,Z3923,(R (R Z7503 u24 24) u88 88),Z263⟩,⟨Z1191,Z4875,Z1191,Z1191⟩,⟨Z2179,Z5568,Z2179,Z2179⟩,⟨Z2946,(R (R Z6456 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z459,Z4310,(R (R (R Z7640 u24 24) u88 88) u92 92),Z459⟩,⟨(R Z1411 u92 92),Z5267,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2394 45),Z5679,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3242,(R (R Z6719 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨Z776,Z4528,(R Z7768 u64 64),Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5368,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z5795 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3464,(R Z6931 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R Z7256 u64 64),(R u1 Z104 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4803 u100 100),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1969,(R (R Z5484 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2815,(R Z6232 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z298 u78 78),Z4013,Z7534,(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),Z5199,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,(R Z5598 u100 100),Z2209,Z2209⟩,⟨Z3012,(R (R (R Z6492 u24 24) u64 64) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z524,Z4344,(R (R Z7663 u24 24) u88 88),Z524⟩,⟨(R u93 Z1488 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2477 80),(R Z5710 u100 100),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3314 u126 126),Z6801,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4589 u39 39) u103 103),(R Z7807 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,(R (R Z5391 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2616 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3525,Z7001,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z7101,(R u65 Z22 65)⟩,⟨Z930,Z4650,Z930,Z930⟩,⟨Z1821,Z5424,Z1821,Z1821⟩,⟨(R u49 Z2682 49),Z5990,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3830,(R (R Z7334 u24 24) u88 88),(R Z165 u12 12)⟩,⟨Z1114,(R (R Z4830 u39 39) u103 103),Z1114,Z1114⟩,⟨Z2071,Z5525,Z2071,Z2071⟩,⟨(R (R Z2865 u24 24) u64 64),Z6350,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z353,Z4219,(R Z7578 u92 92),Z353⟩,⟨Z1352,(R (R Z5227 u39 39) u103 103),Z1352,Z1352⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R Z5626 u39 39) u103 103),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨Z3042,Z6556,Z3042,Z3042⟩⟩,⟨⟨Z555,Z4434,(R Z7695 u92 92),Z555⟩,⟨(R u29 Z1557 29),Z5326,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),Z5739,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3353,(R (R Z6838 u64 64) u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7141,(R u1 Z39 1)⟩,⟨Z970,Z4768,Z970,Z970⟩,⟨(R u44 Z1838 44),Z5447,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u62 Z2749 62),(R (R Z6054 u24 24) u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R Z7376 u64 64),(R u65 Z226 65)⟩,⟨Z1160,Z4855,Z1160,Z1160⟩,⟨(R u109 Z2122 109),(R (R Z5551 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2891 u88 88),Z6414,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u80 Z397 80),Z4262,Z7618,(R u80 Z397 80)⟩,⟨Z1381,(R (R Z5250 u39 39) u103 103),Z1381,Z1381⟩,⟨(R u109 Z2324 109),Z5659,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6618,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4494,(R Z7740 u64 64),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1595 93),Z5347,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2551 113),(R Z5770 u100 100),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3427,(R Z6862 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,Z7221,(R u65 Z71 65)⟩,⟨Z999,Z4788,Z999,Z999⟩,⟨Z1951,(R Z5468 u100 100),Z1951,Z1951⟩,⟨(R Z2784 u126 126),Z6182,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z270,Z3984,(R (R Z7508 u24 24) u88 88),Z270⟩,⟨(R Z1197 u88 88),(R (R Z4879 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2184 u108 108),Z5576,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u62 Z2965 62),(R (R Z6464 u24 24) u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u14 Z477 14),Z4322,(R (R Z7644 u24 24) u88 88),(R u14 Z477 14)⟩,⟨Z1418,(R Z5271 u100 100),Z1418,Z1418⟩,⟨(R u109 Z2411 109),(R (R Z5683 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3259,(R (R Z6736 u24 24) u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u80 Z812 80),(R Z4556 u100 100),Z7773,(R u80 Z812 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5375 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),Z5802,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3489,(R Z6958 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,Z7269,(R u65 Z117 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4807,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1974,Z5490,Z1974,Z1974⟩,⟨Z2822,(R (R Z6246 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨Z305,Z4021,Z7552,Z305⟩,⟨Z1307,Z5204,Z1307,Z1307⟩,⟨Z2232,Z5603,Z2232,Z2232⟩,⟨(R Z3020 u60 60),(R Z6500 u92 92),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z531,Z4366,(R (R Z7673 u24 24) u88 88),Z531⟩,⟨(R u93 Z1492 93),Z5294,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2492 49),(R (R Z5717 u39 39) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3320,Z6810,Z3320,Z3320⟩⟩,⟨⟨Z897,Z4602,(R Z7817 u64 64),Z897⟩,⟨(R Z1762 u100 100),Z5397,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2644,Z5838,Z2644,Z2644⟩,⟨Z3536,(R Z7026 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R (R Z7109 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z934,Z4659,Z934,Z934⟩,⟨(R u44 Z1826 44),Z5430,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2708 113),Z5998,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z173,Z3845,(R (R (R Z7342 u24 24) u64 64) u88 88),Z173⟩,⟨Z1127,Z4838,Z1127,Z1127⟩,⟨(R (R Z2078 u100 100) u103 103),Z5531,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2869,Z6364,Z2869,Z2869⟩⟩,⟨⟨Z366,Z4226,(R Z7585 u92 92),Z366⟩,⟨(R Z1356 u92 92),Z5231,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z5632,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨(R u124 Z3079 124),(R Z6568 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z564,Z4446,(R (R Z7704 u64 64) u92 92),Z564⟩,⟨(R u29 Z1567 29),(R (R Z5332 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z5753 u39 39) u100 100) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3375,Z6843,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,Z7174,(R u1 Z43 1)⟩,⟨Z981,Z4772,Z981,Z981⟩,⟨(R u109 Z1917 109),(R Z5454 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2754 62),Z6092,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z244,Z3878,Z7491,Z244⟩,⟨(R Z1169 u24 24),(R Z4861 u100 100),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z2139 44),Z5558,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2913 49),Z6440,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4274 u100 100),(R Z7626 u64 64),(R u1 Z414 1)⟩,⟨Z1400,Z5257,Z1400,Z1400⟩,⟨(R u109 Z2356 109),(R Z5665 u100 100),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),Z6656,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4510,Z7745,(R (R Z745 u13 13) u16 16)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R Z5355 u39 39) u103 103),(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2555 113),(R Z5778 u100 100),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3452,Z6875,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R (R Z7232 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1009,Z4792,Z1009,Z1009⟩,⟨Z1957,Z5474,Z1957,Z1957⟩,⟨Z2789,(R Z6190 u92 92),Z2789,Z2789⟩⟩,⟨⟨Z285,Z3994,(R Z7513 u92 92),Z285⟩,⟨Z1254,Z4890,Z1254,Z1254⟩,⟨(R Z2188 u108 108),(R Z5588 u100 100),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2982,(R (R Z6476 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z489 76),(R Z4332 u100 100),(R (R Z7652 u24 24) u88 88),(R u76 Z489 76)⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z5277 u39 39) u103 103),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2424 109),Z5689,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 Z3295 124),(R Z6763 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z4563 u100 100),(R Z7786 u64 64),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1712,(R Z5381 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z5810,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,(R (R (R Z6971 u24 24) u88 88) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,Z7307,(R u65 Z127 65)⟩,⟨(R u29 Z1051 29),Z4813,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2041,Z5498,Z2041,Z2041⟩,⟨Z2835,Z6254,Z2835,Z2835⟩⟩,⟨⟨Z317,Z4027,(R Z7560 u64 64),Z317⟩,⟨Z1321,Z5211,Z1321,Z1321⟩,⟨(R Z2236 u108 108),(R (R (R Z5609 u39 39) u100 100) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3026 124),(R Z6520 u92 92),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u76 Z539 76),Z4387,(R (R Z7679 u24 24) u88 88),(R u76 Z539 76)⟩,⟨(R u93 Z1496 93),Z5302,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),Z5721,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,(R (R Z6819 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z907,(R (R Z4621 u39 39) u103 103),Z907,Z907⟩,⟨(R Z1786 u39 39),Z5403,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2651,Z5853,Z2651,Z2651⟩,⟨Z3575,Z7044,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38571 ok38571)
