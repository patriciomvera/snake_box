import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s43139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 130853024677926) (lf 57349)) (node (lf 48929945346057) (lf 963857187447791646) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515673) (lf 7896026217641687826484) (lf 1515673) (lf 1515673)) (node (lf 14564384921) (lf 140748628738075) (lf 14564384921) (lf 14564384921))) (node (node (lf 11208417415) (lf 3227973) (lf 7231871364596804927524) (lf 11208417415)) (node (lf 1466531) (lf 1008918477656555596) (lf 1466531) (lf 1466531)) (node (lf 125907571875973) (lf 137997836943368) (lf 125907571875973) (lf 125907571875973)) (node (lf 942181) (lf 140754334302278) (lf 942181) (lf 942181))) (node (node (lf 25839664226315) (lf 3309941) (lf 25839664226315) (lf 25839664226315)) (node (lf 61026184060971) (lf 6715317487938654404632) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162635) (lf 1130537656418992142) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449960523) (lf 91268860657676) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161207443) (lf 783709901133471768) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573477) (lf 7527091322972686172188) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206733) (lf 16845930564) (lf 15101206733) (lf 15101206733)) (node (lf 7986667575) (lf 108861583835156) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335431) (lf 3473695) (lf 108863999754296) (lf 1335431)) (node (lf 119307280507017) (lf 1008901980485435427) (lf 119307280507017) (lf 119307280507017)) (node (lf 1400987) (lf 7527172402059630149686) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 1130534360165761072) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370119) (lf 3490125) (lf 828752498369429540) (lf 110511187370119)) (node (lf 88859811120685952352403462) (lf 5829873768000938803216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909063) (lf 792718755963994124) (lf 15503909063) (lf 15503909063)) (node (lf 1990891) (lf 1130538760896692312) (lf 1990891) (lf 1990891))) (node (node (lf 96217938927759) (lf 3539325) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 7084333434206809341976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793800333) (lf 1130512368053829652) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 7305649320498383061004) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321931657349) (lf 918823944382414872) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 7379481342685233922078) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443449541) (lf 16846274670) (lf 16443449541) (lf 16443449541)) (node (lf 17248985273) (lf 101165136543766) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 2483200005) (lf 3457325) (lf 118760544075846) (lf 2483200005)) (node (lf 1269907) (lf 1008913530995081268) (lf 1269907) (lf 1269907)) (node (lf 175926222979120) (lf 2056219) (lf 175926222979120) (lf 175926222979120)) (node (lf 14832738461) (lf 1130537659237564472) (lf 14832738461) (lf 14832738461))) (node (node (lf 9597722763) (lf 3318163) (lf 6789194543922755797030) (lf 9597722763)) (node (lf 12416491657) (lf 8264852992934283558928) (lf 12416491657) (lf 12416491657)) (node (lf 44535120437257) (lf 1130534357749841932) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 1153003977105915912) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898505) (lf 878285499884830736) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879702673) (lf 7379562404179991855128) (lf 11879702673) (lf 11879702673)) (node (lf 16040681671) (lf 1130493676490096662) (lf 16040681671) (lf 16040681671)) (node (lf 17248919729) (lf 108861181181966) (lf 17248919729) (lf 17248919729))) (node (node (lf 47832447000599) (lf 819744752848519196) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 7896071241543333707806) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 1130511269615927332) (lf 65426915254343) (lf 65426915254343)) (node (lf 25636552798) (lf 9002749780780306956310) (lf 25636552798) (lf 25636552798)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 134154915053656) (lf 1543577607)) (node (lf 1288081172555055126) (lf 963875884313002048) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 614467) (lf 16845438984) (lf 614467) (lf 614467)) (node (lf 193520556818512) (lf 1107993270875504708) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 5167620109) (lf 3228009) (lf 140749300367408) (lf 5167620109)) (node (lf 7315267627) (lf 7527091316375616405520) (lf 7315267627) (lf 7315267627)) (node (lf 114912455598217) (lf 1130500273023090702) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 792708308187611144) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697043081) (lf 878307490117713936) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929043885775664726162) (lf 7895918118056491204636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 1130533258909286422) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 9076536752677232869390) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532435) (lf 1008913529384468508) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 7527091332868290822190) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 891803996086911014) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 114360215797796) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286727) (lf 3408153) (lf 101166881374256) (lf 286727)) (node (lf 48932092846101) (lf 810743601377476654) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564861) (lf 7896071253637961613364) (lf 1564861) (lf 1564861)) (node (lf 1777817) (lf 1130511270421233712) (lf 1777817) (lf 1777817))) (node (node (lf 40133315338247) (lf 3162439) (lf 9002758795676143108132) (lf 40133315338247)) (node (lf 10773348927598900822020) (lf 1008923975214694486) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369543813) (lf 1130537656016338952) (lf 15369543813) (lf 15369543813)) (node (lf 876611) (lf 138002668781648) (lf 876611) (lf 876611))) (node (node (lf 25840603750411) (lf 3252619) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049810471) (lf 7895909108658213191704) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 9932333076) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 108861046964236) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465171) (lf 810731500307120152) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702859460757) (lf 7527136358968959959068) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 13959299099) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 129752305074196) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597579) (lf 3195173) (lf 129754720993336) (lf 1597579)) (node (lf 828746454143238280) (lf 819754099167117364) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 8265060179407863906358) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 1130538758212337712) (lf 1826971) (lf 1826971))) (node (node (lf 110510650499205) (lf 3293521) (lf 7969876235535350530084) (lf 110510650499205)) (node (lf 15503646887) (lf 7084252365015470014480) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 882790748511567884) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 138005084799080) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671480971) (lf 3441023) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959783715618958) (lf 8264925054926368129048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117504253868195217548) (lf 1130522263658627092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958119) (lf 8781388846397831544844) (lf 1958119) (lf 1958119))) (node (node (lf 10268876933) (lf 1008895936929988632) (lf 10268876933) (lf 10268876933)) (node (lf 65424633258007) (lf 6715425577628246376478) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832672917) (lf 16510050422) (lf 14832672917) (lf 14832672917)) (node (lf 140753999134904) (lf 118757322850326) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 135253218738246) (lf 10000343173)) (node (lf 156132597514260) (lf 918834390481076278) (lf 156132597514260) (lf 156132597514260)) (node (lf 175926222979120) (lf 138003205521435) (lf 175926222979120) (lf 175926222979120)) (node (lf 6510338079) (lf 936856485035114564) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624270987) (lf 3473761) (lf 1153052357631524902) (lf 13624270987)) (node (lf 96768164659336) (lf 7379481334988652527632) (lf 96768164659336) (lf 96768164659336)) (node (lf 57730333810761) (lf 1130538755796418572) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 101164197019656) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398541) (lf 734173610343907344) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953460881) (lf 7527172385566955733016) (lf 12953460881) (lf 12953460881)) (node (lf 14966907023) (lf 1130500273559961622) (lf 14966907023) (lf 14966907023)) (node (lf 140753462198448) (lf 129751902421006) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 47832447049751) (lf 878307490923020316) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 8265042151815214858270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1130522264732368932) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105537) (lf 7969786155846221561878) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 15972810856) (lf 2617368583)) (node (lf 999886538786652302) (lf 1008911876090257472) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663171) (lf 1130494775062216712) (lf 1663171) (lf 1663171)) (node (lf 141302345490641) (lf 936857584546742342) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 86321394720901) (lf 3162479) (lf 1153029269094957112) (lf 86321394720901)) (node (lf 3288637453) (lf 7527136352371890192400) (lf 3288637453) (lf 3288637453)) (node (lf 936859236700815496) (lf 891797947900542990) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781959) (lf 7674737322161552801800) (lf 16577781959) (lf 16577781959))) (node (node (lf 7674638247921714299016) (lf 918813493921603600) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64325255864371) (lf 7084333436405832597532) (lf 64325255864371) (lf 64325255864371)) (node (lf 1513262256791060496) (lf 11006148635) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1675403390463279156) (lf 6789194530728616263694) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118209782210711) (lf 819741998096760862) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 7527136368864564609070) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 972868789379727398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 130852890460196) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 118759067680816) (lf 77978150488493595035746308)) (node (lf 10330573028832560988180) (lf 900815587817930787) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056381) (lf 8265042163909842763828) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 1130517867491098672) (lf 778315) (lf 778315))) (node (node (lf 9740205138888510980100) (lf 3293511) (lf 7305703376888051138596) (lf 9740205138888510980100)) (node (lf 1026919682161262724) (lf 6420151563962208682000) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736542807803314182) (lf 1130484879725854732) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925349) (lf 1130537660848177232) (lf 1925349) (lf 1925349))) (node (node (lf 9961448974183116652550) (lf 3187075) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11142328842871013457934) (lf 6715326495137909162008) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 114912724082885) (lf 747682760227078164) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 129751768203276) (lf 7315693645) (lf 7315693645))) (node (node (lf 83417800140907063963435012) (lf 864774695634100248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 7896107269240841109532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728659) (lf 14496784472) (lf 1728659) (lf 1728659)) (node (lf 1112522164304265398) (lf 6125057704176870785044) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1089541) (lf 3162407) (lf 108864805060676) (lf 1089541)) (node (lf 972878684850667656) (lf 900818886352986164) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575607) (lf 8265042170506912530496) (lf 12953575607) (lf 12953575607)) (node (lf 2056395) (lf 891813891691561016) (lf 2056395) (lf 2056395))) (node (node (lf 10268844169) (lf 3408215) (lf 9002902910864219226148) (lf 10268844169)) (node (lf 11879637157) (lf 8264843985735028801552) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852103) (lf 936833944040112140) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258181) (lf 1130537662861443182) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222791) (lf 89619861889040) (lf 11745222791) (lf 11745222791)) (node (lf 3288719377) (lf 7527082313574408159256) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 1071941933398343700) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 6789068429939049660430) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147990677) (lf 734173611149213724) (lf 12147990677) (lf 12147990677)) (node (lf 11437512781245968695318) (lf 7896017198347805163550) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 990910679371776148) (lf 2097403) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 140753864687800) (lf 6125057705276382412822) (lf 140753864687800) (lf 140753864687800)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 129756331606096) (lf 11074117765)) (node (lf 846763051944411276) (lf 900825489529700416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595545776) (lf 698134917183275016) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843423) (lf 1130522266879852612) (lf 1843423) (lf 1843423))) (node (node (lf 1946263563) (lf 3162467) (lf 7674728336952530599984) (lf 1946263563)) (node (lf 1400875) (lf 6715425569931664982032) (lf 1400875) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 1130485979371716622) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986815079) (lf 118756383326216) (lf 7986815079) (lf 7986815079))) (node (node (lf 10035389090457605750796) (lf 878297594512916496) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7717953587) (lf 8265060162915189489688) (lf 7717953587) (lf 7717953587)) (node (lf 999913480043151502) (lf 891797948437413910) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 140753327751344) (lf 17181032462) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 118207768879251) (lf 918823944650850332) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 6715425586424339398702) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748167) (lf 1130534359360454692) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 1153030366324899862) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 130857722298476) (lf 4765048839)) (node (lf 1335331) (lf 963880282359513160) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 882790748243132424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441489) (lf 108862053875782) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 702640716170477700) (lf 3285391) (lf 9076689904751377694788) (lf 702640716170477700)) (node (lf 1351106279309082636) (lf 7896107262643771342864) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 1663051) (lf 972862741193359374) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 936823496263729160) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1204243) (lf 963849490866397200) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 8264925057125391384604) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432081) (lf 16845684774) (lf 14027432081) (lf 14027432081)) (node (lf 16443547829) (lf 1153052356020912142) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026202252887867526) (lf 900806791724818462) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288703129) (lf 7896107279136445759534) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106505241) (lf 137999850209318) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162383) (lf 96768163708966) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 134152230699056) (lf 1335429)) (node (lf 84122774184073) (lf 918829986596020270) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056383) (lf 7379562420672666271798) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 96767425970224) (lf 1827037) (lf 1827037))) (node (node (lf 84122371432583) (lf 3244363) (lf 1153018272636338212) (lf 84122371432583)) (node (lf 10846928735012479320070) (lf 7379382255796850196496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512007) (lf 738675560435449868) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 138003205652568) (lf 1925351) (lf 1925351))) (node (node (lf 9731956875) (lf 3416479) (lf 9731956875) (lf 9731956875)) (node (lf 96218744414351) (lf 7895918115857467949080) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 1130504671472320532) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 6125057699778824273932) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268876947) (lf 900809545872900120) (lf 10268876947) (lf 10268876947)) (node (lf 1499191) (lf 8265105201110486532124) (lf 1499191) (lf 1499191)) (node (lf 14564352197) (lf 2056296) (lf 14564352197) (lf 14564352197)) (node (lf 17249001689) (lf 7969732111551181389844) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 129755526299716) (lf 4630585349)) (node (lf 221203) (lf 963869287243235380) (lf 221203) (lf 221203)) (node (lf 12819292319) (lf 7896125307828606435400) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 101162049536027) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379382255801213173892) (lf 3359067) (lf 1153040262869221412) (lf 7379382255801213173892)) (node (lf 11879637129) (lf 7084261372214724771856) (lf 11879637129) (lf 11879637129)) (node (lf 48933166964745) (lf 85221547245580) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 78074452492296) (lf 7852564549) (lf 7852564549))) (node (node (lf 9346855575561) (lf 123158389325859) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702673) (lf 7379517368183718068248) (lf 11879702673) (lf 11879702673)) (node (lf 16040730823) (lf 10066550806) (lf 16040730823) (lf 16040730823)) (node (lf 17248936145) (lf 91268994875406) (lf 17248936145) (lf 17248936145))) (node (node (lf 17044108140563) (lf 783712101566103580) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968418983) (lf 7527091324072197799966) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269854576788) (lf 1130500274499485732) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3113076) (lf 7305649325995941199894) (lf 3113076) (lf 3113076)))) (node (node (node (lf 13221798021) (lf 3506487) (lf 17181573200) (lf 13221798021)) (node (lf 8117414155484147122316) (lf 918839888039215168) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620096901296) (lf 698139315229851656) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1826975) (lf 1071964473856475204) (lf 1826975) (lf 1826975))) (node (node (lf 42333143965709) (lf 3309923) (lf 8781623053369664536624) (lf 42333143965709)) (node (lf 15772016811) (lf 7896017190651223769104) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 1130493675953225742) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927751) (lf 17180983304) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316511015053) (lf 878300893047848976) (lf 97316511015053) (lf 97316511015053)) (node (lf 12148170899) (lf 6715326497336932417564) (lf 12148170899) (lf 12148170899)) (node (lf 1071978770662473870) (lf 972862741730230294) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577896691) (lf 7305649321597894688782) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834823) (lf 963856087936163868) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405154423445291032) (lf 7896017207143898185774) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804250415255) (lf 1130500274633703462) (lf 135804250415255) (lf 135804250415255)) (node (lf 3285391) (lf 96768029491236) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 17181818990) (lf 13355786375)) (node (lf 417827) (lf 1008916280780783688) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 936833943771676680) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564909264) (lf 1130534361642156102) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 918820095354028164) (lf 3178869) (lf 7969930297422576746566) (lf 918820095354028164)) (node (lf 1351139265060569100) (lf 8265105194513416765456) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 13758980235) (lf 1130533258372415502) (lf 13758980235) (lf 13758980235)) (node (lf 197919140266056) (lf 6051198665889813790732) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 10134659219) (lf 734172511369134104) (lf 10134659219) (lf 10134659219)) (node (lf 11363446580124630417428) (lf 7896017197248293535772) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15101206673) (lf 12348489755) (lf 15101206673) (lf 15101206673)) (node (lf 7986896983) (lf 91269397528596) (lf 7986896983) (lf 7986896983))) (node (node (lf 13745439023113) (lf 918823944785068062) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 8265105211006091182126) (lf 12416622745) (lf 12416622745)) (node (lf 1777879) (lf 1098969578946330662) (lf 1777879) (lf 1777879)) (node (lf 3408145) (lf 114360350015526) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90117) (lf 3277079) (lf 134151559610406) (lf 90117)) (node (lf 48932092846103) (lf 1008895937332641822) (lf 48932092846103) (lf 48932092846103)) (node (lf 417835) (lf 8264961099116549947444) (lf 417835) (lf 417835)) (node (lf 1843417) (lf 140754334040102) (lf 1843417) (lf 1843417))) (node (node (lf 13355901063) (lf 3260741) (lf 7305658340891777351716) (lf 13355901063)) (node (lf 1351717) (lf 1008918473160097859) (lf 1351717) (lf 1351717)) (node (lf 15369609413) (lf 1130533257969762312) (lf 15369609413) (lf 15369609413)) (node (lf 827459) (lf 972891879123910736) (lf 827459) (lf 827459))) (node (node (lf 17043571204103) (lf 3162487) (lf 17043571204103) (lf 17043571204103)) (node (lf 26941189316623) (lf 7084252369413516525592) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 1107970730014720014) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 96766418878476) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 783709902542848024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 7896026204447548293148) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432081) (lf 13288128539) (lf 14027432081) (lf 14027432081)) (node (lf 13798700558169410289718) (lf 114359142055956) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1597575) (lf 3490079) (lf 114361557975096) (lf 1597575)) (node (lf 119307280490633) (lf 1008901984982138926) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056363) (lf 7896107283534492270646) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 1098975076504469552) (lf 1827027) (lf 1827027))) (node (node (lf 13490004103) (lf 3178833) (lf 8781478931584518651940) (lf 13490004103)) (node (lf 12282355879) (lf 6420169578360718196752) (lf 12282355879) (lf 12282355879)) (node (lf 14430036103) (lf 1130500272888872972) (lf 14430036103) (lf 14430036103)) (node (lf 1925315) (lf 138004547862632) (lf 1925315) (lf 1925315))) (node (node (lf 10671497359) (lf 3359103) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959783715651750) (lf 7379481339386699038744) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 936833944576983060) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493627318318) (lf 7969732107153134878732) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 99516339658901) (lf 918817891968114712) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508519) (lf 7527055295275178770462) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564237461) (lf 16375832692) (lf 14564237461) (lf 14564237461)) (node (lf 16443449529) (lf 107762206408726) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 4630683653) (lf 3506477) (lf 13288407110) (lf 4630683653)) (node (lf 1269899) (lf 864791194952532022) (lf 1269899) (lf 1269899)) (node (lf 175926222979120) (lf 137999715434523) (lf 175926222979120) (lf 175926222979120)) (node (lf 1826911) (lf 1130538758749208632) (lf 1826911) (lf 1826911))) (node (node (lf 11476770955) (lf 3375457) (lf 7969786164642314584102) (lf 11476770955)) (node (lf 12416589961) (lf 6641611572038928285712) (lf 12416589961) (lf 12416589961)) (node (lf 57730333745221) (lf 1098963530625744908) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 90169080578056) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398543) (lf 734172510832263184) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953460881) (lf 7527136356769936703512) (lf 12953460881) (lf 12953460881)) (node (lf 13624729743) (lf 747682760361295894) (lf 13624729743) (lf 13624729743)) (node (lf 15906513073) (lf 114358739402766) (lf 15906513073) (lf 15906513073))) (node (node (lf 30238650327059) (lf 819740898585133084) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 8265006123018195828766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 891802896575283236) (lf 48934106488855) (lf 48934106488855)) (node (lf 25636487262) (lf 9076536757075279380502) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 135254426697816) (lf 2617319431)) (node (lf 1288081172555055118) (lf 963875879145463872) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 680003) (lf 738675560167014408) (lf 680003) (lf 680003)) (node (lf 193520556769360) (lf 1130538759554515012) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 86321394720907) (lf 3260777) (lf 1153052358302613552) (lf 86321394720907)) (node (lf 2885984269) (lf 7896026197850478526480) (lf 2885984269) (lf 2885984269)) (node (lf 119310502109321) (lf 1130504671069667342) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 7674728314962298044424) (lf 16577847527) (lf 16577847527))) (node (node (lf 114910844559501) (lf 900799095143686160) (lf 114910844559501) (lf 114910844559501)) (node (lf 1482805) (lf 8264852999531353325596) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 1130534358420930582) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 1153011674090078222) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 783715955963707422) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 7896026214343152943150) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571222) (lf 1130512369261789222) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3449251) (lf 118758262374436) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548871) (lf 3424537) (lf 107763951239216) (lf 548871)) (node (lf 48932092846089) (lf 864786790262095907) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548467) (lf 8265006135112823734324) (lf 1548467) (lf 1548467)) (node (lf 15101272265) (lf 891809493645049904) (lf 15101272265) (lf 15101272265))) (node (node (lf 13745036271621) (lf 3211591) (lf 9076545771971115532324) (lf 13745036271621)) (node (lf 12148056197) (lf 1008923970718318659) (lf 12148056197) (lf 12148056197)) (node (lf 8412634141899923931268) (lf 1130538755527983112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942147) (lf 1130533262801600592) (lf 942147) (lf 942147))) (node (node (lf 25840603750407) (lf 3277175) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 8264843990133075312664) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124497688531386436) (lf 16845537300) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 114358605185036) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496389) (lf 819738698689306648) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322458773) (lf 7896071240443822080028) (lf 134702322458773) (lf 134702322458773)) (node (lf 12470512451469747699730) (lf 13959913552) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781943) (lf 134150351650836) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335443) (lf 3260709) (lf 134152767569976) (lf 1335443)) (node (lf 972861642219094152) (lf 864790088797028387) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559197) (lf 8265105215404137693238) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 140749299908635) (lf 1728715) (lf 1728715))) (node (node (lf 10268778629) (lf 3342673) (lf 882795693897973796) (lf 10268778629)) (node (lf 100617059360903) (lf 7379400270195359711248) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 1130511268005314572) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 138005219033192) (lf 1876069) (lf 1876069))) (node (node (lf 11745222795) (lf 3473791) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 6715425574329711493144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 85222084116500) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 9002749775282748817420) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147957909) (lf 1008889885857701912) (lf 12147957909) (lf 12147957909)) (node (lf 65424633159703) (lf 7084360459103108497438) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482261) (lf 16846340214) (lf 16443482261) (lf 16443482261)) (node (lf 1153056760913395896) (lf 10067181590) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 11074084997) (lf 3277107) (lf 17181491270) (lf 11074084997)) (node (lf 156132597514252) (lf 1008906383028650038) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115691389105) (lf 16845176859) (lf 106115691389105) (lf 106115691389105)) (node (lf 778327) (lf 1130517868833275972) (lf 778327) (lf 778327))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7969822198936891752496) (lf 7453250302387237781643)) (node (lf 101166211170440) (lf 7527055287578597376016) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933703852041) (lf 698139315632504846) (lf 48933703852041) (lf 48933703852041)) (node (lf 1099008066820014244) (lf 107761266884616) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 44533509398537) (lf 711647910458277904) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466419) (lf 7896107267041817853976) (lf 1466419) (lf 1466419)) (node (lf 16040648847) (lf 1130504671606538262) (lf 16040648847) (lf 16040648847)) (node (lf 130857723101360) (lf 130851414065166) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 84023517546404981246148614) (lf 900809546141335580) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 7896125284738862252062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 90170356203556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248821441) (lf 792716004769005590) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 16375513192) (lf 4764852231)) (node (lf 999903581552459926) (lf 1008913531800387648) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1728707) (lf 1130500272620437512) (lf 1728707) (lf 1728707)) (node (lf 123709890961617) (lf 1130517868967493702) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112709673787525) (lf 3211631) (lf 1153030368606601272) (lf 112709673787525)) (node (lf 7315267621) (lf 7896071233846752313360) (lf 7315267621) (lf 7315267621)) (node (lf 972888033719779464) (lf 1130512367651176462) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577781927) (lf 7969885227341442498568) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845489248256140) (lf 918841536031588368) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 29140480991253) (lf 7379481341585722294300) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 11007123492) (lf 14027432137) (lf 14027432137)) (node (lf 2007283) (lf 7969786151448175050766) (lf 2007283) (lf 2007283))) (node (node (lf 6715326495144419672198) (lf 864780749256523806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515703) (lf 7896071250339426730030) (lf 1515703) (lf 1515703)) (node (lf 1777753) (lf 1130522264866586662) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 134151425392676) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 11812012080) (lf 1106053)) (node (lf 84628054252196339615170568) (lf 900815593925050414) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564851) (lf 7896125296833490157620) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 972874282441244699) (lf 778267) (lf 778267))) (node (node (lf 9740205143286557491204) (lf 3342663) (lf 7969786163542802956324) (lf 9740205143286557491204)) (node (lf 1368103) (lf 6641512492847125954576) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 698140415009931276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 1130538760359821392) (lf 1990885) (lf 1990885))) (node (node (lf 9961448981879765196806) (lf 3219847) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11142328842320922066958) (lf 7084261376612771282968) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 112713566560397) (lf 1130494775867523092) (lf 112713566560397) (lf 112713566560397)) (node (lf 893029) (lf 134149814779916) (lf 893029) (lf 893029))) (node (node (lf 10182836929063844724740) (lf 864780748853870616) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 8265042150715703230492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 16846094424) (lf 16309215443) (lf 16309215443)) (node (lf 17249001717) (lf 6493992585651732906004) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 872488965) (lf 3211559) (lf 114362363281476) (lf 872488965)) (node (lf 972878684850651272) (lf 918833290969448500) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575599) (lf 7896125303430559924288) (lf 12953575599) (lf 12953575599)) (node (lf 1663131) (lf 1130512370469748792) (lf 1663131) (lf 1663131))) (node (node (lf 110511187435657) (lf 3424599) (lf 972867686445547556) (lf 110511187435657)) (node (lf 12416508069) (lf 6420178585559972954128) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874311) (lf 1130517865075179532) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 1130538762373087342) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745353871) (lf 98966985793588) (lf 11745353871) (lf 11745353871)) (node (lf 35737416622097) (lf 7896017195049270280216) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027415751) (lf 1130534358286712852) (lf 14027415751) (lf 14027415751)) (node (lf 17248936173) (lf 82472901722126) (lf 17248936173) (lf 17248936173))) (node (node (lf 12147925125) (lf 711654507528044572) (lf 12147925125) (lf 12147925125)) (node (lf 11437512780695877238806) (lf 8264952079822667284510) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269854691476) (lf 747687708499165220) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2056435) (lf 6493992586751244533782) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 130855843250256) (lf 13221601413)) (node (lf 990878240020267148) (lf 900825483422752832) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 1130480481410842632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321375) (lf 107762542248004) (lf 15101321375) (lf 15101321375))) (node (node (lf 42333143932939) (lf 3195235) (lf 882802290967740464) (lf 42333143932939)) (node (lf 385067) (lf 7084360451406527102992) (lf 385067) (lf 385067)) (node (lf 114912455614661) (lf 10403037198) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 9127657480) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389090457605750792) (lf 810727101253836816) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7717969971) (lf 8265105198911463276568) (lf 7717969971) (lf 7717969971)) (node (lf 1071971074081079438) (lf 1130512368188047382) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7986913395) (lf 6125057700878335901710) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301511) (lf 918820090991370268) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 7084360467899201519662) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610110881991) (lf 1130537657895387172) (lf 122610110881991) (lf 122610110881991)) (node (lf 3219847) (lf 1153035863883120662) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 135255768875116) (lf 9597689991)) (node (lf 303139) (lf 963880277192015939) (lf 303139) (lf 303139)) (node (lf 11953940559313576148996) (lf 1130511267736879112) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1013431976714764496) (lf 138001997692998) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7526974222789667537028) (lf 3309935) (lf 7969930296323065118788) (lf 7526974222789667537028)) (node (lf 1351139265060618276) (lf 8265042144118633463824) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 12175328511995280900106) (lf 1130522263255973902) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 197919140266084) (lf 972852293282758664) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1543675923) (lf 1008895936393117712) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 7084360458003596869660) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712329) (lf 11811553307) (lf 1712329) (lf 1712329)) (node (lf 2007221) (lf 82473304375316) (lf 2007221) (lf 2007221))) (node (node (lf 7896026205551489900678) (lf 900809546275553310) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526453) (lf 8265042160611307880494) (lf 12953526453) (lf 12953526453)) (node (lf 53332287234073) (lf 1130533259983028262) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 101166210285606) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 135251742343216) (lf 1597573)) (node (lf 101715094462613) (lf 963865983540641827) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466539) (lf 7527136373262611120182) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 138000521297968) (lf 1810643) (lf 1810643))) (node (node (lf 9731907719) (lf 3293515) (lf 7231952429390097743908) (lf 9731907719)) (node (lf 10847144912193109418018) (lf 7526956208386795044880) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023060679) (lf 1130493675819008012) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 1130533263338471512) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365063) (lf 3441021) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 8264852997332330070040) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301325) (lf 882790749048438804) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307833233612) (lf 6493992581253686394892) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 99516339626131) (lf 900803493190197272) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772796967) (lf 6641611579735509680158) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443400389) (lf 15838961772) (lf 16443400389) (lf 16443400389)) (node (lf 17249001657) (lf 7674674278363839266836) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 135253084520516) (lf 1409392645)) (node (lf 221195) (lf 963869282075697204) (lf 221195) (lf 221195)) (node (lf 12819226783) (lf 8265060189303468556360) (lf 12819226783) (lf 12819226783)) (node (lf 15101304989) (lf 138001058168888) (lf 15101304989) (lf 15101304989))) (node (node (lf 1138699) (lf 3391835) (lf 1098968476817358884) (lf 1138699)) (node (lf 12416508041) (lf 7379409277394614468624) (lf 12416508041) (lf 12416508041)) (node (lf 57729259986953) (lf 137998105378828) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 81372987424776) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854093) (lf 684626310546522128) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450159) (lf 7527091320773662916632) (lf 1450159) (lf 1450159)) (node (lf 14027382927) (lf 10403102742) (lf 14027382927) (lf 14027382927)) (node (lf 17248936113) (lf 96766553096206) (lf 17248936113) (lf 17248936113))) (node (node (lf 17044108140551) (lf 810733698323603484) (lf 17044108140551) (lf 17044108140551)) (node (lf 135801968418967) (lf 8264961087021922041886) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 828752501791981604) (lf 1761367) (lf 1761367)) (node (lf 3113068) (lf 7969732112650693017622) (lf 3113068) (lf 3113068)))) (node (node (node (lf 7231862348606289805445) (lf 3178809) (lf 14496366680) (lf 7231862348606289805445)) (node (lf 1302559) (lf 918839882200670272) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1130484879457419272) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1130534361507938372) (lf 1843297) (lf 1843297))) (node (node (lf 5167521805) (lf 3342691) (lf 9002983982254581809200) (lf 5167521805)) (node (lf 1053937981793255562) (lf 8264952072126085890064) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912455614601) (lf 747682759824424974) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 7305658325498614562824) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697059469) (lf 819734301515366416) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308936883) (lf 7084261378811794538524) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 1130522263792844822) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 7969732108252646506510) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879239) (lf 1008892084880695324) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 8264952088618760306734) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 1130504672680280102) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 101166076067876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 135256305746036) (lf 10134610055)) (node (lf 1351843) (lf 963882476215304227) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1130517864806744072) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214430691536) (lf 1098987171132375110) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 918820095555379332) (lf 3195253) (lf 936857581124190278) (lf 918820095555379332)) (node (lf 1433647) (lf 5829873772398985314328) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 1071941932995690510) (lf 1925323) (lf 1925323)) (node (lf 197919140249672) (lf 82472767504396) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 12013707411) (lf 702645109250031640) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741530148) (lf 8264952078723155656732) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1712273) (lf 16845832248) (lf 1712273) (lf 1712273)) (node (lf 7986896951) (lf 96766955749396) (lf 7986896951) (lf 7986896951))) (node (node (lf 31337759301653) (lf 918821190502998046) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 7084369478396991160372) (lf 12953526425) (lf 12953526425)) (node (lf 14564384921) (lf 1130537658029604902) (lf 14564384921) (lf 14564384921)) (node (lf 3457297) (lf 118758396592166) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 135251071254566) (lf 155653)) (node (lf 31337759285257) (lf 1008893184392585246) (lf 31337759285257) (lf 31337759285257)) (node (lf 417819) (lf 7379562419573154644020) (lf 417819) (lf 417819)) (node (lf 1777865) (lf 1130504673351368752) (lf 1777865) (lf 1777865))) (node (node (lf 13356032135) (lf 3293509) (lf 7969741127546529169444) (lf 13356032135)) (node (lf 3557072901) (lf 1008918479804039244) (lf 3557072901) (lf 3557072901)) (node (lf 13758931077) (lf 1071941932593037320) (lf 13758931077) (lf 13758931077)) (node (lf 942183) (lf 1130522267685158992) (lf 942183) (lf 942183))) (node (node (lf 25839664226311) (lf 3211639) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026184060967) (lf 7379400274593406222360) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 1130538755930636302) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 101164465455116) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 810731499300347928) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 8264961085922410414108) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 13288824902) (lf 15101206729) (lf 15101206729)) (node (lf 16577880279) (lf 118757188632596) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1204363) (lf 3522847) (lf 118759604551736) (lf 1204363)) (node (lf 119309428007061) (lf 1008901980485607470) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056347) (lf 8265042165009354391606) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 1130537658700693552) (lf 1827019) (lf 1827019))) (node (node (lf 84122371432581) (lf 3211601) (lf 9076626836764408348708) (lf 84122371432581)) (node (lf 11745419399) (lf 6641530507245635469328) (lf 11745419399) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 828747552983023628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 130852286480488) (lf 1925283) (lf 1925283))) (node (node (lf 11745239183) (lf 3383707) (lf 11745239183) (lf 11745239183)) (node (lf 8781442908838841073806) (lf 7527055291976643887128) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629901) (lf 1130517865612050452) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958123) (lf 738667311682322444) (lf 1958123) (lf 1958123))) (node (node (lf 10537345173) (lf 963853888912646168) (lf 10537345173) (lf 10537345173)) (node (lf 65424767508503) (lf 7895990176750040891422) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443449493) (lf 16846323828) (lf 16443449493) (lf 16443449493)) (node (lf 17248755897) (lf 108861718052886) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 129755660517446) (lf 4630814725)) (node (lf 1286173) (lf 864791188510081078) (lf 1286173) (lf 1286173)) (node (lf 21475369016) (lf 138000520839195) (lf 21475369016) (lf 21475369016)) (node (lf 6510338135) (lf 891820488761327684) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624254603) (lf 3408225) (lf 1153018272770555942) (lf 13624254603)) (node (lf 828759099600830600) (lf 6715398548333900709904) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166948361) (lf 1130537656284774412) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 91268592222216) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175837705) (lf 702640711203520528) (lf 26939175837705) (lf 26939175837705)) (node (lf 1581233) (lf 7896071238244798824472) (lf 1581233) (lf 1581233)) (node (lf 16040681615) (lf 1130494776001740822) (lf 16040681615) (lf 16040681615)) (node (lf 17248690353) (lf 118756785979406) (lf 17248690353) (lf 17248690353))) (node (node (lf 47830836371475) (lf 864780749122306076) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 7527172388865490616350) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 1130512369127571492) (lf 65426915254295) (lf 65426915254295)) (node (lf 210014640652382) (lf 7305658333195195957270) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 17181638744) (lf 4764803079)) (node (lf 105014031999119) (lf 963877535526600768) (lf 105014031999119) (lf 105014031999119)) (node (lf 1614019) (lf 1130493675550572552) (lf 1614019) (lf 1614019)) (node (lf 123710025179345) (lf 140754334285892) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112709673787531) (lf 3309929) (lf 1153056756349190192) (lf 112709673787531)) (node (lf 7315218469) (lf 8264961079325340647440) (lf 7315218469) (lf 7315218469)) (node (lf 119311039013001) (lf 882790748645785614) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911047) (lf 7969876220142187741192) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559497) (lf 900827137522073616) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339638579237) (lf 6641611578635998052380) (lf 31339638579237) (lf 31339638579237)) (node (lf 1513262256791060552) (lf 1130537656955863062) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7852679221) (lf 7969741115451901263886) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615985488007) (lf 810737553727979550) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 8264961095818015064110) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076770979996205891734) (lf 936839992360697894) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3514795) (lf 11006705700) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3490073) (lf 108863462883376) (lf 286739)) (node (lf 10330428896601853558792) (lf 864786796906020910) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548459) (lf 7527172400960118521908) (lf 1548459) (lf 1548459)) (node (lf 15101272217) (lf 1130512369932877872) (lf 15101272217) (lf 15101272217))) (node (node (lf 40133852274697) (lf 3227975) (lf 1153012775078117412) (lf 40133852274697)) (node (lf 15369412773) (lf 5756068777307456864272) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 698136016963354636) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 1071971070926241872) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81604190059559036492267526) (lf 3342711) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11142049619144025096206) (lf 6420178589958019465240) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 12249124497688531386380) (lf 738675560972320788) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315742797) (lf 118756651761676) (lf 7315742797) (lf 7315742797))) (node (node (lf 29139004497941) (lf 819744752580083736) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 8265006121918684200988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761491) (lf 16846028880) (lf 1761491) (lf 1761491)) (node (lf 16577650871) (lf 135249863294996) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597587) (lf 3309861) (lf 135252279214136) (lf 1597587)) (node (lf 972878684850667668) (lf 864790095440904244) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058205) (lf 7527172407557188288576) (lf 12685058205) (lf 12685058205)) (node (lf 2056403) (lf 882806692436803640) (lf 2056403) (lf 2056403))) (node (node (lf 110511187370117) (lf 3277139) (lf 7969885242734605287460) (lf 110511187370117)) (node (lf 127005875364007) (lf 7526974222785304559632) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 891797947766325260) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 1130534364192292972) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938911367) (lf 3506559) (lf 96217938911367) (lf 96217938911367)) (node (lf 1450033) (lf 7084360455804573614104) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 137998642249748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958063) (lf 9076536751577721241612) (lf 1958063) (lf 1958063))) (node (node (lf 99516339626117) (lf 1008913529116033048) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437233557518980268054) (lf 7379508364282998194206) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 16443285653) (lf 2097179) (lf 16443285653) (lf 16443285653)) (node (lf 135256306548920) (lf 135249997512726) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 13221568645) (lf 3326259) (lf 118761215164496) (lf 13221568645)) (node (lf 103914386137229) (lf 1008906378532118582) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197695665) (lf 138004682096667) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376054815) (lf 972885277557686299) (lf 6376054815) (lf 6376054815))) (node (node (lf 1155085) (lf 3514795) (lf 828759095439196208) (lf 1155085)) (node (lf 101166882275464) (lf 7895990169053459496976) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729796874249) (lf 1130484879860072462) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 108860778528776) (lf 1892455) (lf 1892455))) (node (node (lf 10035244958226898321416) (lf 783705503086960656) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3691421747) (lf 8265042148516679974936) (lf 3691421747) (lf 3691421747)) (node (lf 16040845455) (lf 882790749182656534) (lf 16040845455) (lf 16040845455)) (node (lf 1153052362329948336) (lf 134149948997646) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 87421443301523) (lf 900805692213452828) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 8265060166213724373022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103366625961301253300994070) (lf 137999715991588) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3162371) (lf 7305793441184017317910) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 16509747304) (lf 2617434119)) (node (lf 999903581552459918) (lf 918844286085726280) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 828747552714588168) (lf 1613893) (lf 1613893)) (node (lf 141302345474265) (lf 972886381565771846) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 112710479126669) (lf 3244399) (lf 936849884542795832) (lf 112710479126669)) (node (lf 7315267597) (lf 8265006115321614434320) (lf 7315267597) (lf 7315267597)) (node (lf 972891882211819656) (lf 936833944174329870) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15503777959) (lf 891787499989942280) (lf 15503777959) (lf 15503777959))) (node (node (lf 936845489248256136) (lf 963849490866135056) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987412517) (lf 7527055294175667142684) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206733) (lf 16845668388) (lf 15101206733) (lf 15101206733)) (node (lf 16443662517) (lf 1153018271159943182) (lf 16443662517) (lf 16443662517))) (node (node (lf 7895918115861830975622) (lf 864777994370547742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639129) (lf 8265006131814288850990) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348809) (lf 91266444738587) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293449) (lf 135250937036836) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 129754184122416) (lf 1138821)) (node (lf 10330573028832560988168) (lf 918829986595848227) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564843) (lf 8265060178308352278580) (lf 1564843) (lf 1564843)) (node (lf 614427) (lf 972874286937866288) (lf 614427) (lf 614427))) (node (node (lf 9740205143287027277830) (lf 3457353) (lf 792723701350400036) (lf 9740205143287027277830)) (node (lf 30239724199943) (lf 6715299469142098378768) (lf 30239724199943) (lf 30239724199943)) (node (lf 14430052551) (lf 10403020812) (lf 14430052551) (lf 14430052551)) (node (lf 1876163) (lf 140751447654427) (lf 1876163) (lf 1876163))) (node (node (lf 87420906365067) (lf 3375485) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524477583) (lf 7379409281792660979736) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301381) (lf 1130500273425743892) (lf 121510062301381) (lf 121510062301381)) (node (lf 893005) (lf 135249326424076) (lf 893005) (lf 893005))) (node (node (lf 86321931657363) (lf 864774695835664408) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 7896125283639350624284) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 851995) (lf 14430134419) (lf 14430134419)) (node (lf 16577896665) (lf 6789140490831622602772) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 118760409858116) (lf 1409359877)) (node (lf 237595) (lf 918833285130903604) (lf 237595) (lf 237595)) (node (lf 12953575583) (lf 8265060184905422045248) (lf 12953575583) (lf 12953575583)) (node (lf 9224371956932425629850) (lf 1130517868027969592) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13490069641) (lf 3490135) (lf 8781623046772594769956) (lf 13490069641)) (node (lf 11208532105) (lf 6641539514444890226704) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 972862741059141644) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 1130538762775740532) (lf 7852630117) (lf 7852630117))) (node (node (lf 6420178585566483398790) (lf 109962102112323) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362477585) (lf 8264952076524132401176) (lf 4362477585) (lf 4362477585)) (node (lf 14027415695) (lf 1130537656821645332) (lf 14027415695) (lf 14027415695)) (node (lf 16040960209) (lf 6051207674188580175886) (lf 16040960209) (lf 16040960209))) (node (node (lf 6641530511650192507012) (lf 878288799225069596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 7084369466302363254814) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098997070428668052) (lf 1130494776941264932) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056427) (lf 6789140491931134230550) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 134154378182736) (lf 11074183301)) (node (lf 990895282651873428) (lf 900827140743299136) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151792) (lf 698136016694919176) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1827031) (lf 138001863475268) (lf 1827031) (lf 1827031))) (node (node (lf 1140957189) (lf 3228003) (lf 1153029268558086192) (lf 1140957189)) (node (lf 7181033515) (lf 7379508356586416799760) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125765) (lf 16845488142) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 130851011411976) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389090457605734408) (lf 810737552788455440) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 92487031301390908245950482) (lf 6420178592157042720796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978771065159822) (lf 936833944711200790) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7852679219) (lf 6789140487533087719438) (lf 7852679219) (lf 7852679219))) (node (node (lf 100615985504407) (lf 918841536836894748) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 7379508373079091216430) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415303) (lf 1130538757407031332) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 140747555536918) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 17181802604) (lf 10134560903)) (node (lf 319523) (lf 963880284506996808) (lf 319523) (lf 319523)) (node (lf 11953940561512599404548) (lf 891797947497889800) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1153045214564942040) (lf 1130533262130511942) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 918813498284261508) (lf 3342703) (lf 936856481612562500) (lf 918813498284261508)) (node (lf 1351139265060618252) (lf 7896125277042280857616) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 1679563) (lf 85221681463310) (lf 1679563) (lf 1679563)) (node (lf 1621353597059760200) (lf 78074720927756) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3422724115) (lf 1008885487811190800) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 7379508363183486566428) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027399313) (lf 11812429872) (lf 14027399313) (lf 14027399313)) (node (lf 16443547829) (lf 6051207677487115059220) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026205551422750854) (lf 900806791725080606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 7896125293534955274286) (lf 12416622745) (lf 12416622745)) (node (lf 1549287205854838808) (lf 1071947981182058534) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3244303) (lf 107763280150566) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 17181311024) (lf 1138823)) (node (lf 119307280507029) (lf 963865988708352046) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466523) (lf 7896071254737473241142) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 1130533260654116912) (lf 1810635) (lf 1810635))) (node (node (lf 110510650499207) (lf 3375437) (lf 7305739405685070168100) (lf 110510650499207)) (node (lf 10847144907794593103878) (lf 7895891089861657165840) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497927) (lf 747682759690207244) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 1130534362850115672) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387271) (lf 3473789) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105872015) (lf 6641611576436974796824) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 1130511268542185492) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 6789140486433576091660) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 900827138058944536) (lf 10537312403) (lf 10537312403)) (node (lf 31339772796951) (lf 6715398556030482104350) (lf 31339772796951) (lf 31339772796951)) (node (lf 14161584277) (lf 16846258284) (lf 14161584277) (lf 14161584277)) (node (lf 16577667257) (lf 90170020102166) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 17181474884) (lf 2483134469)) (node (lf 1286299) (lf 1008905283517022260) (lf 1286299) (lf 1286299)) (node (lf 864796144030826654) (lf 8265105225299742343240) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810637) (lf 1130533261190987832) (lf 1810637) (lf 1810637))) (node (node (lf 1006739467) (lf 3490139) (lf 1107975676206317604) (lf 1006739467)) (node (lf 12416589989) (lf 7526983229984559317008) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852101) (lf 1130533258238197772) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778560549) (lf 6124994647185017716744) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898509) (lf 734170311808974864) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751783057) (lf 7896026202248525037592) (lf 106114751783057) (lf 106114751783057)) (node (lf 14966988943) (lf 16845553686) (lf 14966988943) (lf 14966988943)) (node (lf 16040730801) (lf 101164599672846) (lf 16040730801) (lf 16040730801))) (node (node (lf 30238650343447) (lf 810737553593761820) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 7379562407478526738462) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254355) (lf 1130504672546062372) (lf 65426915254355) (lf 65426915254355)) (node (lf 25502318700) (lf 738672809240461334) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 1105927) (lf 3211577) (lf 129756868477016) (lf 1105927)) (node (lf 1288046537603203086) (lf 918841539252813888) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 565315) (lf 1130485978969063432) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 1098986071620747332) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42333143932933) (lf 3178857) (lf 9076770958549554233392) (lf 42333143932933)) (node (lf 3288686629) (lf 7084369458605781860368) (lf 3288686629) (lf 3288686629)) (node (lf 119310502125705) (lf 1130494775464869902) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 7231916385199915925512) (lf 7986798663) (lf 7986798663))) (node (node (lf 97316511015049) (lf 864780748316999696) (lf 97316511015049) (lf 97316511015049)) (node (lf 12282388627) (lf 7379409283991684235292) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 85222218334230) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 738668411193950222) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782161559) (lf 1008895937198424092) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 7084369475098456277038) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 882796796832153638) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 107763145932836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 17181868148) (lf 11208351879)) (node (lf 1368227) (lf 963882476215304259) (lf 1368227) (lf 1368227)) (node (lf 15369576645) (lf 1130522262853320712) (lf 15369576645) (lf 15369576645)) (node (lf 843877) (lf 1130537660177088582) (lf 843877) (lf 843877))) (node (node (lf 1171471) (lf 3228021) (lf 972886378143219782) (lf 1171471)) (node (lf 26941189349415) (lf 6420169582758764707864) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663115) (lf 1130534357884059662) (lf 1663115) (lf 1663115)) (node (lf 1925227) (lf 6051207673089068548108) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 734173610880778264) (lf 14161191059) (lf 14161191059)) (node (lf 11363716797751741530132) (lf 7084369465202851627036) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14027432137) (lf 13153894427) (lf 14027432137) (lf 14027432137)) (node (lf 7986798679) (lf 101165002326036) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346069) (lf 963857187447529502) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581241) (lf 7379517383576880857140) (lf 1581241) (lf 1581241)) (node (lf 15101272279) (lf 1107976778201088038) (lf 15101272279) (lf 15101272279)) (node (lf 3522833) (lf 11140923430) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 548869) (lf 3375385) (lf 17181229094) (lf 548869)) (node (lf 48929945329673) (lf 810743593928343587) (lf 48929945329673) (lf 48929945329673)) (node (lf 172626681348122) (lf 7527136372163099492404) (lf 172626681348122) (lf 172626681348122)) (node (lf 14564270233) (lf 882802294390292528) (lf 14564270233) (lf 14564270233))) (node (node (lf 1122313) (lf 3342661) (lf 747687705076613156) (lf 1122313)) (node (lf 6778429477) (lf 1008923970718318627) (lf 6778429477) (lf 6778429477)) (node (lf 125907840311429) (lf 1130534357481406472) (lf 125907840311429) (lf 125907840311429)) (node (lf 843843) (lf 114359612014672) (lf 843843) (lf 843843))) (node (node (lf 25840603766799) (lf 3228023) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060943) (lf 7526974227183351070744) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 1130485979774369812) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 107761535320076) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944596496403) (lf 810737553325326360) (lf 15944596496403) (lf 15944596496403)) (node (lf 103915996881045) (lf 7379562406379015110684) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027399313) (lf 16845946950) (lf 14027399313) (lf 14027399313)) (node (lf 16577880247) (lf 9932963860) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1335435) (lf 3178789) (lf 12348883000) (lf 1335435)) (node (lf 119309428007049) (lf 1008913530592428078) (lf 119309428007049) (lf 119309428007049)) (node (lf 9224227824150015983770) (lf 7896125297933001785398) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 1107982275759226928) (lf 2056415) (lf 2056415))) (node (node (lf 9731907717) (lf 3244369) (lf 7305793448880598712356) (lf 9731907717)) (node (lf 15503581351) (lf 6715317483540607893520) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 1130504670935449612) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 138004682096744) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 3408255) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651726) (lf 7895990173451506008088) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132676) (lf 972858889278283796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943791) (lf 8707601870102859120652) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516071190661) (lf 963853888912908312) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633258023) (lf 8264925058224903012382) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443482309) (lf 16509747227) (lf 16443482309) (lf 16443482309)) (node (lf 140753999134936) (lf 114359276273686) (lf 140753999134936) (lf 140753999134936)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 134153707094086) (lf 9463472261)) (node (lf 1279038238836817932) (lf 900819991971561526) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 21475369008) (lf 138002668584987) (lf 21475369008) (lf 21475369008)) (node (lf 794719) (lf 1130512371275055172) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3440993) (lf 8781623047872106397734) (lf 11476787339)) (node (lf 101166882275492) (lf 7084333429808762830864) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729259970569) (lf 1107970729880502284) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 96766150443016) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361882121) (lf 878287698908119056) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450129) (lf 8265006119719660945432) (lf 1450129) (lf 1450129)) (node (lf 16040845511) (lf 792718756635082774) (lf 16040845511) (lf 16040845511)) (node (lf 140753462198480) (lf 9530310670) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 47830836371463) (lf 864776894858919964) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076653869361651925142) (lf 7896107270340352737310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003799) (lf 972867689868099620) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105569) (lf 7674638250666331865110) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 15838576744) (lf 1543626759)) (node (lf 855771350710796430) (lf 1008911880586788928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 747682759421771784) (lf 1630403) (lf 1630403)) (node (lf 141302345490649) (lf 936857579513495579) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 112710479093899) (lf 3342697) (lf 7305793459875714990136) (lf 112710479093899)) (node (lf 7315218445) (lf 7379562399781945344016) (lf 7315218445) (lf 7315218445)) (node (lf 972891882211819716) (lf 1130511268139532302) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040911015) (lf 882780300735184904) (lf 16040911015) (lf 16040911015))) (node (node (lf 936828446616682632) (lf 918823943845543952) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638579221) (lf 6715398554930970476572) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513254010118275088) (lf 1130538756467507222) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7852564533) (lf 1153012773601722382) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532423) (lf 810734798842003486) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526455) (lf 7379562416274619760686) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061472918) (lf 1130517866820010022) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3547567) (lf 129753378816036) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3375389) (lf 114361021104176) (lf 548883)) (node (lf 10330573011789929414664) (lf 878307492130979886) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548443) (lf 7896107282434980642868) (lf 1548443) (lf 1548443)) (node (lf 14564270233) (lf 936845489918836784) (lf 14564270233) (lf 14564270233))) (node (node (lf 9739988966106397196292) (lf 3260743) (lf 7231916400593078714404) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 5829855753602429288464) (lf 15369281669) (lf 15369281669)) (node (lf 12027736550504451858498) (lf 698139315498287116) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892581) (lf 1130534362313244752) (lf 1892581) (lf 1892581))) (node (node (lf 9961376916589078724614) (lf 3449251) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11142328842871013457958) (lf 6641539518842936737816) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12249124496039062568972) (lf 1130493676355878932) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893035) (lf 9396092940) (lf 893035) (lf 893035))) (node (node (lf 29139004465157) (lf 819738699561877528) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759972) (lf 7527172387765978988572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1990867) (lf 14496235547) (lf 1990867) (lf 1990867)) (node (lf 135805995245751) (lf 17181081620) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 17181376568) (lf 7158066364012550996100)) (node (lf 7969822186296669536392) (lf 900818892459933748) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565801316508) (lf 7896107289032050409536) (lf 105565801316508) (lf 105565801316508)) (node (lf 1728667) (lf 1130511270958104632) (lf 1728667) (lf 1728667))) (node (node (lf 13490004101) (lf 3359063) (lf 891802893152731172) (lf 13490004101)) (node (lf 8486322024707295297670) (lf 7895909104260166680592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1130512367516958732) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 1130537662727225452) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480967) (lf 3539327) (lf 10671480967) (lf 10671480967)) (node (lf 4362477615) (lf 7379508360984463310872) (lf 4362477615) (lf 4362477615)) (node (lf 8707854107422429315212) (lf 1130533258775068692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 6051198666989325418510) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312389) (lf 711654505380560924) (lf 10537312389) (lf 10537312389)) (node (lf 11437512781245968695334) (lf 7527082316872943042590) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1098999269854691524) (lf 2097307) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 140753998905528) (lf 17181098006) (lf 140753998905528) (lf 140753998905528)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 13959495760) (lf 10000375941)) (node (lf 121506572181645) (lf 1008913531129298998) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194305118384) (lf 138005219033115) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 778271) (lf 972885282054144068) (lf 778271) (lf 778271))) (node (node (lf 15944059559947) (lf 3539297) (lf 7305793455477668479024) (lf 15944059559947)) (node (lf 101166882259080) (lf 8264925050528321617936) (lf 101166882259080) (lf 101166882259080)) (node (lf 57730333745161) (lf 698140415144149006) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 114358336749576) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389073414974177288) (lf 783715955024183312) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3557187603) (lf 7896125281440327368728) (lf 3557187603) (lf 3557187603)) (node (lf 1071978771065159878) (lf 1130511268676403222) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 140753461969072) (lf 135249460641806) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 100615582834835) (lf 900827138327379996) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 8265105202209998159902) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 1130533259848810532) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3187075) (lf 1153029266813255702) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 2097256) (lf 4764917767)) (node (lf 8191210140077751713934) (lf 918844288233209928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940561512800755778) (lf 1130504670667014152) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 141302345474257) (lf 1130522267014070342) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112710479093893) (lf 3260783) (lf 140749837238328) (lf 112710479093893)) (node (lf 7315169293) (lf 7527172381168909221904) (lf 7315169293) (lf 7315169293)) (node (lf 972891882211803272) (lf 1130517865209397262) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1108016365720617126) (lf 7969930263337716285448) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 936845489248239752) (lf 963859940119330832) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987412501) (lf 7895990175650529263644) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712333) (lf 11141341222) (lf 1712333) (lf 1712333)) (node (lf 2007269) (lf 8781623034677966864398) (lf 2007269) (lf 2007269))) (node (node (lf 7896026205551489900690) (lf 878307491057238046) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526453) (lf 7527172397661583638574) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348761) (lf 91269867831334) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 17181212708) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 130853695766576) (lf 1204357)) (node (lf 10330573028832560971784) (lf 918829992434565166) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564827) (lf 8265105214304626065460) (lf 1564827) (lf 1564827)) (node (lf 1558297153620230170) (lf 1130522265537675312) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 9740205143287027277828) (lf 3195211) (lf 9076590807967389319204) (lf 9740205143287027277828)) (node (lf 56628540203047) (lf 7084234350616960499728) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503794375) (lf 16845471756) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 118757658525784) (lf 1876131) (lf 1876131))) (node (node (lf 96216999387275) (lf 3391869) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221927) (lf 7526983234382605828120) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323589) (lf 828743699054944276) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 17181016076) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516071190675) (lf 878307490654584856) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 8265060165114212745244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 1269864) (lf 16309182611) (lf 16309182611)) (node (lf 16577896633) (lf 7305649324896429572116) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 13154189380) (lf 2483101701)) (node (lf 253979) (lf 963869282075574307) (lf 253979) (lf 253979)) (node (lf 12819292335) (lf 8265105220901695832128) (lf 12819292335) (lf 12819292335)) (node (lf 1843421) (lf 1130522266074546232) (lf 1843421) (lf 1843421))) (node (node (lf 13490135177) (lf 3277145) (lf 9076770951952484466724) (lf 13490135177)) (node (lf 12416589991) (lf 6715326490739862650896) (lf 12416589991) (lf 12416589991)) (node (lf 57730333745223) (lf 1130522263121756172) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 76974940848136) (lf 7315693605) (lf 7315693605))) (node (node (lf 1187857) (lf 112161125400643) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 7084369463003828371480) (lf 12953460911) (lf 12953460911)) (node (lf 14966988999) (lf 1130538756333289492) (lf 14966988999) (lf 14966988999)) (node (lf 16040960177) (lf 90169483231246) (lf 16040960177) (lf 16040960177))) (node (node (lf 1237015) (lf 783715955829489692) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 7379517371482252951582) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269451923604) (lf 792723704772952100) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 25502318700) (lf 7231862349700968775702) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 135253889826896) (lf 13221666949)) (node (lf 990895282651873420) (lf 918839882200645667) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231119024) (lf 1130481580922486792) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14967038111) (lf 1130533261996294212) (lf 14967038111) (lf 14967038111))) (node (node (lf 1946296333) (lf 3260771) (lf 891809490222497840) (lf 1946296333)) (node (lf 11745452171) (lf 7527082309176361648144) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 738675560569667598) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 135249057988616) (lf 7986864231) (lf 7986864231))) (node (node (lf 79724190736521) (lf 810727102260609040) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282405043) (lf 6641539521041959993372) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065127054) (lf 1130517865746268182) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7986896947) (lf 7231862345302922264590) (lf 7986896947) (lf 7986896947))) (node (node (lf 118208171548823) (lf 963859940924637212) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542169) (lf 7527082325669036064814) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441649815) (lf 792724804284579878) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 91270471270436) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 135255903092846) (lf 11208302727)) (node (lf 352291) (lf 1008916274136809539) (lf 352291) (lf 352291)) (node (lf 13758963909) (lf 1130512367248523272) (lf 13758963909) (lf 13758963909)) (node (lf 1153045214564942032) (lf 1071965573368102982) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 918820095555379338) (lf 3482023) (lf 972885278631592004) (lf 918820095555379338)) (node (lf 1351139264657915916) (lf 8265060158517142978576) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 15772262603) (lf 137998239596558) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 81373255860236) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3422740499) (lf 1008913528579162128) (lf 3422740499) (lf 3422740499)) (node (lf 64324987297813) (lf 7527082315773431414812) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843409) (lf 16845766704) (lf 1843409) (lf 1843409)) (node (lf 2023543) (lf 90169885884436) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 900827138461597726) (lf 1253401) (lf 1253401)) (node (lf 1515701) (lf 8265060175009817395246) (lf 1515701) (lf 1515701)) (node (lf 14564384969) (lf 1130534359494672422) (lf 14564384969) (lf 14564384969)) (node (lf 3375377) (lf 108862791794726) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 107764488110136) (lf 1204359)) (node (lf 101715094462601) (lf 963865983540813870) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056371) (lf 8265006136212335362102) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 1071953478740197424) (lf 2056413) (lf 2056413))) (node (node (lf 10268778631) (lf 3457357) (lf 7969822192339821985828) (lf 10268778631)) (node (lf 10847144912192639614982) (lf 8264825971336519286800) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127007083520135) (lf 1130494775330652172) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892515) (lf 1130537661385048152) (lf 1892515) (lf 1892515))) (node (node (lf 9731956871) (lf 3506557) (lf 9731956871) (lf 9731956871)) (node (lf 131403384938639) (lf 6715398552731947221016) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 891797948303196180) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960495) (lf 7231862344203410636812) (lf 7449960495) (lf 7449960495))) (node (node (lf 12147925139) (lf 918817891967852568) (lf 12147925139) (lf 12147925139)) (node (lf 65424767508531) (lf 7084333437505344225310) (lf 65424767508531) (lf 65424767508531)) (node (lf 14832836805) (lf 15973179502) (lf 14832836805) (lf 14832836805)) (node (lf 17248985305) (lf 96767089967126) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 114362497499206) (lf 4630618117)) (node (lf 1302683) (lf 1008905279020490804) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 8265105227498765598796) (lf 1581121) (lf 1581121)) (node (lf 1810589) (lf 1130534360702631992) (lf 1810589) (lf 1810589))) (node (node (lf 5033287691) (lf 3539291) (lf 140748495061028) (lf 5033287691)) (node (lf 11879620745) (lf 7895918111459421437968) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874309) (lf 1071941932861472780) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 7305586267904576503816) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854089) (lf 684626312694005776) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460911) (lf 8264961083723387158552) (lf 12953460911) (lf 12953460911)) (node (lf 16040730767) (lf 738675561106538518) (lf 16040730767) (lf 16040730767)) (node (lf 17248919761) (lf 107761669537806) (lf 17248919761) (lf 17248919761))) (node (node (lf 47830836387863) (lf 810733699330375708) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 7527136360068471586846) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587159) (lf 882795697320525860) (lf 48934106587159) (lf 48934106587159)) (node (lf 25636552814) (lf 8781388851895389683734) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 1006706695) (lf 3277113) (lf 130856380121176) (lf 1006706695)) (node (lf 10551960965571011592206) (lf 963875879145439267) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 10402988040) (lf 581699) (lf 581699)) (node (lf 193520556818520) (lf 1130537660042870852) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 5167489029) (lf 3211625) (lf 1153040263674527792) (lf 5167489029)) (node (lf 3288686605) (lf 7379517363785671557136) (lf 3288686605) (lf 3288686605)) (node (lf 119311039013061) (lf 792718756098211854) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798631) (lf 7305703361494888349704) (lf 7986798631) (lf 7986798631))) (node (node (lf 114908697059465) (lf 864770297789153296) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308953267) (lf 7526983236581629083676) (lf 16308953267) (lf 16308953267)) (node (lf 44535388905489) (lf 137998776467478) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 9002749776382260445198) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488019) (lf 1008892084880957468) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 7379517380278345973806) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061571270) (lf 1130511269750145062) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326211) (lf 108862657576996) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 6789149506826970382372) (lf 13355835527)) (node (lf 1400995) (lf 1008918473160097827) (lf 1400995) (lf 1400995)) (node (lf 13490495621) (lf 74773770231816) (lf 13490495621) (lf 13490495621)) (node (lf 876645) (lf 1130538759688732742) (lf 876645) (lf 876645))) (node (node (lf 17043571204107) (lf 3277173) (lf 972891875701358672) (lf 17043571204107)) (node (lf 26941189349391) (lf 6641530511643681980440) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 1098963530759962638) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 90169349013516) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 711652308504789016) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 7379517370382741323804) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 13154607172) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798647) (lf 107762072190996) (lf 7986798647) (lf 7986798647))) (node (node (lf 31337759301641) (lf 963859941058854942) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526425) (lf 7527091336166825705524) (lf 12953526425) (lf 12953526425)) (node (lf 14564384969) (lf 1130538757541249062) (lf 14564384969) (lf 14564384969)) (node (lf 3277077) (lf 129753513033766) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p43139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49462c685e2a49f1d6436286a8a49b01840e580050125492e1d5923a91cf21b447386f28b931b742e48492a493489403288e501261fb646087ec87971ba403c84a487930f2420983caa48f011c0ab9202a35f09cc8d7523b84ea48ea922c1f103de005c09180b8a48709d41d1829f239a1be2920c835247f24243fa523d802e004c0f5523b8daa01b414f523984ea05cc0fd83a1053e072c41b880391e2200a1cbc28b03660e4e1cb840b072548de11b86470f82444c13052358caa12542ef523383ae195c2f14f85834a18fc2d946778aee194433b41f383e63df4103902483e708141058f8483df07cc00f81eea46341f47f783771f1d48be32491aa9f5313d42a84f739ee63e1481281fb1f513dce9178f7d04063dca917c20903fa3e82305c179036916162c2860b0f8e19e2916c0db234a1c54915c2f524532474420c8f71081489e2ab854f019204d2912c6d30ded488e1698310a4431b24148459d8b3a18d290fc0c101e14876094802e855f10e421d82aea4371b240d88290a43310dc1e1521782f207b2890d1210621485643688e6a4271b54908c071241f1bdc906c7cf11b9482e3e48750a41306c41c85207818204d2902c6550c69480e06080f4a3830d3420391c1122944ee11f913b0c6948060ce91f0a3ff09f48fec6eb055d47ee30c861d0a9d19ee1fe845684d7196413546798cf6186433c51f9925e21ae203887b10d547de1d891f59252215e4878856a3e718fc2d69106a3e318fc8835169887645a212bc23d04ad47be1fe844ea3db194c33951eb848608f407951e98b1e1d8247dc8df122623ea8e5c0652395479e1d1829ea3cb047c0b651e38fd21f3e3e788890921478601086a8a3bf1b84248c45f0921477622f80710925476e41588ff91e223fa8ecc27d0dce1aa28ebc29f23ab44a43f448299052474e48987eaa3a31bd48e7c29d239b44a446e48a9918222a28e5c45f092202448e4c88912221fa269ace4106e234d28e3c0730aa1471635487b30eba18d28e1c40710de4706492886088e3117423851bf88be123a8dec911111146ee31086330a5146e603a80b8a36f2a7454a81c9151d46d622e86b1097e11c28d9c4f50a5146c63288672a35f0dc435980410511216e35884c30ded03ee1ec88311222216a07bc0f7002a03ea8d6c56102a144ae21c912aa357464c32f51a98c7a11dc29451a7846e06f413051a58e2a1eea8cbc645232b19848c9c4472323232c4668876a2db08fc13547d38fc6207a136c6210c3209b222cc33f0e91115e22c840908ad1f4600887d30fa1458e3308f338f8620be49188c29017243c405400980c601940a38145001240fc8068ff70562465a004c14700c2017c0048fa70a763cca044c46722c500260a3806500be00240448f4322da414a044c00900be14ec29c8f4a801305140a3808900c6017c02e8009000246448078f431ff20c548b3904f076a0ac436790231fc21acc41786f72066237c3e9882905120dc41b98f830b5a41528c8c05f232214ec7a35191a3220224031805f23264654233805d0dda459c1da83c10a76469425285d70e8a1eba8d2c4d3105e3cfa8d1c59b0b4e18d28d0c6cf0df10c6606383190269460600580012301467e31e852ca33b1dcc3d6519b86ae0f1242ed18310b922de48888dc8fb31f6445b85f4a33305e40f8485f91e2217a8cbcfdf05de1d0c82251958a763ce28c9c145028e019402f833b22d546460a2814700ca017c8b5518f88ca09ec02c802ea31b163431a518b8c7a18d2480d1870ded23a648888e88fbb1f74480518999fa33ec31a5187a306237a8c2c6c900b2122a8c1c9131051458e2eb84d9094920be06d91628fc31f8441740cb8486032a8c0c6b10dee454c239517f91e222da8bac53b0a720c9a3f3c8250cc21f9c467481ba2ea206a8bec71d064d45ee13e82aea2f305fc0f5517782f207aa8bac925118545ce0d7819d005d45c60cc81a9005d095631f8254a2df18f42d8516d8a7e152c81f516ba01e3cec29d900ca2d3196411f813304d9456e11e915aa2cf09f437682aea2cb10ac22a51638d9e455a8b0c60f2205456611e91589107064c44187ff91e21ffa8afc91310fd22be49288aea2bb2044462483f923220fa459c91711891f8e3f188b2916b22d44668858a2b719048acc42b04ad20b644288c11059455e00580010d6211c48aac6f722a721fc48988dea2970cdc8a5491b90a2243c48d51518fca247a8a7c1b3090a16e28a6c9231229452e1fd844ea2930fc48885147879a106c195514581de095a8a1c27f0502109a8a0d135088944fe43888119232204289ed135088544ee0c0826a909f2464427513988d211ac31a5137830a1d8c2d95135922e21c2899c42d2263068c883512f87d208c2896c1ab046544ae11f81d504d544a64888830a24f0ccc2235125820e3cea891c92f088621e63f3887891a31f3c468868ca2431f0c88fc92b108f23dc4234845924a211288ec179005d446e11f826ca23316342d949179232245a88bc86f222b249440d5113925a208e46688229247249449143ef87de4446214844ea21f1a3446e891111a14436491892510dd442e11a832f088e035c43b824b0fcb1f9440b510982a21fe640889190ff1095611e81a504a9441e11e8254849308d41245105846e19241305103816e08ca880c4fb0a9d) (q (ReplayFast.packedGroup 6 0x477c3708303112620ec14e52ab80d61b4c259925ba4b61242953c7c908ad4a8e35686f2a4df1ffc00850b780d2451285acf5b2166421485b8069216a025a930c1ed03e210e490dc659223542d636a80691072224485a90ad0966124285ad12911ba20d447686d5094a1b9490d90b4a49f1bfc952524991da1c8a922c4c9096242ba921c6ed0949486e185867ea3a31194955455789ae155a8a7c07b2489451636a9242924b12ec924491984f6486a489c6d523a1244636a91ce921f1b5437c490b8daa4b9a484c23f25c523de36c926e91e3018c95348db80e2498246cc4652609235e25b92bc91ab017c96348cd80c649c2465c465249d172603885c8918301c495148bf8c7a453a12ec23704b9098e11b8262917b19048a2428984e60a22125c2350495091e11a824688df1174237447588ba11d2130c23704c1097e11b825e854309d4150429984ea0a62249c45f09250a7613a829c853709d414d487b89864bd2412c87b1049206643d88188ffb21ec3fe4897919a225a450c8cd119521b646688a0901b2334406484b90da212a3efc86d0fbd1fbe43687ee90cb230443247db91821f6a448c8c11121227e47b889e912b23dc44a47fb91ee1fea428c90f10a121a648c8868909324644244899924a2262429c92510a5162e478858a8faf23c43eb48bb91e2242a279c90909e5229e48488a690cf244c433435592220d523e6c9110f991a3646d868c9173236434648ad91ae1a3244dc8d50d19185e45f8616913322e430b4897917a185a434c8bb0c2d162e456858a89e722642794867912e13ca432c89b09e5101e434840690c72194203484d90ce101a424c863080d0d564248354909721341aa47d790960d52008c7d700211f563ea80108f9b1f3400847db8fb600423efc7df00214a5e11e9296a50301ac94051ed8c7647b2939c07124e50f2e23383ca877f12e41df42af84fa0aba910c27b244147a63d991e8a3bf01c48ef40898106022218cc07d0631060e12081828ec31ecc3b042db84fe0b6a128c23d04a1094e11e825284b308f412c429184f60a42384c7b50e11129623384a486c30a041b04269847e09a2137c23f04dd099e11f82668917119424552b38dd24aca8b3c08522cd46162329184a60f1b5497453058a32122a981c41b082a0f1292dc8911182239437c448f8da6117c92d848ea603073401752e989864ba297fc6d500d2239c04b52fd87d607ba14fc6d504ea4b9414f459b8c3a15522abc04d08ce1b1424585a70b36155a97dc72d0e95222630b8407111222f297cc4c308e519fe391867f0de54bde396874ea5eb010c23952f3836a009407852f18da24b9492552ef89ba119c2ea83ca916f186430e855090631b4c41888b724494a163609284902f205c2038889919a21a241dc86d107520c613a845f1062222414f8493073216ec0f847f592121fd408751cf84ea468418291cea5db13d429651d184ea0c148e845e78da6179a975c6d324194ba6021885b24ff454c2394805a4fe2012973c09725cb473437b52e384fa0abc13352e18cb213d42a752df8d5e1bca239c45d0d6211ca96ec27d05954b2603186f725764b322d4c45f259116762d4859ca5b709d4185829ca5b3117423952d784ea0a7a948c2750daa4a42937c27525020c2c93752d58da6478a969c139012147f6040827d078247f2968c6d309214b3e33f86f4a59b00d41038092a59704ac01752c98b86124a92bc27524ad4b1e36a9270a58b031431a52c38d624b0636786f4a57f051404852bd8d5e489290ac7ef242a1bd295dd2150fdd4ae60b981fd03954ade8ea808ea56b152431a52b388ce020c2ee84a4a5631b5c957c6ff11a71c8c34688eb1226234a91cc06d24714ab631e85b2a557015c24585a90aad458e48588f111dd24363239162801b1b5c37f8783120a2434489886d11a62014346800d0395155e27a86348aa7154c3128556a5531ae43b452a7874603ec04b47f192221fc2476c90911d94a9639188f5907621b447a4861924a2184203527184ea49c2930c5c308be1b8493092a3874249ca950c223253f012405c526b80e249ac93945b98f1a0f222dac5b50c3616e2947c071251d4a76038809724d749ac41d529b8f1a1792930d26109254a66088923f11194a5e31f8252a52b18ac31285de900324444005293874a1e0a948c3a1053d4a16232805325094a3e36e9261012d4a36032926da4da024a945c4f50aa9025e13a809684d709ac903528982e6072a34ec69d250f1a7c01745c988be0eac2e4927324c3498444852858a46122a941c5210a2618d2940c6d9092121fe489887f24a90efe03286dc87730ee41df8426a4ff21b448648859226234c34647dd8fba221293ec783120723e44888902a3cf09d403180978dbe479a04ac0950002025a8ccc21b233149ee37091caa4f3204440e527785b2109a8e9d1d310fd49d601c9254a4e709d4370829ea3af09d40ff83a123ae0252938c303053949be4489261053949b63f7926b90da224c8ef46dd88be1b742e08492a4d3239437b48e791ce20ea933c3a106ea03ec91d52658daa0e8491d91cd24b9498e8af888a8bcf179c41d5261918220e23e7c7cf10f9497e29180f4a4bb1ab437b525b8dee49668de88dca4af0c1414e525588ba1ae423945e790da224c24845e58bca188c2f352538bf6) (ReplayFast.packedGroup 6 0x420a127cf211dfa0b0c84d86b11b7a36ec36a8067016a129c37b829f25e2237c46e8399214a457c89491bd259e0a748ef8f1d0616427485184dd12761ba42a08547049d3bf603384a71df93c8616184a709ae3c8437d909c9e43019c77ec7f5252104060808f369df323743aed1bd23bd040615084a71fc204047de8fb10eba3ee48ef91bd11ba1f3e25386f88ebb3ef47d886d500d20b0c69f8d41016a129c26e84d71f763f0c7db86e926464ba442d83991eea237c8af8fbf259e15042a38efd049f1d7412786348ebb1d743c8424f849e18f407b410182021f3c15080a3016e02d405784a71df242bc843926b073207c40f780250cb23ea407a4ef9894e3be478fd30d21053c6692c925c9df3129c7ef86fba3be46f437d41018f9e0a8405180b7016a02bc25384dd09ae040249dd0a10daa3e52080cfe11fca04047eb4893a2be05c646f86f8820309d403486d5112642a422e86b126460e640f8802502e205e47cc8043127611c443e888122521f34453856702020a7249dc4ff01e9224e36a80691fba4c8c974839903e205e47bb47f5a2521bea3e7c2c30542028c05b84a71fc2224c7928f270fea3be449d90830f9e420249dc275247e24ec22e90a69df33c8478c8f1f23be1ac48de88dd244924ee05e8069263a48fc853803f26351fd625380b71e4a028c05a84e31e4624ec10487f51e423c6477c8179262a49aa3fac13d017a3ca48418f9100d61b4c2489217111a096c3fa4f29a47e3f7a793d09d20fe48fc78e4f23a15a421491f8f229e4b42bc843923f1e4924ee49d8f211e3201ac94786d323be23dc9358f2d237a3ca41cc86e311ba07c446b925d00563cac7938703119524ee09e893f153a24ec8448069247e3e5c0bc81f107320a7c35785ad21614226841806b0b821b4c248908b237a423446e879311ae42227cbc0bd00d248fc7cb803b264a0e640f881710fb64cc647286f8a64b00ec98e8069017a04f496b88330fa205c40f6825b264948fe03480bd027a477c935888d073248fc0f7825b021d224e16182a1014602dc05a8fe109ba135c44953238d620a7a98dd2cf10fa44a43e692d702e24c561cc81f0a61f13d48d4489391264c247bb8fdb04123f8a449d33124c205e40c08fdd0b6218f49998a9a85430a84449807724864c3a988c19f03054b9e35786f6a59f00fc98a489391263cda488c8dd22524b5a449c9110542224c98850b78ace1bd427f9358912724441508893058642da84fc6b11225244644982a100f24c9c1e5909f05862442920c43904dd3efe7de8fb11f7e01a4185829d106a44a447688dd24774b3c39142a19fc20a8491d8f5300ee490c991523b91260a8479a8fe124824c8c7ae931b07961b542d08f611ebe0eac35788e724750a86150807725ce3f823eac7d502214cde3968552a63b1b5437090aea5c72a540df8ae285433f8415092e29f830c0c85942a19fc2224c92082a11f824902089c14302253f063d28fee9f6b239c14e42a1858e4d3c03c83cb264e129436682a10b42168c98e935303f63dda150cfb5269a3ef47d88fbf266e1684034830b05423f0489486af264149069208fe0a16f3f7c7ce8fdb216e3f5a9aec42b220d4d6e21a8266a6b31aac24553578872099a85bc3a124d5427e85b8fda9f2b426c7ca90a125d2427a98cc3590305244698c80671fca3f5c7f489111fb14c667de8fb11f7e4c647d9535586ba060a9a9cfdb1fca3f5c7bb92671fd54d463208252a69f3f7425f8fe48fab48fc3ea534d9f7a12fc7db534b8b6218ac29447cf8da601ac01f87cf26294d2645388809f873ef47da8fb71f863ec4358806912154d1e4128616a68b122c36285b28df7237437cc6fb0cfa1be29a1c6c125d94d0627c80caa67f370c6e28634a28f10dc8a3533d88360f3299dc5ad0f594ce632c8268a66f0e841d18fc2a66b1f6c41c53338a0a3bfa998cf37027a3bfa449c0751126005c0559260a65f454c994532da39a4ca2992c069021e48fc41a92d724e61b54857531fa6521ac4021930591be42d68af92d8912742d403a8893044202e4930802502f24c941a3816b260a4c7c15d8f5521424c3484e52c780d24b1a995c6d505394ca635886f4a64f1b94252532580ea224c110926102f2009405c90b51fc24c740b59305263e0aec85084b321394c7e98f82c6a6473d742598f58a6432374379531f916e0fac0f7865922363ea4204910701f14c16930818102f21294921868f0dca4c14163531b9eba12fc7ab530587d61e8c0f786590aaa187427a9304912742d498d931f1fc2224c7ed82bb26214c7e85a931d85863f6a98dd0b500ea3f8425292430dca3f6c16192411fb23cdc7f28fd71fd24c660348910a4833f942648fe2822701a4181829d2482044a98bc2df06ce212298ac50523694c4e3d887590f5d4c4679b8fdf1fae3f6441dc06b10754c2e360848aa16b42d4985930f9e6e3f947ef930d80d6496e369925aa61701d495992431e6e42de7f28fd7216e3fb2984c17924c14c1624585b6a5eb188c3158550a16b3f8485a8075044202e41a383cf058e4b9e92192e291f71b443a986f311f61da2971cfe509663f7a85ac3cf00ea3f8485a82c72486224a85ac0750572224c95990b509923f9295ec0e3005d49163e584568ca7194c88d50b38222490414e4893a48a42b425990b29077))) (q (ReplayFast.packedGroup 6 0x44b29ebc35707214f56312852ca7a744d43dc53d1a27a1ee29e7c777036e0f229c5d1350f7522d645a83b08a174e2c28553cd876247d68fa87c08af31f1c2bc53cb835616ca48dc91b0f714f26362848a8ce719442bb8672a78f248c3e153c58e5a0c8a9e1c59103054f0638587baa77f068c1c853bd8b1a17829ddc4a10d514ee63b18390a76f1f241ff84568af315e433c53b583560e429d9c07d005d1f2e31d87caa763247c450865ca75f0fcc22b47cb8f9619da9d6d22905e54eae423830ea73b1e041a6939ca75310c41f384528ca710ec32953a78f82444c13153a5831a092248dc91b06f94e8e2c685aea74306c4883539f912e24b29ced1f90f894e6e19e8433064d4e661728848a72f1e043e05395869a21829c9c36d05ed194e0908652a7230fec9c7c34308ad4e36090832690132024106538b90da247a9c4c91d113e1432404c81110114e1e02b930aa70b10c41ed9110a35b06dc3bb83c69f8b0a8c1904edb81b6041c1988263235a3afe3fd88209d7b3f1475f807100de3af275fcfc51db601b475f4fc580c2018c0328fc4a393018c25c86e10126472424953838432485a9c0d29106e62172854c05f027e023a414c205215220a404a482d808a4a444169254a23b01ec88e537f82f2463a9bec6e1053905ee0bd83609ebf01f47af537b8d6600dc3f587e9230644a4144932b26f30b4c9bb40098126002404a53778daa018c99592d7069a0c44423884ca6eb1b547c952f9806a4b348e992f8a6e700e449253718d92137c46c536f8fda23949b6c6d50ded4dae36a885aa6d3218441e82f4a6cf00d426292d8a6cb133437c53638d760ddc047882905114d8635e8f74a6bf195c88d475b8eb60d829acc85f07b14d4e45885caa69f00d41028924a69b00cc9a4d31d01214cce4388444a6631b4c25d8037265f1acc2e9532d8066472a16dc2db084d1c1e38382daa64b00e4049531d8fda4cc2960c6b325814b4e019805f25a54c6e2eb84d524854c5601986cf028e174e90a80908ba3174c2e886349f6f3edc144530d86164caa48cc91901e14bf626988d8a5e307e4049520f8d9e483a46cc05311b14ad62a192b4a4af1b6c92b48cd8db62332948c37325214b8e35e8470a17b1b6c019813921794a6649087bca5231aec14452638db200cc0a391caa4b713dc384523f86ae0f1a42ec85d07b13ede7db8192a4771b6c14e50bf8db6018c0a090bd861642ee04891d5053942de25986f4a16308848dc50af89fe12449318470a15b455423850a580d24292855c07302ae088405c50a980860dc414450a780da0e8496b50a5817a04ec7e050a380e21b5435884ad241d423602284ad211a0a2284ecfbb11bd426e1ab8437078d425e30c85e2a12b07440c1509187f21eb2847d271239a216a846d18311be4892845c58d2409422631e92ec8fc3011435e92d906e2221c3f082888df712dc37d508795e22a640df8aba911f16a42e187d98fb2223a842c6d5210746bc3598900a1031954945507f8d663f0e8d78fbfa306237c3794fbd8caa177a7ddd18305113ee632c916c9f6f1ffc4154fb3879e08b27d8c3a126453e660d1842d1f2f19048834f95808a1acc37a88df22be11c427f92469f271acc37b4f918daa4ca27bac04525b13bf636a8efc9eb70ed47ad91669ec721247b0c855076114c603192cc8a5714ac30e8530911b1b4c2598491111a46f445388dd216d3d7e18f86e78dce45ea7aec02f03be04d27adc2a3026607ba7acd32f259d3d5e21c83c68a8315048df45a980de16a21f2c3e5089d04060808f3681871c140614f55886211427a9c84110993cd632f886911893cbe0359281060e4a62796c2d90d513cae311862b0aa93ca636792e89e4f17143c14f2591be1bc2791c8a30acd3c8631486330aa10a86183872282033f94080806b0542129c92d49098d9e3c8a080c10112123f7a061c0c305b5242615084dd1fc504067f28fdf1fc23c8408082a109ae1bb47928077094e0aec05a81431fba3f6c7f786f911be23848af88a710f6159c7bb850326123f9c4848f9d040646dc39982a31fd20c1c5484f25816e0a82790cf2102013c8e45188a711d2238491d47f5a59e14143fa4f2185723f6278fc43508a93c763b985ae9277140c8da47f5a692159a2a0d17f111d0ede4088248849f103412b411380da4a42080c2a11fc2040412784a71eba421c84a883b215e135c85582c7016e02d41db8fbd02261b7c85e879b217d044e0a1806924e2044c7e088330006457c92a90bb0a821e5c85e454187560fac97143b7a10e0b1c05180b709ba135c2a086df217a0edc8cc87970b6915067ae9087212a0b1c089825b25f9093e08082c70542093c25387f51e3a019c49d85408feb129c26b87f51ea63d5c35892f11ec21e6c7b147f59fae1fd484786b125e2425c3cd9098849f040412782a09dfb4cb4963424f858e129c1278efd1e3b3d4c37d8f589dfb3c7c49dc7f50df64242127c0a3094e137426b824f1e6a3d4c7ad8f570daa1ac49748f2f23320e648c0829e849f3f5c3fa9093049e423a3fac7f5258d093e36a80690d62216c974829f11ba0e6489492c71f6646647c941019fca040416182a1094e093c7a98f5500da1b5494883a11072224414f84a70d5e1ac47af8f570b42135c7ad85a91eb1093e08082a11fc2093c7eb4541a4b6) (q (ReplayFast.packedGroup 6 0xcc120823d04864b3c2828f59110e29bc5c786d30fde00bc145800900aa30340c68d1e8feb317ca5f8d7518b252cca4d82410c4218bc12184670fea0ba46e3827b231e00bc02a85b08feb52fc6ba8c5918be52cca4d82e91ad652cca5f8d7518be3164a4d94e329be0ba42338241048609ec8c7802f00aa1fd472c8d1b1a7e4682350c6a10e3534fe01988df11ca457c3f68009298a07dca6a8d3e8feb119c01987f511be23948af87ed29ca4b3c00494c503ee53546aa47f5a5861fd474654e3a9be4c74a7154e58482090c13d918f005e015469192cf1a3534fe12082431a7e35548c792cf1a99538e019800925a602440fb806129aa152c667549ba9be32d4a7194e5193200dc98e949b012207dc03094e8a9cb538c2338241048609ec361918f005e32a40188055191e5394a4d94c503ee53a6a6a8c92a9cb1fac3f6915f11ca49549619329198632fc36886d50e06331c64e875923b1538e1208243195a538c3698065231e32a401c94aaa9bf052c0a28cb0a967317c6ba94df2966051464a54b39aea18cc31486210c5e52cca7194e529cf0ba499f54e58066527aa71cc99195a4cc60329330a96752fc39a82410486463ca718ca9197e32b401c92c300ca52caa71c2430482463ca728e591cee1b4ca7154e58066090c120918f0d9e538c8e58e44a9c700cc99488e50fda538604880651b09537e62f8c591b2252fc39a857b0a7613646ba8421082e107419394dd159252a4376917b248602242ea83c707c60cbc57354dd827e051464654b780e2244a6ddc0bd02763cba62ccd750482090c62c8dbb18a231c48c78c629b7735d46dd8ca9296e1be2a6dc5391c8952de0a2803311ca1fb41748009012236fc10580631c5a0acc6ee4dbb9aea090411e8243231e36ec64c86b3006e1be446f88e523061fb4144949b06c607dc10082071926323ca4ec0570c1536ee1748145048609048c7931d0066090411f8009012207dc105820100c636ec69f94b71b65526ea4d80950012052c6584c5998b235d2636c0650925316662c8c67912611ce01c847298b331646288c6d293a1b5463382b318c70ba4631549d807e1ac4a4e4c598d62316437b88df11ca457c3f694db18a200fc96c4c5982e21b5436982410486457c43d86f911ca1fb4a6d8c5118ea319c62c82e904fa318c02a8467005d536e01c820b012a00240a5949b1961536613d827d058d535e232846709d55356120823f0bae07b26dbc6b10d66381c02c8db6a9a71b4437b54d18d82137ca67c5170915533625f8f58a9970194a64c20b01251a7612082430d39531e34c871aa97f35d4a5f8d9aa98b01840fc808ea987013402485b0a98336142568d96a97f0bb464a54bd80ca1ab425d86d30ba5474e23891d3012152ee1da923ca97314ec74654b7876a07aaa5ac64928bd52ce95d8090a963061c3ed54af882e107425384bb099a133c7228e491c9e459c92186ed011217541e354ad80ca52ae04892bb265152a6a548307060637d2a54c6330c5218843178cdb060a4622a53c0b509d152968ea8090a947135c16454a1816a0b22a4fc6d32395527698286f4a937024c8548065191a14ec65647d98b821f6436e549981c2092aa4bc2a307d20b32a4ac1ab07ea08baa49c401045e015416754918e2e1c64354548f8d821afc2d7548da2821eeaa45c6570f1a07a42f15489875a1114a43c85710e5521613f827d0641520e31f80c9018218d42088256a90307840f3802ea8ff191c11a8868a8fb16342fb85b0a8f70e2ca1e547985ae0c9aa3bc46508d2149aa3ac4390cae07a48b654738872075413354718cae075c134546f8cae075c8b6546d88720794133546ba8a2457432f5469a8a2519e8ae8660a8cb198c0a887fd8ffa233a24dc49b09cd518e0778258a8c318ac31285e2a8bf098ca2ec81b0cbd513e19d944ea8b717eca18545992464454a0882630e3a03f42ac54578b1a195424a85f7246a1784a2ac777036e48daa29c56f2515514606b824aa89f0a8c192544d8d1e1a6438d874aa897168c2945449a21e1bd2a23c4a3005d4fb6058834727d951160d18392a86f0cbca1b54438af65106058834702dd50fe2b891b2a87b1b1c14843298caa128c2ac432586521054192543b834a4a5aa06c42d281950e6092872d06820c9a9d8d3b1234950de16982f4a86b0a8c1e454338eee0f12a18c1a50b6150be151942da6060c8aa15c8790c2d50a649487c0a84f44343e0542581da094aa11c8450619508616983312459507e1fd941aa83b16540c153918f924e42a0dc345254d452e219914aa82f10cca0b541989463ea233ac60d0ce9505e19b844e84bf193c3c0825ea82b10a41f88452a8274acc92183c4a823193c3e1540f89fa032aa06c1a304a14ee60c293b8a8170ed4040917682f71d7c0bd425f83921f14889825ea2fb03f48be54098866501e1f98452a71f0ff49c754058f924ea2a01c42b23e150062b8816aa7ff0a8c19153fd868a115a9fdc0ed22b54fe6219833f08a94fde38a87bca7eb18ec33b53f389ea149a9f8c57b02d90dee20182dd06f54fbe2bd872d024a15529f6c401059d4fae149877707914fa61559218a7cf1f6c45c53e58ec61ee233bc7c70ced4f8e30693e18f8e4f7e2bb867887cb10c41f2524587fe49129d7c7c9275d4f761f1844ea7b702c411953d98162) (ReplayFast.packedGroup 6 0x32746f08d431bea00cc3699263012237943f487ed237a23942d48cb129a237a22e4c40f022201f43f88d9b021a31c4646807b00ba539436a8cb9006632846568c930b9232fca5b91d70d5e32943cb8cc299731b54207805d29ca02443f49129265632e418291cb1c1532e636a94e5239639da646c40f00ba539470c8cb91bde3a940198d0c98e3103c0098cff18e233ec7384c71897636ea2e4ccb91926327466384bb0b911fc63f8803319291fc6a72840f00ba0434088807d1b361cd43f880131bae33ec93d8dee8fe339c46568e69006613349a44111821a103c02e94e51b3618cc3148c71191a39c47058ce9195a02f46dd92d30fd21fc408883071aaa39da6ddc4cd1cd2129c263950d1c893236207805d29ca36ec25d86d3265a1b4c25d8c8d23c6389a6ebc6d3097653948e54dcb8d6211c26ddcd9b1c3233d465c840f002633ec6dd8ea5021a18cc3148d558e6a1542638c10d18e253747054c71a9ca31c46cd810d19fe527c70c8dcb05d232e267fc40f002653bca6e84bb19f733ec25a8e8699f712ec25c84af1d2e534472948cda9de382c70c8e1f0d9e472a086c40f010e021408682c8844b38642638e06821b103c03f808501060174a7280871b360b3408685391932089470f8e071bae337c70c8ca1098e42f2112c225119a33ec67a8cdb213e3392466ce270fd21fb489488e5196223544668ea4996337bc6fa92c31bb93266269950c844b366c253950d193232c467f84c71c9e37746a6822511aa346c41c87ed298933fe6588c99197235746f794b31ca602f426290be996333d42638ce4821b021c2078085059a01fc041805d29ca388c67f810d19ea1334676410d810e540c2668c63099e35546588de51d0600cc05e83030b46043469187e92989540e65c8d5d1bde52cc7438033017a132c85fc10d1d2e1fa411294c51a5533fe03f8083010a017467f8cb91aba33d46f794b32a0533fe03f86330c5215540108d9b0e061b0c01186e50d5201fc041808500ba42fc66d8ccf191a1b5401980910fd21fb489488e524961bd468186af0eb233fa85fc0851c4e1fa489492c71add389e9698c949c47103c03f8085010600846cd8dd719be38646508d471c1e1b5401984cd217e4b4c70f87eb0fd21fb438186e522be44a447292cf2496381c71388cb25ce388aa87c8b30f75543628b9184a55337941818cec8fbb1f74954550b83ba08b218ac3150ab147ae28e91eaaa13055c0ae840eaa0f01cc7905505840e24927dbc6bb06ee3edaa81c03325a602f408687e8892312bc24855018482090c13e8085005d53fe319823d0c42090c07b80f100a6149aa7ec1ff012953ee30284eca9f3018c04854f78db6533295bc24104864ada859c30b0db642ca086c2750fe244a414e8299021a1a1c0e187cca65f133436a932ea9eb1cb419354f38c9e098aa55cc6329563922a78d117088953be70c84bb1c15393e26384cf1c9d53b64388440a9d713343599314a9d3210443a4d598be206fc6ac54e7a5764972937c4b524c548463579210832749bc0c951c98402170c8e454e5881e35d464a813b028a334c0398c5ea97f5394a5f84ad098639b2a72ce451ca612dc72754bfa9ca39c2207d4bf081e1cfc6d754cf8d82013427094cea98353046bf54e589563a5aa71c4ad0da64ca2a6fc02f08ce1542a4dc4670a9d34fe0ee8d3e881f35d4207949b1929537631986290c4218bca738caca96733d41818deea95f09041218465009a00baa56caef01c22aaaa4dc2e91ad54dd677c9374a6c71a9438d440f9b16090c120918f0c661884294827b081e012c01793631aea3254121824104f6012c017918f1afe052428284a912d602d4537536388ce361295bc27b009600ba7e0c421082e090c11f81350a960c8a6e3c12502d134fe3c683c69a1b02448ea925699af018c95b9256995314ec67a4225848208f402a8383044a06d2207c40f1b2d326601980391951323e36c91ca98f301a47e04c7587c20e42638c03700663262628c4af18a1315602a947a98a314e473847f58b7631b2207d4bf081e1cd43fa4a198a72286426384bb29b5286663a84ad18e11fd63fa8d750482090c631918f18a2090c12087f518c6463c50c8d74881f1fd41208243081e31548c78c6398c6131c2668e4898c731e425f8c7098ab103c3fa8d7518a228662668cb105d23f82207c7f5094e35d4a5f8c5518c6133c26384bb081e32d464c8ca9195a00dc28b93870a76323c2d094dd191a330c02f936303ee07e4a74440fa95a367c50c840f05d2371a50cc2e91b7d103e207841d29a2145c02b85a1072a28641748d0c9433108420b853b064e0514019823d05d2335c05e805f060e32140708bd71432063469f4c858af62a8a50cc0e10312285450c87d098c731546ba8c5198c6314262ac7f51aea108412084170486463ca4d8c51190a31c42568c750a763154193813b060e08f42bd856f15460384565549b848609048c78d750842105c26384bb1952396472281450d9e14ec1938ce5017a017c7e08ddd056652ba69fc7eb011d33c602f806119e202246674c59a9aa35323facd7518be3164a5f94b329be526c01987f51a7e527ca56c6330c52188431794e69eb339149988dbe9a7f00cca6f863304821884121918f0a5213a469f949f1c8934fe0198d3f1cd21b4ca564d3f84f6)))) (q (q (ReplayFast.packedGroup 6 0x541c112c88b10f6366c2108417299e1d64112840f00ee01cc19088d5119a35d246ac07319a5233603b94c11ade0c0c04d8ac89117004c023840e910f01c447b487b8006317c272887b0146103a43dc6330c52011c18f81570aa120069548e0e8eb305848f545c98006317a18fc23d048603c2112c13723d65392088c02323c1043641388010395000e0438d9b084208f420b810d0006129c9428225063e12ec26684c718c6393c0888e451926004c018804f00a2286468d8dbf1cb214ec19386b319ca017c09f8307190a17240478cd70fd61fa46ee918310021bb49219167051202242dd83990312072c6a645c983ee07e462c431f800604346cd84a7250a089411e82431ca61304743851d01f2131474b84c11d0e12bc7388039094e108420b8013009e0c7c6288d2b1d4a14ec67a832700be17240478cd70fd237bc40086ed2486459c04485bb07324a246ae45c983ee07e4a6a8d5c863f052c09f8ca91d0d000e6cb810d1b3608f4121831f000600c401c811101f1000e18f8003021a17243ac888b08ce1234a80805329b639223acc10d00060c7c2e484670eb25404029804f00a239247038887027e14ec6724759821a000c18f85c90eb2366c120824310f6463c46a8fe11d1a383c6f286b318e121ee6ee88cd00c6381c672813f10f6024246ac6c125f921ee70394a919191d666cd8111047a090c00980f88b930c7c001810d1b3608f412187590b92004c02e807f10f6383c46a8de48b931d6418f80030b92222e29c8de500c6222c29c854b11ab33b409f94a511a917263ac86b108da0c7c001810d010e17247078ca100a20b22650cd9b0a3a324a2e4c8cd2952172402f8c8d193b04fc0484c8d8fd21fb489488e5265632c22e4ccdb0b9231c60318912919b021c07e8fc10b9204dc0ad86cf1bca018ca554759863e000c233810d2a02013c3ac8d75027e2334691853b19952336466813f0b921b3c98f48cd8a9614e4707813f19d91d66086800308ce540402786b1063e4c143ac8d23258614e4698475980061ac418f8759216a1faa445c5391c1d1d6635893050dda024404a805f040e1d642a592c30b911d6602f8cf119d9172631986290c4218bca5c9188863f000c086831f0b92014c0278051111623343ac854b110e1ac498286f8910f08fc6df8d1b0d66396436786f511be23948c187ed235e0254a628e2d03ee52ec6a6475980a62334028804f08ce366c4438dbf1a363394359805f01221fac3f6918311ca0a2437a83770da21b3c72e8e610eb23962443c053119a156c043823d110e46d427f816d01ed221e11f888722be1fbc46f8091012a4ca402f806103ee1b446678d03078248f23acc7030eb21afc8ec48cd9b3608f409b814b0282381c66f854b1c3e1b3c99488df22be233407b488b8b92004c001888b026e052c0a08fc119bd222e08685c9009e004c18f80031116024404a806300c207dc6888d4329aa081c6f4488b821a1724028805300320c7c00187ed11ca222c6388063265d31c63f688e50fd6457c2338d9b1bba32c438186e524aa4ca46fc86d10d7e37f43ac86a8911736fc7c88db28b930c7c0018467021a366c12082432a02172427f85231116323464e80910fd61fa48af9129119a46d46df8ddd04f62354017807f18e13276120824300ba018c017827b1b65323600184672a02021c14182c8911708f4121888a8b93324c086431f8006119c08680871b3608f41218031007200dc01a9501191a36fc68d86c305220e0c1664003821a366c00185c9063e00c401c8c930a4635fa3f8c5a309d90c7e11e8243063e1fc4445c13701e11fc63f8831f293e366c11e82431cd221ee28e80f88fe30c7c0a587f10fd653823f8c23d0486457c3f88d7f236a13fc07c47f19b3608f41218c8c863f366c009805300a21fc427f80eb063e457c6e58e45022236fc414c14b26610c7e18f888b25a2361218fc243047e0194031805f1bc233a418f81348fe301440278053047a08fc07b81370fe21fac048809500ca018c03081f71c8a347c6e18de11aa21ac441494bb1c611fc67ac915f0d62527c68f8dc31052495443d8e311cf61e8c73645c99b3608f41218e0b00ca17243f880910fd61fb48af88e5119a03e46db9224919b13fc28e85231c1e46d470347f1847a090c3f845c980ca366c11e8243026e1724018803901e6148c70345c9826e08f412180f1026e08f407b80531c0e36dc36990ae800704346cd8003026e17247058e1f00ca2334319862923d6153a466cdb7241d172609b8d9b047a052c4668c9d0b923a3264ecd9b047a327408880f6993b1b4c032920d258523366cd823d1cd2172628e80f6800704342e488cd0006527c73b8c9d24fe4b0a64ecd9b1c8a014c64e4c93847a090c07c41118a3a148c724400384fa366c1208243000200c40018039006a324c64e8f2f18e201f401784651eb2346ca3d81111cb9327611e8243191a3912649c23d0486323472c4c71847a090c6468ce4919b04346cd823d048623343f8c031192517260868d9b047a090c2e486d50fe2382c63891cb192700e47038c8d8a4603e23f8c7f10b9131c601891ca8fe3367c36a8063239d172608680871b3637846fa8065266236cc3618051059a0a441c28df902231abc907410d9b36103ca72801300ba0434088807d00f61fc46388c8d0b92) (q (ReplayFast.packedGroup 6 0x20fc4088393050651445cb8b9905a6508c0eb860119e20bcc117871d0e1615bc15f874aaa431c743a5551f922a2484a8ecd3124fd4c060e99300aa3753541245519a8a22d8aa8bc1cd27854876097921caa2b445c13055138bf616347c25511819a467aa84c34b10c1541e2018309075d540e88d805124054b2e09892caaa0353bc12454ff861a100c1d954ab825a52aaa31c1ad28c553be8a887b8a9cb210440a54e1a8a22e12a6fd2070026480aa6ecd5d1039508e22382d3284621baa6dc19b035a00baa6ad13f088d532e0ea8d2aa99318f498654c5a22e111a954c33b2551530623b852aa41310b490454bba22e098a796d48122d93a962ff8ea48843106c20684211e5952e65a981c9163552ce20d840d071d52ae093802ea9532cfc61581bf177552961ad87608fbb1f746fe549f8c1e1eb2a4dc4fb0e1152161ac802ea90718f423b91890b5d51ee40e93cb1719516ea289431a2a21eeaa05c87127972044a2853bf83564c129dcc62b0a9d18ce310863329fe14b29d9d1072766095a796d1431e5a109a9d9c04f01e94e9e89f8448a743245c8d25397866a483a9c1c1471e054df61ad8426a6af119423384e6a693041c1315343839209723bac47d0eea1b2a997c46929354cb6a7891a6a657445c220531b804a07c298ac0fd036e099a986c4770a4d4c1623b86070b694be606692eca5c71da447f88aca56f06c412c4dbb8c7e36ea954c2a3016e0b327e0c7151f814a26302909ea4ff21e42225275830a1d8c2da52718c0e50c2933c64d04c5498e222870b2715497e48b87baa48715ac8d45221917622b2907d1a5124221e422351eb908250da8f1c1b70459478623b93f29bdf10b46f751d78392473e3268260a31318ac29350bf835616d285ec33b201142de14682cea16b1ddc3d650b386761c9c3a450af86ae0a8c1e2509f88ee16d2847c6a91f8a0ab41e2508d851a1aa2843c60f0f613f163c3878b0d513f0606d82f49f7f1c9439486a89eaf0d5c7ab4f59885a441a797c5730e9d3bf632a85549d4b12542f247278e4e1cac3544e97899a4c52746c6d5211d246602c8918991b12b46464c59899e3162400c4b310013a1e03490b29d071b5492e4e7b847a520a73bc063299139c625c94ca9cdb130c97c4e698966483a730c6bd2119397636990b69cb312fc77e4e5389864c8a63ac77318e9347e31f8d1e9a3713d468d4e4f8d5e534a445c6bb1115124603284909c931634a2d4e458c9e4e9a718c42d277d002601980088a63133c2984e2d80c64c32713c04325b1388e029925e9c3f01a4938458b88c6162a1aac27906a9212e13c884a8faf09e43eb44f388c213ca433c46110cd219623088649c3307ec9334e158c9e1f026a3c6511a8d333e3048cce9c1f01149714e0b80e24df2703c4c524e937f602192549bf3086ca054df580ea4e0a6f7c63f274137a6041931a917b08f445e4de588560952695c6591a55324e3618c929bc302149214ddd80b248826ebd115124636fa6e1c43528dd36fe32787c104c21ddc0db85e29b77441c12b80c122e531d61ab81b118e936de32789151242445449188791b67098ca088307088d3576408891704924ee43dc4d59854648626aac64b272d3546293852b0c5603342db8185048d35363c3878b2921351e27a856d0aa9350e19a84409a77237ca694d318c9e44544918261074a1f02695c43b026609ba691c6470cbd347e0d887730b65346e9a185289a230d6465f4d0d9186197a681c0ed287533fe0de910499f7191432f4cb5996e32d431a4cf583d24d5a678c9230f861efc30983a710c133b61318ebf02a533a62168254832702f401d819299cb19340df826099bf048c0b34cdb8cb2335e091911a905f197c41787c099a710dc7e24ccf8c32188c665c7732795331e8c886609987075421c83c2997f0c8c19380c1276532e603e91fe994b32942aa4cb18c82095a656c56f25d932a606c824a994b481c03f854e99430cbc1698441080e0e6c1864c9380a20a42646c6b1244a00e49824c85855e45b2638c0370d662492631c06326553166358915524e931468af9360943318f427a908a91ef01d40bc821903e1222e1bb8288900301c490747598d66489234ecfbf051118a615e83908b9311dc277441da5ca0a7220bc56b1f510c7e1d0829e844b01ec0fa40a38d62130c48940038006317c051822500e65422112cd9b044a028c18f809b094e222c2078759250a362c6bf84bf097a3a5a18fc0a31116366c31982410c52090c04d840f0eb202d4a6f8d7519a6105c13e948514260c0c6b740a39116028c18f840e8147028c1128d9b084218a420b862f083a103ca72807900ee01cc03a83210bc217244008e191c16351c70a869d0b862bc2400c225083a103ca72841700ee108403983210b9201e4314862f00ea17846cd823f29661a74400809f210d20066a18303199d1a76a5f94cf100212cc2648e6c8b9301e4314862f00ea178411f8ac9159a2acc04f8d5915211076445831e844b1724112807909ba119c44595010486090401792b7081e366c94287590d3a12942eb92ef083a105c1e68d97111623546bf8d8b047e02c425f89f3148e26640de8d3a91ab02e411382c6919b0f1c8b3487b80a20b3a112c00318be089443d88cd0c6618a4396854e919b08fc319862904861544a84813490f7) (ReplayFast.packedGroup 6 0x4454422825d061a06dcaf5c293078557a640f880b04214eee2aa855309f64eeaac0c4392b01579e5408a85005d57962b78fa8abc702e41654ebf8ee618fc75f55d9922a1eeaae3c0fd0e3a548a8d6c64f222a248c8d655658ec61ec2a94c4390789542632c9564a9cb10b40d6839300a20942a19d40f005d0a5e6f7829690db21b4a965209866a0cc45f6510fa7a6111a846c1b124120e4c1ad908c9d7f06c488c486d9046101a106c81f10160832421c2c7059e01dc8bd46159d7e0532286c2f526d2210c30a886d0a19276e4918e1486a7539417a4297a8360a5c5c6826d16e20b4c19895d9088e21bc88a8923108a54b45b186592a120d4c1ab947508722e6488d864b01fa1f04a19830c86a72e34223887110de2dc416989df13b62e14ab794452012553c390871f0e820d4c81490270e26443c3795509971a40bcab794750f522e643bb864b0f8151164229528a7cf069ca224297852e486e19a8ca1a816111a41ed5270f750a5e11a95d906c6506c5f680d706620b4ca28883d2a12571c2048ca101fa041c90d8bc2852b0a5c14a93e6aa7701ec0f5483d901e20f4123953b05e1571e1c7839105060614ae355079246214ca838860abc30b4c17851198bf24462ae3d5c7048d54ee0c2953aabbf514c976852700a6487aaeec65704dd5766aec941b171a0cd45c695db888e21c448b93e4ab1356245a34ca185a60cc4407881510221f9442288610ff621044388311061a09e40a682f505e21c8438f80630d6e00dc144882722524b5c1a98ca114d22342aecc76329dd575e21a911aabab18f429355d38ee21db47df55d1a7ee48a47e055cf8cb2514a888c435222157362b78552ab9719648955433852650caae4c7e5125953bea779450ab8f5394178529990324a6216dc0d72b21032631880c909f60b6aae2c57309d9570e11a8816ab83203c88a952cab7f08cc114860103e956f689f84448ff31fe40aa55bba22e54b29f4c1d927d156e6088917aab6f10d422955b58c9e0d5c1e295a92a871ddc0db9542ab671cb419255b1a43a4ce2ad7c4970aa556b62b7874cab57164c3c2876d294955063279541282156a61ab83c2ab170334ac555a7a2da01ec88d55a5922a568e4918d54ab43188c8b6559f9fe23cec1859016ab3b4874133559b8c3218742ac5599892a565e32a854eab2b011c05c53b98caa4ee2ac9c0150269564612587f90299563e3268d5503925502404c809049156360db81c9045e180461b55578cb245b4aab911aab171f941255589811a30c2ac3c7770f89444e88994f2a9eb03f4a7a43ef886a0fbaac2c2cf058e560e03b91fe8dcf01dc3735113a2265042ac0c78d03d20f1aabfc1bd076155f60db916ca56f18fc95b557b8c9e469aabcc5070f7551263bd877f289155de32092ecaaeb4bd42f0557387aa1112ab8c0490719476e8ed8768aadf2c2c1ea8b84aadb2104410556b8c261f02ab4c7771c89559e3bb8e14aacb104c1ac9563a43a446a898c71d22614be62b792f8aa0f541c3df55618c02075c116555f8caa3782aaec71d0e8d556e3b981ab072555663bb871d0f89555e0e6921caaab1dc41468392aaa71824119555185b2526a9dcd3b90bc150dea749436aa9f35e44245539a9aa32a2a81c28b07195116145839284db0fe4136513181fa514a17cc07300f608aa136d503026e54e411e842d034609b41ab8437071a0a2ca068f99226203d430f82d7084d09b6a9c9503026e0cec1368335241e111c4378871124620fc48b82f9179a30a470a8d550eee30fc300919c85f3068c21686410ade096497d80cd0e161edca2282f8aa9b49fc497554b892a154a136c26d0156552614582ceaa8f1db4718426d885a10ec7cc940d2262480c1364d118826106c688544585061d8ca22553f8e5a15bc3a75539aa0654e41ab953f2a8b0cd422355439c2a55068898260aa7f10dc4378871222a248c40894cb2a32193c8d6ce15235a0982a9cd503066a54e2a9ac6590e5a54d2a9ec61b0c5614baa9cc44710de21c44918811122e53849f28d552a7254f432795312a3154f62238871102221bc49194e11aaa54e43e087770c021eb2a9dc283072554e6a288b98aa6f21c422355358266514aa99c281290945f6a08917d29e554c60eb8d2aaa57245c9e05151a2a2092a9eac61927a9540ea959502aa5f0a4c18680fd04cd54ae19a844710e22044a958335088e21c448b83572a5e4f94718552f866a111c43791152a5a21c44089519066a111c437892306ae10e466181d505260f1c3bb87c10c8609bc07e9422aa070cd422388711022540ca95d20f28a22fdc7cc8b70aa471954a295503866a111c438891710de211449181372a4610b40d195032a5e03f40838bbb1aaa483c1698bcf179a1954a95552f866a111c43788451246445409b94f3241e0b4c5e683110c8215bc27a871d04b232945dd86551aaa2f3aa81c42d1f32503489886190f721d8c71894450826540aa91c335088e21c4408886f222a548ca8c952d8c9e4d22a91c335088e21c440894e110de4e84a9180fd0cb251444228b9705a654aea29871d2a5333c41875527819a549638590898ade4222a91c335088e21c440894e110de248c6aa93a12a4606140cb81a7049227844ee8b9717320b4ca11865719e21c7490e9452aa47111c438891727ca21bc4918d552742))) (q (ReplayFast.packedGroup 6 0x4fdc411892d1c2a50443bb871d28594fde1f183370c9e53cc13080fd036e4fae9f58cd2a5e70cec33d4f7d8ec6446216ed21b00aa4bcca28880f222a035c136813727fa2f0c6058c1f1efa193ca79957b069a475c19d826101fa2d1cae18c37036e100439686550c0208c41929453056a03dc78182dd1dfd19ee3e4867aa7d7106c6ac52f3a8a2203c88a805519422f0ca7980fd020e2fb485ec72d289d32861a28c4b87c64a9a623c1d5286901569fe8055171a09b45bd8c47079e0f5c1e88b0b170a07545c68335241e505c5cb8923108a312ca658b70989710e419a82d32c06099c5cc80fd0c960c349f587c0988f2e3419a826d16f608fc9078449282e58945cb887119422e141a68d55173217e4623953516e1311e1699445109213d42b78a190e3a56646238c4b189213245c94ca1971a0cd4b1283eb194242f45b84ca188720cd42248871241e2e5c16986592c062e6432587c10f861ddc38e945301fa508c14983c50696553a02ac26d00aa486c605405580aa5144408881910e224848d2954519423df660f962117d93286a9a8c349027013c979405584da0fac02a881303aa58b4a4b4813887209b4a2888131032202c49087b90ec60dd41b98ca1065a48249fb82a307ae0b1c1668a6b14ce3774043804b1efa099c6ac835d29553df60db860b041e17ac2da4ca1a8a22054420964901ae328417883d705a62fb202ac3eb04da01540ea93cb292d015613694511022206443889210f7254bc196920927ee0a8c0c682c71efa01540da860b2c8f0d746ac552f8892402419d964717d9525e438952f065a482415194971ab20b1c055828108360d741488cd30d2a52aaa97d649088e54bc5f6564986765922a97d451101e21140ea84390e0f0b4cae1834b2a5e330a18dc31b0e0d592e407881510c22104b2056498546514440a884101ae0b1c1668283010e0bc416d82d101fa334ab23d451102a210406b833105a60bc41b695c2ac8b012ca1e564393ba27842b787510e9e353438e83c505260c3ab20c40306ca0bc2aefc63d2bbd4ff63e483fd27f958fe3c091f71aa958f60c4818f0fbd58ee1af96398ed647a2b1bd11529e558d693c94f2ac67445449191ad083645f2404c18d1011580e11f96032b0158c6385852aa98315f4a60562f997e18ac8d4525383ba1954929562d9022245cb15c2492c530dd43dc55ad8e5a56b2b13c76f0f615896491941690a31ddc3e04379902621441bc56238092007c0da5621869a0b4cae1d5c328a1587e3b786a8a5334a64125561d9f8a1e64b0dc46b08ca16baac6c051009e0e32ac4c625223555be8268ed102823d124edc1411d8d18a64ed886e872b18a41ca55198cb244e2a70c01d002603d28dcc029003603c214bc64f04c109b614b916904d937d631e852f0c5616da136c26d07c246e414b826d086e0d5c1518d5906760f14a8c8bc3066a538480e878d085a1e4c1668df50721546614b9503886e0a8cada54e1a9c22f0ca6a9518a9c346b4a0bc80f10de51442238b8ca37309b414b8337270909b61fb826c99432d1c6508b0a870348f48dc426d852e09b41c0941717762f0c58d833507aa42f2a0bc381052e0ceca0b8c1f066a111c90788711852245c3dd856f0e164beaa0bc26d07020a5c19d9417085a08dca7081bd2af6207440f91151046245c405886f125a469470a94110e3a540c80484471f3e0e8c61a8ff10c820a948bb9106aa071ddc48b91a5066a30d43dd87b90e160b843b1874b10921eb42be839f0bd6562410a54e1968e4fdc804844728f734c44375417a82e538460f8811066a54daa0bd41720124fdc19a947b2af5505e698880f28a255bc5c65149888a445e88b957a87030a5c214941684db4524b0d826d17860a5c09b950306760d6c20981a304da193caaa8a6714d6503414b83810e4e4f9c6885503834655547cc8c350e2a2f0c5338a6b281a10b4718838d2a061d8c3b680f50f7a007401289152b7e445415f87272b19586e8a4842d22960a5a8a4c297026e45241368a6b14ce307c5e18b8d0c9e5144407911529e6098407e81b7039230dc3008655046208b40d38197013e00bc16b961aa293587414b83372291587614b8137082a10cc1368a6b14ce307c5e18b8d0c9e5144407911529e6098407e81b7039230dc3008655046208b40d38197013e00bcb0dd40f01ee58663969452a6830b5c0739340ac2f1ddca4f55758caa55d2ad9c1332b654fde19a8b46a2df07040de8bce9e371c7407e8324997f11dc8b7438186b20d6c20d834b05020e043b1823714d61dc4393832701fa098c40e891710924fdc3de8c3505ca0b9c1709463197e3c6ab0ad54d0f8556363278c1f29e6098407e958d056a0c92b09c2d7281d584613f827d064557de96595f6ac1f13ec8455229a4520bdab06c2a70649582e3c087c4ac1357243e1560786ae1dc43b6908ea4ef1ed493b56058c961f0ab01c41f14315806af9921eabff16342fb95fd8c7a11dc2d755fb924657ec38e9410abf708dc88a892329e60ea407e886105a20c9aafcc1e503be00baafbc32528f20aac01755f58c7a44621d4c64f1c2a0ea4130537d8f664df2af9c04f00a20e4a8c6c63d231957c662888de852f0fdc14b4707818e1c1aa1bd437088d518e320842d28c557be2ca8634aa0710b40d69502aac7196489c9562abdb) (q (ReplayFast.packedGroup 6 0x53545735717a7062ba2b8acaad0aba2aaab89c33506622da2b5dc5630ac22fbcb5d8c2cae235264b87c81912424692b86d4b515795c2e2b18561296a2f12b84c6ed29215c1ea7996e2a95b03dc3508f032016403c76384c129595c1609a80c70e115c0e3238cc6ae035adc57456ff8c8e4ec28fad04d20223b4482f8ffb20c2416c03184cd0d5e244a1d9d1f507655bf63239427a84e111ab7cd05b1da241747f186f90d5a5be2b7dc0f71e195be601b909cad7b1524233807d0266487464281df22cd4e0e32391aa905f191c41746a1ad7a4e0a349c6930d415bde216953307220e3c13d94daadeb190429356f3868e05b2b78d1fd0bbd5bbe0db945ca5bb09ec96e56ed95ea2ba432291aaadd72efc6548b5aadd31bacb73d1fd19090b1613d82c4adcb46141c956e39542526455e569bad425a6ab58d6b105915b86385874aadbf03dc8098f03201e3b1c266814729595ac6b5882ccadbb122c00c86a8adb70cd4197894eab1b563407c56d98e2a2f2ab6bc0eb005d4c461ac9310a50f18f450c91b3256a12942428591250d4d8e34b9362a12b0d6484a54c78d1e531a1c5d18507155ac61c196b0adab276c09f81431d9d405e80790171d8e49bc806438b8b620e2c2d756d389de11dc23e871aada31584616542383a208b287cd011209a3fec82d8f451cb240d2162c27d05893a5e07c816e9b3f0cbca114d97a1f243fc25d8eee9adf3f6c177902898bf366c6cf8d8b1b2e35bc62f8e9719295b3e361871a9e3304fc09d8eb68db34104768905d20be416c81a86d909763c6424856cd9e7a408c09e8f04ad935b24b658f0b02723b3ab65c13d02823ada40dc81b04c15b267a18ef5028e3ae24edcf3b13b6403aa2ec64928ba0982b63c0db01ae2d7ab52cbbf15722d6c06c96a4a36f07bc7d090231d923c140a391b6ad8b01b418f56c3843245b2b60c1a7032e4872b5fcf0d20b6413482f8ffb20ba3b4474bc6ad00c63a5ab53d6a12d4d5af6b5e8f0b028a3b3ab5ec14902963ada9c1d00f27063b1ab5dd10b171d5ae603d807d2b515ade1978acaad6b0cc45f556b38b1a422c29985e0ad6346141c285b4ad5f10b411e9485a2865214213569bad362e7ab56c30706064002b55c8a10cc15aa63248660ad4f2e7c1988ab8a18f0c1c18190c6a1b30c2c86c56a58ac25192b51c0ed19615a86197833515655a7e32486611036098ab4ed0411da24044786905d20b600cc0a294bcad372ae4a108bbe97df158c2b08beead3318ac2ac50cb865e432a268c5f3011a158c268531b8c8a172a507c01d263525865078a5d28422582286c2d30a195a5e5908a972d2b50845a15693a34a2d0ab48c12328e1587e3b5961ea9ab5354a4c568f8872336a398c60922e208ca156c2ad0e620c9266bc659086a335a8a6d14d0f755a361a69662a953076415583c8a2df45bca544e498c7e3922b45c63f04ad5a16af596850d51564e039959301714c0e1f582a32606334aa9dc6c3052108966ee82910d86149a00fc01f044952e600f953aa2df45bca5c555587ee55521ddc63f0b6105fe1dd817ead133c0c76381391e755a1e10f916c803f009400f8134ad0b04440148134ad07152c29f84e6ad030a04015802103da0f320bfc17f0ebd59fe1fa828b01560b123afc75f06c159f60988324acf710041185679846a08dc5b156718c820684b385647839e591a891d1231aa955f632c957ca76b1dcc9da5677839258fab3ac1db00e608c2796c6571e59592e02382289ea708d4b258f53048d33b60838cecace7195c9285633886e58ca106c64f037a083413050c5861643123adc17f0eb559c60778252aad70d746ac47bf8db61b7c3df5507924655aca8356698f0a59a2b37c5930c6959b63c285930bbd59ae31f908aacd31e24a4851c58dd24712b33c55f02a959962b78526acc70b4c4244f1f88563c7aabfc34d07a655faaa1c68f0d86210a6acc3eb1ab1521e21b82a30c9e3564aa183c48f6f245c3db883f10920db417947ab8f1a17e43d54453885610d41fe8452a74f0f5c9d393a4875f0d342229487075d59861e8932aacbf0fa4661565d8a7e4bb2b2dc3eb07895966b16881cacaf100416655eb804e008409a440388060d2caf5830cacab0f4c1d8565386160542b05c63d0c6a144c2db4379831a0de49d24dbfa22a248c2c686551b7d166e30c859a8b2f165c3b051f7ac161e040e091f6a9130d34a445651ac861f0ab27c6cf18b152261e89488a2fb4454491917c8b9318142e453dd88624f72b05c64b2c1559363a8853f0e913df612487b9030a3df2b24c63d25f2092ab22c3d72b7a4e92b21c927125e58deb16927eac4b0704b1f562186ba0f1ab01d63710dd0b7622f82dcaa9f0b9c430552f804e006407854f5808e08baa4bc2c72c8a0b32a16c609045947e617291f888a310c41f18450a82f156c9fbc70b0e8d3d4e1b883671ea60bc21b5c36b05e14cd6151914685bb01c499a8e0a80ab015416e8b6327ee50b45c68335282e483c88a8b970e5a15bc27a94f301fa513c77e8b852b1e2e62a16cb63171a0cd45b8952d222a505a9fbd42d08660d145b193f7170a563c5cc83fd0f9217e422887af081a1ddca7a8e44a85b2d8c5b882d306620d141368b7b046e54b440e8821107e21244238fc106960d345cb8b8508620f8c3e49642a7ef10dc151833707c6) (ReplayFast.packedGroup 6 0x1fb47d38ec51d0e3b527d3c09525a6082c7824f839e1e141c8334f19ada64d8c38294329d735a2478c8eb9028a3bd27a2c76310a321443d64f339bc20b32768ced11e8a416c808905d206a04fc263871515dd3b86768904d20b61334ab78ed11e8a413482d86f911c2239445387ed0ace4b4c27f96fa9dbf014c2454af19dfa12920f9c1f3153217bc57849db93b65b5475c814b1e85242686984af21ad044632c80c71f06242476f87390e521c9439d87730bf21e943cc8ee11f5222dc97a94a51d9e3ccc85b81109dc317e432c9327010609a276fc9091f06196406394530ee617e43d28edf0ab2154c77087451e664ce404082cc9dbf24243d285f90ee6031c32c94531f06378476f8ee10aaa1d141664ee18c5618747674edf9e66020c99c4edd9dc23b742568ede9d9f5b942db49099f06196406387731f4e1ce41fb919d1d9e3ea445b92f512113b3e32c8ece9f4f1dcc7c18659018e514c1fb919d1d9e1564315861d12130e2c4844f838cb2031c2b987730c0a13bc276847d092a12647998f730aaa1ccc39d83f7072609ec29ec53d05993dce315861d0b653cce0d5819f24c24ce2767d2b304d13b1e4b086472d5624b265cc647232914f62b984ed29ae1d2c97d95d30e4a476429e9166990b1d2c97d87290e4a56e262fc6471e66348a4b0c6470f81254627e85509213446c36cc41308120e3a2a6c02701e1150e012801701e9103e3b985b6818f031c39d87290a961cb439c873301fa0fdc6f7840f0a861f246f780f70d425c1ca7d85eb2dbe4674ab496a68a87444409781291bde103c07b86a10a9a152ca7d82c5059a0b3c1458f5f190a4614afc94ad12c20cbc4a8453d8f0e1eb2207c5450c7a5754242921f2cb90c662e0848e83e717ccb9240c98c4e18c42a740c781920fdc07e80c70ab615bc2b987450a7a1cfc29d85350f921dccb9492b728b207cc098812b081e0b341678319063a461476396f90db216d4b27837f070e109a0f9c0fd2d360b3c8c28ec6818f031c19d83f70ee603240638131025637bcb0080fd0d42103c0f984f50c7a14a468d852d08ca121438b95330a86242430485f90b4616640f783932622463a484c4ff05f644b48ce877712125194b348a1908325842484c90920211dd613e905e8a8710dcb08961d23d2423a0f9c3f70192031c3b98def2c021a8407e97070bd644b497d919d26c61ddca3286550b1a4cbc167828b051a4b2c38d93110bba4402063c7730f9203241fb8def2c02405c3a09089065a37bc3b980fd0eea44b48ce91cd03e61ddca5c8cb905960a3406394652b561e249dc96850a8601fcb8240c7ac0232e462f94b9087a03f476784ed092a031c1c396971ee615848db904f20aa3e9c7fc8e191f053b3eb5d91852e39031e276849700fe1e4409a80c726f91dd62f585f90c0a45aca5a90512db2465cb5241f387321dcc6f7960101fa44b48ce91cd0eee1e2c3c3878d28ca07cc206949b2d0a0a343ba96bb20463b3c82a8f0b1fc200cc384c20b270107ce1ab838f051a5a143da84fb0e1210540f9501787ee1dcc06487c91bde5804af580fd0d424a1c27a863d0a52346c8d4852d08ca1c5c8fa85eb059a417c80b94b52d4d405e80b8f02a3eb57ac3b980fd225a46743bb96691a9a519465c91f4a50f1dcc6f796010d4203f4b8385eb225a46743bb94650f1a4a1aa32ce45151e17bc55f5287859a01f4b9141f386ae5ae409a8243018e109a064c7c91bde04bc099865907ee03f4064855b0ade15cc3a282cd059e4614b74919d0bd63b1c33188c510225bb4b8094992dfd03263b983f71bde580409781290266196411f932f03e613d431e91a9195a153c3a092870832104406496be83e71964997877307ee37bc3e4812f025204cc07e81f32d7a0cb496e8397243a16440cf9311072652048c285b50bd65192b5ec6592d7a17e43a594c7094a0b3c88096cead7b1d2c8ce94c72dce0b320f9c659265e1dcc1fb8def2c021f2409980fd0c0a13b42778495092e44b423f96bd065a1d0496e91cd243a067cb97973103e62a5ca6a8a8c83e717bc0f98aaf01c23adab98ca9b0bde2bd2b97d6970ac2036c7855697ae5e5a5c592910b160d5cbe2f781f305b62e52b5ec74b26c65af4166572d8ac2158c5c740c98cb245b40978133047e0d5ca3a80c92826153a95bc42d256d5cae2c89310ae37023410a56ffadfe2ab2879c4c721e55c6654d8a990c8e15749d8496b92d615744b2570da9b6441a36cd69d0db2014c079570ba5661eb2a32d4652d765c52b7cc5eb2e0e0cd4323946b16b55bb6a289712a8cb198c467887928ca5bb4b889718a8cb198c467887928ca035cb8d56bfa2ce0b328e6c363209a3b4482d84cd2df20a2c158921f2d7d1bc6828904f1ff2414c76786ad0d9e133c37891cd18c5417e23386ed1bc256ac3544909a09a3b4482f905b029613344848566a8b319243309459118545aeb85970d0aba52d455d4ec79d8e402c8098c8d22d55ca6af99202ae4f06dc2f257258bda2a72b27cda11b3231846c0964f1b495c8e166874b2e43531c8bd571f8e16000ab8ed0531d9e3c2c819904f20a200cc28484c70d9e4ca48a98dcaae0f191c32f88c3118a44544089706a12b165484a571b81b6111c5c4571995522a8cb8bc32f088d5c56b8a97170c8e197c462881129325c02b8bd7170aba))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa423384a1229e02c4aab801e99c344a420c841f1bb2381436a81131a9252cc1e28e290746025c93980691c1a3384a6d84dd89ba175c110914ea9b7012c8c08e090d92535e8ce8290a96744a470286f911be457c0898d49237a1ed431884250c4e187c13d91df1c1a119c37492b3238a529426d86c30d8e38247088e1d08de3892a56c8dd0df23662a52c7b50f6609ec23286c90d5111be35a850308dd524e181854b19ed519692e92e71d5d517e36986d51bc5516673a94cf1cd5511e74d94cf1d0950ce6b88d77258e3352a13cdeb1c2e4b1c67954139ce639542578c80a81f1ac43578e5ea81301c420e53f180d20c0c20e53e78f9250229c0c42b04a14df61ba87dc883b1b5420e53119a4646468c88444a57f02c4b7952a98c924652943c1bd234e0f4caf4518b89ea462a0c8c1fb02e6010c0c840fb81f649ca47ac3070db60a7447a82a0a4f303b4295527180664afa8eec03701211b8637091dc9f370ddc7cd51f58c96509a8f9c63d0a5d18de31b85aea39b10acb4551b78c5618742d751978c7a16ba796c4351e59464e0de945c8cbb197445987b8a10f0ffc3e49086a2d72314408891704961eec0669630a267092493c8260a1b34e9493c8ce4a19f0d34b1250c7ac06112285bc6470cc2230c46288cf1246245c43c87c10f7211143bb8763079e1eb2688c35b0e4e344284ac65922562a9a82ec3d108852bc657885529213242426384bb219d3dbe2db85b309aa4a127b5c63f24e13d961f492a89ce300dc7384f5d87d2591a78ec3f527cd31d621595b692fb0664a8b488b8082222a43dc12b2c251cbe3979550906301c4418477580f63d7233fc6cf0cfd165e0559492877b020ca09428b93fe17bc4be40c387ee030a063c12302d9030e061873b25ba0b3485b82cf05160ef47af80c70a8b10b463a40c79ebe15140638119023e1cec399857b02de03e42cb84652ba9165e1ab87252ba63f147df8597005d0ef684a80c286ff175c40d40c3818e0d1c063857b02da046408f812502de3c74233837f0eea10b407480ed2dee54cc3b891f30e9613bc06194c726c63d9438d84a5005e1ed42ca8183059a5c8c1de96ae8eeb031c2bd816d023205bc78e837f0e9621ec07c87170e32148c277877505993c76063857b02de154c08c811f23f60dfcae29133250a3dac27a854f0c463c727b5d1fb26c63dac7ac94db0d2a1a8c38d4f6b90f603e27b2d36329b65632772c46704fa5c22770cee5097e3bca74bc5ad07190e1e1c38f651ede0c147b54387a18e4364861437f818e15ec770811f023244cc96e82cd059e0a2c1bf84670dda54cc017879f0f32165cb7b94911d2d0dfe0638ee122660b3c14592dd0232047c09180fd0af61e7c0b780cd23f617ac3028def250a191c07c84f50a9e188c2db838706fe067c82e802ea267031c2bd874aa1af572412450d388120f1a84ac73b1dc1417ea8f91a4a0bb197c462881107220614a2f82471369405e6aa8bb49dc34fc40634ecf8c1e180425245db8bb64ad21acc3f92ab506ceade824a8223065c84a40c7818e04440d985eb06b20cb439d87410e8a154c2cd87c920ba1e7c3d287991d9e13d4a298cad27e63bf432180cd2be613546f08def0de203c401281ed0792197c46288112326092c7704ecf9bde031c1ac873b0e8a3cac0d987410f921e7c3d2859b067617ac3028ecf0b46405a82ec6090365405e07b96c92e2a5c727d3c5a32ba90d661ac871d03663e0e2f58c5e9e6716841c84f19820e52d21accdef03661e643d2879f018e0d642a9859b1e561d2ca528f1909ea3bf479984f508ce125c26a94912a5e14a278cc1b3018e0d6408889db0e9617ac3858f19157a5c3cb714f198c923b46a87865e86b304443e48359036617ac2ad856f0ae63c6433188cf10f2231448b881111864454b8c96ff2dc63b44222910503f6092278cc56f018e3e0a1acc1b3018e183c30083590aa63784b2b4359836618043d2879f0bd60444063855b0ade0d641ab8e310cc6230c462911510223c641ab8e311f0703dc75c43599f0644cc0d18e312b3608a41ac808303e93e0e33188c51022230c88a80f71d723c66b7196ff220a09240db818504513b865be8b8b2b1e2d6a76ac30729e53b468d28ae89d8b37842a94e878c4e18c42aa4d918caa17820d9c1b307ee44b2642c6232d31206e04184a48de3007400980f08a9b206c330453d8dda1aa21c5c649101e204488a88c504c6050c3304329a35a24520d9c3f7018e06cc39987390e4a1cec4ed87731bde4674770832903e656ac32a878d071613d431e9477117e149c24186331f5232b42a691c4871742dc64296b0865313bc23e92dd0a7906ce1fb80c70ee637bc8ce81b30ade15cc3a2873f01ee1bc475c81f30b1a1e34194959b07160b3a194ceb903e61634233853325660ca498892dd2d6247fcb098397005d1bc66f780f71b263644768969d230a14dc299859d072506ce1fb919d1bde1dcc06385530b363cac77086e90b6606cc3788e8709ea3bf425281f3003a03c4b644e878b66067c0d985af08ce37bc1c580f7091652ccb648697281e511c0f946f18ee6031c795859b0b66067c0d985af0aa6119c1fb81111bde3b848ce8777094e125424c847701ee5b24a3297311e321d2c96e802f0176503ca5982b11d0e414c7fc830b0de13a1e7c186f911ca) (q (ReplayFast.packedGroup 6 0x1b3496b912911ba00c40388e731cf2468463b84cf292639ba018c6cd25ae44a446e88390fda20dc42f868f00e23a34018914f1902538c25b84b30de631cc70f8c7b0d5a0164a688c82a29f01c40ff84bb07b2504c1b18ddc806301c437c8c8103fe0f64049836300620a42746cc5d1abe358c25d91a09c3f3a6425d8c7c97bf01c416648f5991639fc2578e628f1731a46f184af1bbd0a6e14d8c7d1cde12bc728429b853631cc25c8e46853712ac2628c7680e31ed431884250c4e187c13d82b5057e0b045ef8d9905364c843c5807108ce1ba48e294a50d86380c29c853b11ea338c7028ddb1c6e38bc0348e8c9c07536c72884bf1d0923d647a8deb1c2e356c74e8e9b0daa044c182924e91eb130c2648d4f1bbe382472b8e5b1c9601b437f853b11ea339a038c78b083e10641e184a70096108c3d986270c5a517c2f094ad0f221b2424586e3064633840388e0d1bc6354c73c8e6f07420c142648be31cd616042f68be480e312dc2598deb288e387c0384ce19c6e12dc719478ba5de1e2ca5285a10b4633847198de329ae354a670d2ef0f1616842598ce10dc6517c3cc86f311ba44a47018e051bb638fc8a792569c07380c038c0711182352492b8d628f17517c3c584ad1a9e377c7178113225223743ca940fa81e1bca3c5d45f0f154c8614d8d9917be0b0415a932128be52cca87952f0f1738cc6f18d531c8e1e2c089552f895a3602a8bcd371c323ad2a6bce7d1c323482a59d45f295a52cc7378e331bc6354c73f85c524724cec6905321856a0b0414d8bdf094e0afc313862d00f24c842f1932729ad536e26184c91c95535e21184190646189c31685e3083e0f0c6c98d771af636ac69e8d711b420e8c2e2830517c550ce6c984c91b194c8614d8d9917be0b0415a93211b1a35ec6d58d3d1ae212fc36881131b0244a42d088dd25be3692990c07908ce0a6c6cc8bdf094e0afc15a804b084618c420f862d04f615ec9508183005e14ec06593711b5650cc6c086d10f1744a4358932085372f7c25382c1056a012c20c841f00ea1e2c95983c5053608842eb90b109ba4c9c0f795171d0d0a6ea6b8bdf094e1e2c95984671b320b0415f82b50f6a1ecc13d87ad0d8e1aa436686e50536130c6c0429b9bd6385c71b8ea11d3a39441d183050d62239c14d54d78f162f7c253804b0d920b0495994d68f170ad41608bdf1b321e2ca6d94a50c4e18b4a9795518f12177aa97d4db2a1f168ca8754db9b0212b46c3478b894e012c20c841f0f160f1447b94db044242c40f7950f2a2e54bc25984bf1c8d54be73584ad1c95545e313841902be446aa87c04b0822107c36485a107220a42a6dd45f295a361ca59c4b7096637ac71b8ea1288e01c404b8e1f8d5a239a3c5ce1f295a1e2ca5254ada95a12b425b8e50a95b39bc2618e468f17012c30f862d0d1e1e2c47b85b30ee60a42a49c7991d01387e3cc8db099c31ab4357940f1d223346a678eae97bf2f7c6708cd11ce533865ef94ad056a1d746f84cd197be52b489482c11c760ad46f882bf1c3633446af87b319c233dc18180691c3e0a6404b86cd073254bc7554ce1856a0afc1608bdf1c36119ca5691291c7637c43da8631084a189c30f827b0a963a9c29d86db060a0a6c67083a3238a3aaa670c6c30e95334603688c10742495c739829929263a9a5efd4ad237a44a416082bf056a106420f8ce10df2237c8af8bdf0786536c36a92c72966334403690a724ae338c71f8e370b52152c7194cd18f66189c3168d4b19a2543c6b395171aa61784038879124ae1b8c6b155178f6a18c421286270c3e09ec23386e9238a529436186c71a9e35846b2846f0a76355aa87cd5b07464a3ca8b54b3a58e1b54a598d4b19a2543c6b383a324e6545e14d8d53060a152c6b1550fa5de477c6a954b38daa429c9258e4325de477c7194bdf856a1be446f915f17be1b3436a94b328bd2f7e15a82bf058252b467091290f662f7ca6d92c725ae0e64a8795172a671ba4a97c5dd0f21545e8de912924ae4b5c1cc87b32a2e1e4437191df1cf1545e2dd84931b0d543ea56912924ae0b04a878ce31c7e152c3ae8e32aa1f52b48949257237a025c6828eb30a9653ee8ef8e7ea9b70ad46b854b3883e106415a82c129660f1423387b50f66187c316827b294a1aa46ef86c71bf637f468988f70bae16baa59c4670f6a18c421286270c3e09ec37492b3238a529426d86c30d8e377c6f38df308de37ea5efc2b5057e0b04a568ce10df2237c8af91290f6a18c43d984250c4e187c13d800117be52cc23386e925de177495991c5294a1e44363839929b6377c92a8dfaa9b74b1c14d830529b6339c92a8d00a9b75a0c6d054b3856a4ba25efc2b517be4ba66c380711ae1453e71980711bb52f7e15a82c117be35c46bd83a31b552f7e233841f08320ad416083c5057e52b467091290f6a108c3d9827b229e0c845ef92e9258e0c1467e86e5294a1aa467386c30a72455c67c850319dd4ba623387b50f6609ec66e83071bee1b94a5286a91bbe1b0c29c91571be6140c6f34bdf85362f7c66e84db016a379c0a18ac4a29f0ad4a569129229e0a6c6b8514f856a35c415a82bf058252b46708305083e10641e284dd0c5a453c26b92350a9623dc74e8e5b25d234ca8a7c2b505820bec20f8419078a1374233804b0f6a1ecc13d87ad0d8e) (ReplayFast.packedGroup 6 0x480a239c071214631dc36a87b308e62374894809725ae322c1cc953288e71ac41ecc6d50de50e561ca83a389761be425d806525d50e560898071059a35ec018827b0746377c03186d5072a479c89488dd228a133472592a30e86395a1cace470f66398c1ca85dd0dd24acc3558791094e0e6414f43a3898e319a1d0c4c708e50e563da8631084a189c30f8e631c8e119c8e241139af601c4166811307420e5436f8031074605e425d83d90d0200cc37d86af1d3e4c7473b46fb806612ec9b6892511ca07dc10587ed10624b4c03d8cf28dbf16b41d146818d02529435686af198a3abc29194c68d0335ec03882cd02260e841ca83a307b212ec90943d989760194a528deb04160f640198c9f1bba31546fd86af11ae237447291bd0fda0efc04a8dff026e1b8c6fb92811cd233746f385192e510f666f5820b124a1abc62a8dfa874712ec03283a31bd6344c98e92cc87470e8c25d8065091a5294038868109da49b425d803507b234a46929285251e34bc69b86ad0dc620046994681874612eca5280590d0200d41ec8d2902c6146494792031a6e333437188871a650e8e10582051a510e5608983a1097601941ca83a30b4237ea1d1d4a50d9a4834973439580e20b341d1879507291a0625d928c87b300cc01a8c908747044c1d084bb294a1b346bd83a30b42484475a43a389764a721d0c11300e20b3463483a107450e56208841f0b460e521d1c0710df631f2089c6c908ca01c41668d7b0f6a18c421286270c3e09ec0898c6918ee471464583a307b20e8463e87ad294a1b3403887411bba3154641836318b64a8c104935911c50f6631386c904f6119430f87b50c6210948e287a90b421eba089d4a500e20b3408983d91bc639d403194c70e86148c7358caf099a051c9a643d9822635ec03882cd0d9211943da8631084a189c30f827b238a0e841ec87410f5d0f666f990731d36018c26791448743104420f83d8822735ec03882cd0822107c1d0811307b3168c2d08395872a3772089d4a50dca189c364827b08ca187c3da8631084a471435686cd07b2044c6b843d98d5a52943668dff1d663a8403184cf0416497420e88e506161fb468285310012025469b83d919910e863568d7b294a1b346f181131cfe1b8c73c83a111ba239489487ed1c5a33aca498e6f099e082c2988009012a348465783d9826e030448c43a1a94a1b34951411391ce479a047c033028e0242018c0710f66106420f83c3006231bc6ed8e3b1a96018c36a808f1c86044c1d08e2f265223941ec87ed1c660c7c37482010f22175471b43d98daa018c46e88e5225246f43f692730926070418f43a180e231bc71d811300c61ed431884250c4e187c13d84650d92471471992eb00e231bc71d811307b20e8472043d98daa4b9a1d0c62704f6119430f87b50c62109436491c51c66315468c803523921e5471b4113898e12ec7178e330dd25292047c071006231bc6ed80631a9638ec208841f249620e489487ed11ba023c26784c71c6e38bc2d18f331bb9023e7278e4118aa346401a92f0806301c40188113074237c46af806323ce07fc41988390fda0f6472a845d0072024c047941309823a2447883630d021b7c13a943d05223aa435586c30ea63a8c44286ff0a723a9a340c051197604e429d8cf687b337c40ff8ddd06c623c21d0cbdf00621b4408983a10df21bcc26684c709761ab41ec86811c961d1473246819bba0d8c47881ff1a0d0f666f38ddf1bc632646f943a191ba238c472912910be1fb48f38d4500c20e940ff83d9063e0d8c6ee8dde853739bc7288e9d0dca5292089c071190231a462e924b2252237441b88bb07461b5403886f30d021ac4357878318e632242e285a118f900c620f8419078601c43d98031053632046348c5d19161b5408986e9225252943c888dd18e6175442d8c7c8537119c3da86310f661094313861f04f60a6c6f88d451bfe01840ff86e9238a52943c886c71bbe17546fd831f1bd60e843f5429b80c60a6c36686e91d56359c08981ff107244a43f688dd063e398c74684cf1d42168c2d09516863f131c992429b80c6119c3da87b304f6529435486ab0d8e0a6c3c5831f0f221754460431f863e359a460c6d500c60c7c37b8d4f1aca356c1d088de8f170a6c3d98d5f1d56395475481ff0f2200e404985d50fd63a641d0d15f1c0d0a6e3d9829b1d5639543c884c50baa3a6214dc7b3099e131c7318e510baa1e42018c41f08320f0c03887b3006252941d088f50f16504c14d879128be16ec46084bb098e391a460c071229e31da1d0cebd11820e846408c691f6231ca1d0c8c1074248e2460c7b31abe359c6a98d4f28be1e442dd849324b2538a1d0c3a103fe493446081131ce549363d988371072200c3f6924d012616ec01c87911cc548e66f88d451bc6377c0ff86b126e500c60388ebd0d9a00c46f88c691a8a378c6ff84bb0dc637dc91c87e90fda46f447285a925ce37ac3ca8dfaa47307fc25d80090126327c01c80351bbe344c62a8dfb0d5e4b9c73488dd1bce46f49b885a91bd500c636680711d7a00c43718eab1916359c73f84bb022607fc41c91290fda2374746c09325ce00d475a8c551a6d00c60388ebd0dde00c41d08c5d1abe354c25d92eb1d19341e10582051ab6168c683514f80e2320462e84ad247231cc2d18c5a8063))) (q (ReplayFast.packedGroup 6 0x1ac46fe87dd22be1a1479246c780d64b422f3c203111d0f6603292d0874723748de83a18da6124214dc065006a0814049428f9b0e31842578d80843b361c25d8c608113189c318855880e31e0c37f9249120d014647392c68063108c20c841f00e200c415882b300a2129c39a86ed1bc2529410e828f190213042628e8901123a62147c4a71bc21bb42118419083e131c26184bf18fa022463d421d894e378437684230832107c6398e55099a133c7258e51011345d41bf85d51199014639a83a30742014414d803105660ac413d86ed0a7a1b0c363828f043a02246cc85e70df60f6471a46fb8df223943f68d3d0cfb01840ff831e8bcf38146a4806103fe1be495d831e8113366409b80390c62187c2f38145027e02242938cb3240633ba044c0891b4a00e437c88df22be372c70384ff196e480c67945e79c4a1be443f88de843b09ec018853d0d8e1bb41d0805105360acc158861f0c5a087470d8e051c22179c37d421d84f600c429e828f0d8e021437683a30742014414d82b300e2087433e8d990df60f666a5806107b24b0c29c8e3e8f1714e475846fb8df223943f694fd1a7919f67448e351aae4c74a7e421d8cfa3a24748821d1a4a1be48a98dfc8cfb187c31685e7811216ba238d31d01290e8e6c083a1874600c413d867c80a30a6c1d1803105660ac413d80510d8e14f47198e731c1a052c2388e4707421be2238c27b00620144363853d0746179c73a8e7305361ed423884ff0e3511c63588039112611c22f3c031074609ec02886c70a7a0ac42ad80710f6a18c43d9861f0e16179c29384e91c8e140c53791d90e95179e14d803105620e8c13d80510d8e14f4706814b1ce60acc71994a50d9a49741d0c8e50fda025410585a11cdd014614d803105660ac4038827b0bce0e8439a86ed0a7a5294355828f00a21e2c37a88df11ca457c3f686fb1c5e38246a7814b29f91e2e70d8e551abe052c01c850300c2474a028c53d0d5602142ad821d0f1617640288e3b1c5e4c7c68c40518fd6052c0288567106e140c3f692691ca9014645588a90fde239404a925d00a11fae7048e291c4a1fac68a48378ace025428182051a391fae3a9937c8f17156c3c547d98e2a2d2210ec46702f200bc10e878b89de5c2a10ec6270832175c10e92170252446a39ac3a31b0d1bee01c893a87430e8c018827b074219f6364853d1b0d0e8633e85e705361bec3618e5728ca237c8af83a08df719f42f3829b074600c43da827b0a7a39f472392e70072237c8af91b509fe1c6c73a453d8f6a1ecc233853c8cfb0e8c01887b50f6609ec7398ea308ce1bb437d45e785360e8c01882b305621ed43d9827b0d9a52942f3867d1ce63a8c23386fb8d861aa233ec03105620acc1d1829b0d9a529413d85e70cfa1ed43d986d10d9e1bec0a587350d861aa42338e790e663a0239ace3d20e63abc37c88df11ca457c3f68e0729fa3a6c2ec8d608df70e8c01882b10f6a18c421286270c3e09ec7068e291c3a119c36191c48bcf179c33ece2f1caa382472386d10296398c37c88e50fda53f46a785dd0729179e33e80390a0611c4440915f114e237c37c8e1b0296159a1d1c071074631822ecc5d907290e8e1d18d9887b300e446f88e522be1fb46e5809109fe04dc0a2813f194e480c67143958f661bac1e08790870b4bac46b40319ae200c414dc07118c1044e63d84c918f900c66cc8113006212ec03185e68063044c89488dd1066457c6cc8031070a0f6423683951d0a0a6c26691a0870b0e141ecc3a11ca20e56267890e870b0f6435686f9094e133ca868e9a8063044c89488dd10721fb46cc86d500620af43d183950de6018c35686af070a389473e8eaf099a49c426a928519890e5601887a3022644a446e8d990daa503a089c0631b3200c415e8113099a131c25d83f7072a37747044395a58e495c1ca8ddd1c8e1b7e29c8e5a872b3a3c735854b19dd0e1635686af1d5e3a4464c8e7c822736641c28113121d0e1601c83848227018c01882bd1b32044c6bb88dd24ae4b1c72d8ce70a961d7472343858d624b648a9936c822700c415e8d7700c6366436a803124ae044c1ca8e8f02961b7c1c283831d6234cc35780350dc71bd495d94f88dbf018c92b92c719fa1b2423286d525ae1ed431884250c4e187c13d86e31d66471473c931d24e202546608c931d5a3a0c46e91bd0dc207046b1807b0dbd1b8e0319257258e33f4a52877724961bbc6b1807f0dbe330498e92708dbf018c64980c11d5a463c741817911ca34cc3f6803501210e566cc86f91b32018c08992eb294a1b8c37292c719d639fc735924b0296354c98e807b00c649c40488caf006a03049bf8d208227018c92b8d99258e529408988dd11ca1fb493883950dca1b7c29f8cea8dbf366403192eb02250e563648cc125fa1d7473c411380c6495ca5286c900b211946cc8031057a1ed431884250c4e187c13d8e8302261b8c8e28ead1cf2534474e88d70f2e3ac2089ce8300c6495c96394a5072a1b9408984738e6a41ca1cad4a50dde326475641139c9e529403186ef0a7e34042d685a1199a509c67582070fb100c60188d9880a3081469640319af600c403882cd02260e546348c730daa1ac48518c7708e600040348c570de61b5446f915f00e2014429d8c7a80a301c4a6691b518a613fc028868182b2) (q (ReplayFast.packedGroup 6 0xb61b183bb0d461a54016801b08ca11ac32881b51f123bdc68585b70e361864b0546518d461a542338465199218fc38d961b208a40e4328906699bb14bc1b1801b0d2a0a447ec846520161af4233900d202633362568a85abe24892297d3fd14d60cb41a3833b12ee289c1698ccd13c2449c169832d08d21194438883f1f822a143208cdd019a14bc3a1852899bb0b4c234846505ea1c2cb324ccda8a2035c4088f5310e2350a664c46908ca19042c18cc181da14a265bc349275d31ee3048668919b03b495b43bb877600fc4f04651895a181453c43bb8c7e06149ae8a6b119a26b4232846b077616dc302840f0f461e7c53c8a4107ae1942207c46508d618fc20743ef86860fba1ddc46508d60eea634c3db1ea93176320942497bf02c411448cd8c122332257cec9203e12bc8104939a27e0922492c435280d23d68ae866291e3418481283731fc519a647a866708ca11ac01f8669139d233633388f514f121464918850910715843304677836e441231cc0b509d515b631c856d236119c621a935e8cd306941dd46678cd219c423386670986410a338c465095612dc81b466f8c32441a334d05b08ca19a425690348cdb1b3c951466988ce4102333c46708ca40c2328c46708ca24922a6c6490a9916962c388f08a5710ec88d405580aa00fc33b863b0b0a273a22dc651265d0156233846500a900fe23384650a5600fc02ac0550b4a116ca5f8d85095219722d2c4671b0e12b46cc445b88b611a423585a50cd2199c33686348cd3119c42f45a588d211ac334866f0c69116e02a846720963174255865d20c90156466846708ca360481e90311afe12c43389034807f119401f8467206214ac6349037096e116c33188c51022092425d8ecb206a129c8198055122e1eec3dc8883044e407c1108fa31c323fd415c85a491071194011801b017205942d2c2ed2015116e02a803f08ca119c818852b18d240dc25d8ecb2066116c49c88830bfa05940af900b1e7e01ac05e80b1135a31ec2d28f7f007652c22d2c52b08ca00fc2339031206e12dc81a8055019a16945ef4c7b90724b1c1748ff5056a3f72441c03f08ca119c818852b206e12dc81a84bb1d9609141b18c7b11063dfa63dc02d0036088c0da4883831a18244d64055807e119423390310a5631a481b84b7206a12ec7659033094e008c00d824b1e0e204440c8161118a248495080b90cc61ee47bf82270bfa0dd480f403f8a5631a4253802318f612bc25584ad209e416c7698cb7204e00fc066816104964a8440888191f0e231449086630f720dd42fe403f8a5631ec2568c69094e413c255905b095e3b4c65b902720de008c00d8f0f007e332466092a1216202e47c38fab03ee05cc44188c50cc601544bb4883ac5a220c6664cc18a5631a463d84ad1e1e12bc769906f209e059480982ed1981333648b87b90d7211d2664c50919831cfc8334cb78046006c11380b902ca058416090131e1e0ba47f24c7b8a56129c2338c69207e410c82584c71d9a130c82084670f321e943cf90492042411c3a986d10d62119c63d8fdf057e0ad48068ff7196e119c011801b254242c47c08e191f4932de233816102be3c248528f4098f701141b991db252131a62958c6788ce11946339031096640da633c4a9097e410a62ec46708ca40f4254904a80ab091402a4bdf805a008c00d802917be5c44af34bdf88d21194235863d0b6e14bc0c2870b12cb50c41244925a1d643a425690ee923309dc13c8848921f10a49f3465d8cba362c6c6867120b114ae295890f0c0a14aa487c57326ad23d62338465016e13aa478c46708ca529a466c8cd11ea1194334866f1b0235fc89c48cd88ca40ca338c66d0cce44e2335c46708d2196409185508c6f10a422a45fd92ee09b452045799022245cabc824a8a57119c2bc8a790c6e25942fe855b0ac214ac5378927121e47ec38e86658c8e1f0a2fec57914f217f432386608bfb17f423288c51022245c466452b8ab61194408891704961eec06695790e1614ac53746378af229e42fe846508d623c440e88c50c8e19842ad86650c6e16ba332c467116e03f409194f313ed1886233846b0f821ddc7de45798bfa15e431046378c6e16c2310c62114de18e42b6890e8c6f1d8c0c295008c4325942fe8ca9103224843dc876308ca11ac31b45fd8c0617ac3108a6f0bfa29e432f88c5102252622fec64b14ea17f4332465d8ce236bc32e46218c4219ac48c89f7047e197433249198c9215b453c466b921e18e4332c64714f11886492855b0c42197448c8a788cbb19c4332866b1b6244e2310c55b0c42197453c86711b5d1976232846b0cbe19744628763102209240c285b6924b1194487863914f245ac32f491988ca198c32e88c50ec6204448b824904961eec0c280cd0e1637d2487c46908ca51dc294870b12130334483d1510f7523d6232903c91e3245c4088465119b1ee493a824891834b3c25f91549157017c0a084cd012107fe030803703fe024a449c42b27f1223e4848edc910f10ac6dd485f90be416c82684b3208122064408fa50b8a4122440c5c30b823eb243fc6090b69217e42f904f096e40fa42fc4c90962410a42dc3e123391b8e36a814b0dc520de3188627238d11be237915f11be49723f5c06308391f761828c628e6b051403190ba8df749548a9885a8d0b) (ReplayFast.packedGroup 6 0x37ca41bc83708de19a402686310c4e154434e8666906f20dc33440519b6219a43d2805110bd223e30f862d2689014641489c9057601446f384c90f4a37aa028c8290d6622340288cef09921e9467940518daa0142446c32d11191a76313841902ae1a72414c0311fc2373441484c9128120a631686310062189c30f8dcd10524cfc6e786ad065a0aec6da93f119b222362a5874a905300c47f084b31b9e1ab472e88dd05761d746da466988de36c43348031111a4a1439988291fc231946e28c9b24de3742414c2e9197632cc6298829195d22361968031111e251c0a5888d1b9e3a8c9988e74911b251c0a5866700a600c41758dcd1b8a0194446466988de00c4334894711c237344e4c2eb1d45251e0188c6505d6320a470c46f0cd23674196888f0296133444786f911c2229c38a8566911f29bc74546678062223c3338dce911f0bac1748cbc8df70214376888e8cd30cb401887b50f661b0438d8ee5059111be6cc846f1b6200c43da89471fc2392c02287331d1e1b3c3348a4109fe1c6c35f8e910df61e94742483780f220da4cbc7a518f9251e2378d81128e25660188d6c928f36c425f86b10e663684961865d11bd223e1f5917a8f3b0cb401882c88d3b02e4b43920688df11bc0188dc105d6395a334c7a51c0511be1968db1006219a43ce86cb0d3a29bc4478031097e0bac2378dd292831e946e4488f8062223a34ec01b0c3e18c429380310f6a1ecc36686a90d3a223e1758dcc8d3b09f436886d50d3a379c2818a6c8f3b1e846d8469d897e380c3ce8e928cd33a2c75184bf0f42006c75180310f6a1ecc3658eaf0cd21b3436a86a904fa37ca334c0311b9e011437d87a51d35199e1768c9a8cbb457c7ba4643a4b2235a310c6c50a7916de0b0959488d31acc34e446780620b1a232c04900ea086405c445b91be4db20bec17d22761024883438b849620441c59536881f0f5c328428fab76449a02ac41b081a0e3201fc01b01ca5b5a016c01b01d24af2014c0e30369008e2ba84ee803731ec00d802d27c2197400d802d0cd2116a00dc03f003617ac3338023005201544e74029803617ac014888e80ab119c23284e70ab642da014c7630f72245448f89231142191c00d85eb0cce119c23286610ab6188427385b68047006c2f5803f0052272444786470ec61ee448a891f222a22840118660803700fc014840f139218fc00d40238cd2119c234855b1282153a00dc029081e190c4619115007e272411e8947132e54642078643118a245c01f8029139201542338023003611a4232828e928f00a432188c5122e00fc4e4823d00aa119c011801b08d2119432a9139051f1eec8d2870b14ba5bd42be80b9051e29524a0c6550cb2265a207c03f00aa27bc4a089471a46233c43c844507ae103c4ac49ef866a4e0a321c66908ce11a432f86630c86156c2a749e1876e23124daccc70889265e014899713de3394532497787ae1112351c43b27191a56a5a922f060e317a2fec6570a55015602a857b0bf919ae04382ce80ab26d4335869513ee19a423384690af601542a780fd0caa16dca5a46958d2a25dc4f046958cd21a8c34a846708ca15d42a9871b09d205743a549e188ce19a42ba855301fa278453594b48cd715ec33549778afe25da22dc55b08b5289e07e8a2687b710c41ed4d019eda43148714ce7a00a41dc1858f4e80ab19a42338054944f5ab4acf49d58b0e1d3a441c647110501562bd85528053015401680291a0246e4673855b0c8e00fc33088c5122e497c8d2870b144e2752680c57b19cd0f6e1ed923e8053339c2bd8d010c7e10ac01493b29a0315bc6734cfd8f921eba436c23710d90fee1fd8337254d33de092832499cf19a4671c7c914f30d143a743e588560f9253ac7c90e9929be0188fe105d63842334c669136b0154016496b8c064f82449c7c9112519a653c8c6712d619ac4da871d14ea19a45378f830ccd19a653a864718ce1c74233855d13ee504462f892d0bd6208c131826101fa06dcaba86690b6d29d6633871d14e925ae63389b50e3a29d44b54cdd8856333621a8cc9868a47ba4b5c96b0ac2158c5374cc1a6563392634c42918d1319e2ad8a7891eb23d49d249b5936a29e638e890c94831ac402290ac936b11a4232855b1482149cb7a8a79007e156c38e84670cd622dc4da80fd222514ae090852a94f3156c38e8a790ac600fc53a89ce94f300fc4a34a7598be29ae2f59356949f4534a084a418e161c7432387bb278e24524bbc46908ca25da513c46908ca47ca4f0c03f136926b6176824a933b10ac8a549778c823302447c63f2c35113e215844e8ca353c4672463987d650d22dbc5b7133917f6633846708ca40cc81f84ad209d16de2f78a74881f06c420745a58f2a17fc0f683c888d710e40ea923e87771dcc30490be805b00b42fe846b0c120eea257cdb70f710eee9fe8a6b005a29042fe834707ee169453c89ad095e11ac1dd83d5007e293c2a289e08777021c4d685eb27fa29ac1dd852f842e202c4398444895f119c232888f059a0cbc51382a3149e0f54257446b88ce1194333863914f100b61b193fd14d61a54233801b08ca0a442978cdd066a25dc9f6802d1fbe3f747f284ad0b4a29e2016d3fd14d60cd44bb86a30d2a119c232828705d60ba4001802d0ec64a644f08cc90e36411481c8ccd20cd)))) (q (q (ReplayFast.packedGroup 6 0x119e71f8e870d9e3e521dfc113043609f41df86ed1b4a006c3da961e877f20b46c04113843609f46cc80511b6200c431087630226380ca56853d0e7e1b2a089cdb100a2366410d84670c4200c413e86df1b920efc29e86c11d3624d40188dc9022631f429c80371d3a4a4437dc6cf230e4a8a1dfce6f0966387c1df888e8dbf00c426784b709921b7c6e28c771cd6533c73a82eb0572383236fc4c9099e18843b18de10df61b7c74787ad0f1a1cb48b346df810a37843768031083e108c20c85390dbe321a37dc27d0a7a1b040428de10dda133c018841f084610643c58c830df61b7e02682b922ea15ec36f478b8d9e133c37f878b022614ec62b92a311ba23a4150874518d51e2e38e827d0a7a1b0415c8a410e95119e01884230832107c71b8ce108ce132426180790dda378415c8e351c5e45d42bd804d0dbf2724421462184fa188471b8ce11c82130c29e86c51c5d1886310882904fa223425b84c909861b7c52a878b14ca14f4a2c94ac94cb1b1435f8e568f173a446688e5e8dbf130c26484b704fa299429e86df0d8a1e2c74846df8dbe380a532c01b0f6a1ecca568e7d1cf21b148ec4a55911a12dc01886cf14aa52b473e8dc50b5a34849518a5da30e46ba52ac88d09921884414827d0a7a290474886c51c05290615c86ff0d9e14ec95188dd11d235dc1508cd4939334fc05c488d8c4220a413e80311b923a7c44694ad0a7a1afc74d893585d6223e15c8e16911b006c0188dc90d6609f43da87b30d8a16b43548d290d9a3f0a310c27d099e12ec2638e9f1cde1884728482984fa31f464484b7098631dc3108c7284370144018821b0595119e71b84cf18dd086e30f86311b62119c3a28741068e27240288d99126a086c414852d1482223c4464a41809a2232414c4110c3e011c883921e8437086c41449c99b62366423389350e7627224e7c6ad083927260188d6d1ae2368466a89978d66107249ac745286522366c98d711a164c1c6c048299a7a35c46bd92651b39119e02884668f3b0f44222421b8092086410d46fb9d36132474546e19c6e0dcc74f46678cce35ea36ece7d06e638ca34ec3d52291199e1b98da488df00c47028db906e6389222dc03108b636f46e983751a1d116e69a837306ee3462226c0310cce36e465182ef1c390ec60188dd506e234da16ac031059d086e03a8347017101466cc83b104360cb40188051010e0b2210fc06323b901461d8821b00a2087c3ce866900f210042db421f84360ec40288db1043e1e843d288e105aa52b4a2f8031009a11346e28de30de6237489482e9258e32bc67581610a32480a226d4ad009a517c19680310c62189c30f862d096e37246f586f311ba44a41748e0b284e32d417d80730d390efe0188dc905d6511ca56421f84360ec40288db10f421e6c3d288e1111a23748de821f29f637fa10fc79d0062223446e9129077e37146f182e9258e492c6578ceb1aa605840238073043e02e21dfd1bd077e1d746f543bf8062170436e86e100ba10046da85b705d2327a1d8c21b065a01446d880310f360aec22683b118ca322c63b86b30da20b543d2922518fa23742e091bd237d0ec66d8805104360cb422683b1077d1136211841922ea1bea1dfcdb10f361e940188d6d1b56361c6c986b3077e4964a6942d585aa31da1d8c4cf09761e9473742d5896e265a10dcd771b621d14028cdb11b3201443d088e080a3273c6d8846f105236645208d7100c60f3c018805126da237c46e88e5230644a43f68c630f36375462780370512024c1a6966310aa0ec410087a51d4101466cc846f105235c422d805114aa36642378d710daa09d48c182d51109014600d8db100a211bc10d882914821ddc4e483cf0062189c30f862d126a0b243c0844d14e6294c3d087a50802110c2ef85e3133621c404191491022245c4fa8f7d22323a1c0949173139929563bd8a4085ab36c4028846f043620a46cc89cf1ae21b5401886f711ba239489487ed18c61c7c16a8e8f1ba2313401b828911564dda520c9cf1b3220a46d8805108de086c0188a411ba237dc3598063053d29064e78d99105236c40188a5500c629044fb879b1ba929562378d7094831b3c018806325ae44a446e8e4f13ee1e846e949f78d660a7a4e7cc61139301444e4441d861601a420e49c9858635da414cdb100a220a470d87a51d123a6426582c3190120a66d8805110521e941618112928f0db44a0d66310e120a64148e1084371cec70d8e11043620a6264882884371cec7088e1b006236e43598dd90daa1c7431384190f421e6c37b8e251c52237c46e91832252222c9258d151a9205e410d894100ea0fac41881eb1c1a152c88d494191ca1fb446e912911be460c70d80311b721acc6ec8c4518d600dc63188ab26f20a22470c0310d661abc6e9488da6da1bdc3688dfe8227044c26684cf1d0911be0288db108de1cec6bb446f9b62014415b846e906f4e84438446f8192388470d86cf1c2211bc13e853d057631ac41b8e090d821d2a41bc0311b721acc02290ad0a06387435f8e2518b220a63d28e1688df0adc70d8e11099a0aec635405188de01449428669806235b41748c9680a319a415d80511b6219a4414832d0846106441b82fb06460c842a582eb1d4639d46f986b3281120de6d886691052014441b888d13921acc1758cf927e2) (q (ReplayFast.packedGroup 6 0x4c022eac01b2cd1170e00d95b08b83006cafb45418036581a29ec01b2119137600d93ba8927006c7df448f80365672238c01b2aad11be00d950888cf006c965445b80364872226c01b2955108600d8420883f006c6dd43d9803635321e0c01b211d0efe00d87268763006c859439580363f1218cc01b29010c5600d917085b7006ca4842d5803645ca10ec01b0ee9086e00d86a8805f006c01741138daa018c359803702264b5c10d809307a642749b6421b8d664852089c6d50d664b92064c06326f6087a044c341064901de026807909ae129450c848a80d70f848cd4051829611c201ec6d125bd00a60148db10f3201dc03580511b3200f40148db100620b1c3a28d710f3e107c20c83c51af636940898d8d00fe1334630815d09ba4a8469e8e191a1501de0288d99007a00a46d8879f11c21e646b88d7b19aa4bfc6d5406b807a00a46cc80511b6201ac0188d711ada35ec66a86b300d2242c03b406b80a200f4018806b059501de3cc8daa80df191c768406b80a200f401882c700e6021c07e8051005205749508031083e10441c6832d0c3e35b46bd91071a160dc45ba82db15a900f60288031043a0b3c10e80c91b6201446cc802900d6109420c8077007a088405882d5062a09ac044403d80ee087410d8db100a23664014806b007a0b5403783158cd235da037c0310b6e361c6b68da11b1a34f4359806f1cd10b5620c862700ee03246d880511b3200a40358631084a1ce42a882d502ae09aa16ac21d1b621ccc226403d80d618c4313803d0e661ce42a88315089900f6035803105aa0c5418c8ca31b72383401e86b3244a237c8c182890f3e11ba18cc2d50df2237c4ac9183062a0ba465391af192231442d18caa862b011c85542d59b421be46c388dd237a4a0466a421d8572014410e821b1b623664014806b0f3e116c18a85d905a90c56018841f08220e341148d3d165e31840fc8d0a85ab00c416a8e331b8a39f473f8d2114ba393a16ac8e10062489446f88dd230646f41ec8c6518de46bc62d421d9b6201446cc80290b461e7c03580311b0e35b46c086671cc1086e6d880511b3200a4035821b0572087210dcdb100a23664014821b00d6044a10dcdb10e7e00c46bb8d6d05d63672089cd8709663632064cdb100a23664014806b0c62189c06483170629032600d8db100a200a415287b30f6a09f415386a90e5a108c20c8327022636c40288d99005201ac064411380620b3c3cf84110c3e057c95091070e7e1b2c026921f089901ae20c841f0dda37841bf85d5078e459c396879f083e37842ea84190dda0dfc1e39167010a09f429e806b0d8200c4211841906760b3c8ba8327024a4a8422d8d0b1b1a36946c084bf0d0901ae018842308321b2c767833b059e0c9c0268125017100a616a821b04fa0144014853d0d8a1eb402882d5043609f4014853d0d8a00c420f8411071e378408986270c5a1ddc959806b0f1a459c6958bad1bae391448a80fd234a5864606406b84fa14f4362866712b100a600d83bf05aa044c10d827d1b32014401887b50c621ecc313861f0c5a00a499f86d306320e541d886eb0d52232c355845b244a015c46e91bd0b5231b42498d4118ca017403591fd078205e410c8cd9295645da1d8c62d0c6200c4313861f267e0c646de87ad0b5a343c10485410be90e5610d83bf005218b431880310c4e187c99f831900a20b540898411083e0e543bb85df181e3a5c3d643958036086c1df80290c5a18c401886270c3e4cfc18c8d99022609f43da87b31baa1bac35486ab091d0c6601885bb0b82170c6ea83951a8100a600d80511b32086c16a811304fa00c43da87b30822189c20f862d0d6600a436285ad0d520e3436686eb0dee177c46f91830632303c14482a900822ff43c08d368633006c6cc86b300a2086c08987b30f6a09f416a80290d8a1aa42d686eb077e0ec418c8e3306e234821d8c3b11c8500a600d805104360b5413e87b50f6600a436086a90dd61eb2014c0511b321acc10d83bf022600a471e8e751d5e1b4c912837311be23748c191bd0f5a0a242d480011ac2124c2dd8394805300c420f841100a20e3c6cc86b304360efc16a811308ce1b7422d86d3244a015c46e88e5237a1fb417785a91af6006c13e83731ce233146b28c89010205e410c802f005202e2233c031083e1044028838f0f5a1ddc0898db105d61f1c3e48c112dfa30121dfc2d50226086c6cc8051006218c4313861f0c5a372471b86b3077e39bc91288df230646bc69485ad1d3e4a4401b803d18fa32d415c92851c2e0bac74d43bf806237240288e3718920b54089821b04fa104420f853d1bc21b043628e9b071e1b843d6878d0eee4acc8b38bfd1ab634ac1ce8bad23f2385216ac113043609f46cc805105aa3944233853d02e200c46e480450d66457c8c18e0f05120efc3704467806237243598a851cdd0efe35f87151d350b560898d9905aa25646c08d870d662a1216ac9590436044c6cc80511b620b5413e853d077e1be446f88e522be1fb415c827d0a7a02146f086ed006218c430f87410e8a1b2c293833b22f64d846398a65041607fc3ec81dd1a9d0efe3558e2f008a1d043a2873b1c7a38d471f85030d9e42b216ac1131b3201446d883bf05aa3814717862108ce0ba465346219c0a1ccc310446788ce1cfc310c2eb1c79) (ReplayFast.packedGroup 6 0x139c3a1885d0fc127de13e827b1fae3ff47fa89cf98a205c2355c69f04f61b5496b912911ba1bd47c986aa921709f400c8021004e02e412a821901e23bec7808f0d1e0e01b47298f0e90bb01a44fb47e184fa09ec7ed8fd71fca3cdc7f3806912150e261b889f885c724441f58139026e09f400c827f0502009c1cc83c507860b8c0788c97192a0e24213460b866a3c0a1c4cf0504f63bfc00c87951e1a4b7478783cb1dee0e2410c860a87970dc48d7820910b90b8e13e83eb05020f0c1e28139026e006413f8027073208f43c6879529b24b7419689cf084e18fc50b825301ea1f8417183ca8fc309f413d84a708ee326c6488ff31fae3de43f08ff49937409c7f290370fc23e1a1e5c08704fa0a041e181b7078a1ddc09b8019004202e41e58cc31936217c2ad81550fee1fec88a8875088e0a5c4f54c9b94a247d45384c918daa129c23b8c9123024c8a648d01f1fba420c7bf4a1784fa0064010824d043216b47808f0d1e1e02e478386d5094e460472949cf84fa0064010827b004e187c2088d6d1ae2366488393b30d661b5410c84ff0172129c14f915725d2135c6c0491187d604e409b801904fe0084140827b004e3c4c6d1902b1b4a3fac07882e30d52244480c89cf084e09347c58371066a28b24e7c27d200610e421b95eb139e3d32488c02700320fac010813702723c4c0788da504fa400c13d8feb2056368c13f828107320cec488843919864b74835842701721b5412684a721063e2a488c27d200609ec7f595eb1e9a01a483586b30daa244437949f993ca041c50449cfadb60c0c50642e3847a324209cc9cf026e27e412d95eb01ae036c17180cd003200841f58f3d2d9a04e40838ec9142e26dc64d8c9d0171329e19891249937036c2b58a1693f3035c06d80cd1936102421c89b1196227e264dc9cf01ae036c17180cd04f6329c11f94750cb2326c1f18fdb05d20d148044c9b81ae036c0668c9b138a32ac52c4c9b81ae0b8c0668335195e32ac64d4caf84f64d8c1f58d6e993709f414089d707d6326c1e24cab89ea19049a88257082216742b791b2994f09f44f189b113f20cc411e864122b6095c4f5841128762864b4089ff19371ddc8fa49cf81ae036c066802100560a048b489cf136227e411e864104ae1044a1d8a1903da35624e7c28107d6521a39ec33b29b10d9605b82ca865703f4396832a85c70f3c066827f050209ec06d80d705c60d9439e8c9b194e32ac1778d6d139d32ae066827f050236744e7c4272982273a653c1370032008405c92dc9947327c7f382e92029327e17782ed1fb1326e6b582ef1b35273e4e889a1085a10ac51983d714b1265e11e863313a11cf617183cf06ca09f414083c30e7a327c09b8019004202e42ad80cd0d4a1a5c987871a8e7b0f3c96e80d501b604dc00c80210172129c1e7827d004200ac13d94d90e863fe47f0904f0d661b5485690331062135c81f4365826e0d9409e813b027209f400c802104f6265c7ec8fd71d863f8405c87430e7a3f942538fe7139e3fa24cbc2ef04fa0064010827b2bc609f425394d9132e3ffc83390510d66107439e9070932f1d0c39b8ff9209e265c8294365887210dcaf5827d0032008413d8f371e720bbc1748f491e761d0c39b92dd1e8e3d0c7a580b90d6653dc4008f3f09ae3d02171c0d7079e09f41408cc3193626c417183652b52486421889b7051e27121b2c0d704fa0a0466189b104f60d941c6821905950d9613e84092b690b8e64d80d7079e09f41408cc3136209ec4de8c9f194606dc10c81dd13ae19341b289b1046e09ec130881d1092598c16f82e3136e0cec7ec436586ce0d947bb4ca393620f3c09b827d050209ec90c95eb136e041c1698f3706ca21b264fc27b04fa0f3c1654c9d84fa0a04320935104ae086420483c299370334a1d4c91886210ac8a14c8b869a59523fec07b010622da0a9c1530ffa1982644c26d15e50a9e01887b50f660b1ca6c82a70435105e32a8495082d321ea78826087770eec8c2835899070d5c1ef8390990303640d94c7d865e535263dc333298a4d2263bc927125a24bc408882310f2092ca79813b088d31ce2b892ec98df17b4331c5630cc531b62b092a898d706fc2f7945c98cb048c99c4c63887604841334c618e3a154a62dd5750aa606dc38e954098b30cbc2214c57a7422312629c71500dd313e32c8c4da236569c20f4c498b2a07842f14c458bde33ea542c0d706a65142537d38b088d29ae24a8d9094cb0fe411649399272111252ec811122e3df21dbc185076d29562d9949d0b5d290688a91049393204448b8249226e1ee2050c0ad014200ba4acd2f524691aae6b68d6b0d561ac403b8fdc92171ab4932890b053e3e747f6839900ea05e447b88310bba3f7a49ac6b100c64dbc18f48e18072130403191d291970304027801a911f446c446c40904ad221e039815725411a6e34c83e106ae1a6c34783c0905b01a492b48298e061c6a3ecc05f19391e2e96391d521511dd638186e50435050682b8f4f02823b5a398c915123e44543f28263032709240c9824a8e4f11ec07785288dc3073c0ec803e82b7056c901401b8036447236fc01b110d1b7600d8d108da3006c79646cd80365b72362c01b2e191aa600d96f68d0b006cb60466980361cc2333c01b2909189e00d961e8c43006cafc45d98036))) (q (ReplayFast.packedGroup 6 0x48641e489b711c31ddc366c32f23e91a9e19685a58b4a197620094d88b4b0064015827b004e14bc2d294d901e20fdc0da89f7102e19743538f7705d23bda353c335127a25540c689428b4b14bc13e8019005609ec01381370b4a06d43538fef200e40747c7804105d20bac78b907501f2147429184ff20b240f435e88e108ea3b6443e8157225241bc9638f508d4f14bc2d2802b003206d413e827b102e251ca6c82c9079e0fac05a86a50d3e1a5c01086a70b6a1b342c1863d2232129442f8a71133228bc8678a46928f1e94a6c465d8cba406240bc7a129b11976297802b003206d47bd827b1fb235cc35d83771116261c4de882b11fe1da44fc8755202a328c1728817049514be29785a587ee5362297c27d00320084015827b0b4a18fc29794d9128e40747f890191fb21e6c35d901b0592404c05c84a71c9e237c46e865d2252402c92594a31f3e20c48064947a9b20f3c19a948d0e161c5448589668a5f14bc4a383eb29b1251e4b58a3d13520f5c5258947069a09fc4c68a23088a35cc4a0452f8a5e284c4d087bb124221e422283cf29b1268613d871513fe03b44d04a1384fa09ec1eb94d9059202d4509948c942f17cc9884a138e161a5c13e801904f61c544ff80ed02c2055c2458a6d0ea217cc3d290f893ff327c77f82eb1e0514be4c3827d04f6536416483cf010e02d451785f3291a14bc38a818518ba28ca4fcc70b0f762484a6c887907d655cc51445a5a9b2006413d80270f421e5c4fc85a513fe03d44f949ff894e09ec23b89ff21ca435484c90e10d7a314469d49ffadb615f497b49f984fa09ec1648697003202d44fb816101da055c245900720de407481e90591cb23d424fbc27b13e73fbc78b82e92039278e9e9844493a353cc78d9410931b0cbc5114321836e173213fc27d04fe10ec1904947949626a48a48a02923727444d093a5146524461fb8a2d07d6290c1a68401132604dc1e7827d0032008413d87630f460b2405c86470c7e246c867818514c2195ca3e858d09ae0a2a485c27d0032008413d82c901721cf43028477236d23c606b824681f703ec5148a4307ae263242ec92310c20c043e148338f924e3a3fbc64926911f8638e8d01060e0c147b34795924621843e18e2b060a38023a6c71d0e991cf62be930c8d5735ac1758d748643048419046a9897e42b230ac3fd29b116e652385631495169613e8019004209ec20083888adb0ff43d841ed84fa0084015828103da54a40f843cd88024f6a162c40101620b121e1c78119150e2605c82c883d309f4140843903d21e341e6432b87d61eb2171d13512ed0b760ee85b885332124a76428b8bbe17843bb81b7279904e619694d881f703ec1e983d1132503ee4c383d51459025e09b827d00320084140827b004e0e6409c83eb012e1d8c07d828b05320f0c16e86a9072603c410c8eff1e0202e425386bb1e1e1be414f88df00023eea16ec27d07d60a0414c83c3051603ec043813905ba51d466182e306562824198814d0ff621d4a6c8345088e28b2195c3eb05160a6409c80fb010e45a416e42e3804200ac07e926085bb09f413f89e505ba0b8c195861529e50b8e13e827f065a4f1216ec9e5050228244fc82d306620534af687f685330a2c07d8087012e1d8c1f5813904f610c421c84370db228b44f289f914120cd430a952c8517025c3b183eb027204dc00c827b004e0a6416e80f101ea190414585f708ee4e8a145c13704f604e41f5809705ba03ec14c87630032009c07880f50c8202dc13e802100560a0427a856b0c0a0a2c12d84770b5e07b49f986232432329439987b08517006401380f101ea190411e827b11e215b4171824d08ee16bc316914308720a2a171c0270032427c07a42dd9dfe0dcc7824299826e00841f5827d050203ec00c80b91986025c16e90b10432077439e827b0ec623c409b8697003257ac14c8389020e27cc4ff85ed05c6280a1c4c6970032284c50e85ed14460b8e2da856d09150b761f5827d050203ec09b8019004202e4661809702721a7c138827b243257ac14c82e3020e03fc2dc84a5143a0e241b982851fe63e8481081c505b90e2600c827b004e0e22171c27b07d6025c09b827d05024864af583c3086203ec09c8019004e27ac4f185b905c60dcc1c4ceff020215bc07a42e39fb635e44a38d4285333cf41b98f3681f70fac96e409787d609f413d82cb012e0e6409c83eb12220b8c09b84090032008405c829901f608b42d6890a81f7025c09b8019004202e40fb839902720fac1718439086e102434f828104f608640ee838d094a0e242d28f051dee3c2477f837101f5169600c802701e23e5c07a4389826e57ac13e827b1fe63f5c79c83891ef10a6613e80190f2a42c41e4409787d62444171843904fa008401592dd016e169409b82e3086e0fac1cc843929b24b7405b84a72bd609f413d80971fe63f5c7fd8ffd1e720f2c37c8f7911ba1aac8de84d70d8e3fda04bc13705c610dc1f5839908724b7425395eb012e135c14c926b20850a6636a86f911ba44a493992d700d23d0204bc39902720fac1718439086e04dc2c292dd016e129caf58019004e025c36a86f911ba44a496b80691dea3cfc07a84ff22ad025e13d8399204e416c7f28f47206e01a46288833012e0a6483681070f1a0a2e1458a028d57129c4fb80690d56) (q (ReplayFast.packedGroup 6 0x1b5435986f511be23748c191290eba412426b80b9058640b48d790a7191d051e0648f150146406c0ac80c11c4641cc02986d50d6603f46d38da91b56018c01b84cd02263a0c3f5902d11be237447282fb230644a43f6828925ae024c172834d2406218c42493770a26148442b88711002322c2209049036e08040e0807f04d6418c22584d50ba230ba064c0fd0146369c0ae8ed700c613340a394eb0191057636a86b30146406c039815d0a3e41242598cd909c6418c05b82c3205a236c8418fad1f1a05e44184cd9809a028c80d80b9058640b466c90630b4242c49508cefa0f63eb470c8f8c99b31b5446d9083191d332e10c8f8c8a3f0134051901b02ba01cc36a86b31b5236ac26b80b905de0b0c839902d2616147c35e90630992420cb628c8f9f1a08647d646bd8b324ad2051c6bd1dae332c82480a32076135c28ec2e91e2a4a1417590728147028c28e90568147028c7a78ccb209223540518f4f0d7a3b5c36d8cd905d2323c78a4cd9897e41b263cc54b209123562a590768a3b028c7a78ccb0a764122051cccb20921af476b8079065a0a0c149806905d23c54023851d026e050c82b84db0a7241dc83688d50146418a28ec51d20ae3964836451d8d7a3b5c1748f15008e332c824853902c241dc36d82eb20e6147407a80bb18f11af68368cd920761af401b80631996412426389130dc633bc83b4cd980c6332c824906d0daa336492b92c720ee33ce2a58f4e99b344a466c82e905d6129c78a928520e533be29c905699d714e483b4ce1829649ea665d06d26ea41b4259905705d241b4196828305263c549ba84a7097612b425b8ed72076418c66580470a32538446a4cd98d66237437a4cd5a58e3d3a668cef91cb9332e0b08cc785d23c52647cf9520d9174e367827d0296133464785d30dea412403088e51f5a1fb446580951f1a07dc1038f5b198b175c831482d857e0ad480d9005248e20b47a74cbd8d9e12fc99488df22be1ac43548e0f000200e47f68ed7057e0ad480d8913200932ee15f82b91fda4014af8936a996b232c7c64cb3840e08047c688cb1f5922362c7918a8a2b09a413386191119144624585150a22166431a4013802e004c0f84cb182e60e940fd81ca995f17bc62f413982724e92655c6472ca1328e3108d2a993b050c2234c9b8f1a494a64bd457077507f64378871222a204488281fd0491324638e8a1c9893160c93c45c1886e17022a0c3e10a81249619794368e7b18f439e46ab8d56000a393c6410e4d11d621489248087010c23a4c4380c649c2544c3d3219d29b63248eda8c2b0d1430a4a6b8cae3122363c4b30d8d108620a8420806300c4621429584ea0a52523c63d1aa128e611f9562878310dc1e043af87a20eba2e0d6110b81150621b854089bb195426e4a338c964e72362c42d0d8928be3048cca88df0fe49da4423850211ba210c4230841289e2b88a191e42090c12084a3007e00bc24291ba943b13d42b88efc86bf0d7c3b04a138b1a17dc53549f981fa27de32a961893cb00a450c49dda322197a4ebc40919b5272e19687e11ee20c0c86449c194ce3114530495592aa11124ded4f3060e50424d8c40103d526a61a696769343289cacf8f4b060a3ce24c3c06d24ae41dc925906892b359848eb437d87a20d341be49338c924aa4223813d2975246e50c8a888e6312544ac4677888e21c430fc81104950f16a8d8377221d0b763b387650d1907a61f383c4827320444628c4481f725ac3538a3d01f604e446188c5119e44544918811122e21e412487b9030a1d8c0f48a390c8a0b744c38ce513ca10e413e82810f8211143bb83cf07890b76322893304e207dc4d089e504c6441403381c5032504e607d82dd02721d8ca80861f0f710b7613e8019005606140da824907da268440782dd13ca44544918a39220a33ec2f1c5c51c2904e607d82350272092c4078819222a24840f487bb1472191467d8c450cc217b44c38a2f13424c144f28a33220a14042df8898827303ec09c880f1032445449081e9147231144d4898683d307a42c685f922321e344f286190cee178a09cc0fb0492187c09c87ba8c3f24cc13e8271122a445430f81f707da268416e89e514721924131910500ce0714398461f922a44544908987188a28e40f489e524fe07ec88241398272261c6228a391efa07a431e89e51362246a09cc3ed0c3d03ee21f89bd079e03ec09c910f088e29bca8d876310e221dc0c28811122e2284125861f8c3e26a451c49bd93c61114a4681b30ec621c443b870b019a20444508249030a5c44519863d1bea11dc52e8a2f147226de2f68cfa9353191467d85ed0cc228bcabc93051465187e7be86190c3e18f44d48a3313ca26c628396a8935308fc34f869703ae17ec11785b500ee4ef24d0c27d0502597a4bcc3dd215d0ede88784470ec621c41db8392927b125401446a7927a25e44b589dd1342270435385eb0be617bc4e589d70b1a1e3491a46a78d4e4e0a4d0c64707aa55cc988886f0bd617cc2f789231396275c4c6c7c10b1a1ddc91a495590de445449189d0927b263449e93e313b924f649e87772df924f649e89c104f60d6430489550ec610043d6499991d61c8a4c6c32d0cb925564de894387a2278a49ec27d07da0b744eb8281198626c4326893d036e098488a886f0272111a49ec27d0502) (ReplayFast.packedGroup 6 0x19426a90630dda129c196805104fa00d402b820b040240b47d681791bf20ed401782af22f61134a3c4065809a134c82b84d520c61bb42538035021a406c028820b04020194816410d806a16b483d804d09aa418c1588317056e3fb48b3902d006e0e6438440659f5a37e41da8547055e3d7c88d404d806a168c02683cf267600d2026c0350b5a41ec357902d009a3fb413d85a3057a0b04159906320363b5c80284cf00c64db448988dd11c6239483b912922fe1fb49638c431e9e3c542a588cb196622042fa404da05a013480282b70a3a406a026d02d009a00d42d6907b0d5e369c36a80a320360b0c76b803700c60164831936d053e237c46e88e5230644a43f68289053a024c1b682d304023d8a02cc5a30069013601a8059200a028c80d82c30099016601a82bb009b3b5c26780418b46418a01ac1f9209201040268fad021a01648168035203641b47c6830320f64d3c70c81471dad01060fc904900b240b4020906d1f1a129c2718ed700ca056a026c04d021b010483686af05c9013602082e500b240b48368f8d060a3fb48d7918311be07e4824810d008200d480d934f25ce3b5c259804d2162059482b430583f2412402c902d006a406c8368f8d269e0afc76b41f9821a01648168041006a406c8368f8d1b5236ac26a81f91fda0ac480285a10b3e166483d86af1c323eb41bf86e5256a339c7a780691f6907e60868059205a41b483f8f8c828f0ae4802410d80b240b40208035203641b47c686d30daa1b3c824900520ee13541588de91bc20ae418b8fed1f5a16ec76b9167235e01840fc81730732043202cc035203641b413580352036081c02c8fed20da051c3598f8d060641ec480888a86071684020414780b23fb401a901b028e0b0c76b4147a0da0a4c03184bb099a412482b85390606209c894814705390c0e0208f8d11160b962d0907a828f14ec6734059806a0af480d4041806a406c02c902d028e41b401a901b00b240b4135906300823b5c2678f8d0d660b94964900485cb00d480d805905370adc816426b8daa081e15b900480b30164824906d20c6010476b84cf006a406c7c682071fda044c84183cb200a1b3c1cc9077062e459a103d06d20c6010476b84cf006a406c7c682b1200a4c7429840599f1a418c0208ed720da133c0328059205a056e96a829a80b341b47c6906300823b5c01a901b00b2051e15e8fec80b3081c6384041a0c601047f68059006a406c8368f8d05720b0c80290852059016601a901b20da3e3425b84c92092415ca67853920e641dc161902d0df646ba020c035057e406a01ac15b209200d40208fed00b2051c7a7906d1f1a0b9427185a120f60c0c82b84b304d50c0e0af82c1056a42c481690051c323eb2135d06d05ca168483d86af02b6412436986f511ba00d40208fed02b609ac82442e5806a056c82480411fda41b483184b70df22374135c2b50eba40120adc03500823fb40a38f4f1b5236ac0ad85490aae0b043d6415b9b5636a426b91850c7a1af201ac1471e9e41b47c68da91b563b5c01a826b02b6412417284cf20c6167c35e42e58a763b5c802806320da415c0a580910fd244a43ee88d482b73b5c135900520da3e3401a84bb02b6338482b415ba0da12ec135900500c63e3401a80411fda056c17290731d0652f4472814508950b967c6803500b241b4a68950520c5056e83681471e9e01047f68f8d006a09ac802815b20ee1ab4239415b8daa018c02c830512261cd43568f1520e6148c0ad426ba0da3e3401a80411fda0b9483986ad060641dc367826b209212eca5e80650dea052c0a288e520ae112e78a87ed26e24b34831426ba0da0c0c83b86cf05ca41cc35680411fda051c7a78f8d089614ec37a905711ca1fb4135430385ca41cc83680411fda051c7a78f8d056640b463c84bb0da6539c14d42e5a0da01047f682e50fda2394181936520ad0c0e3e7950c85cb41b40208fed00b23e34135905719325434a689049094e418c03292cc84d713340a58095040a0acc8164041828e3d3c8368f8d0082028c359900504d63b5c17590730d820b9446f918305d246bc78a902d00a6148c0ad882920ae174c83b42e59dae41b418182e520910c0e76b906d0896152c181444b899a14ec82b42e589761d62135c2e905d63c548398523248d051e83681471fda1acc13582e51dae135c270904920ae1b1c92c8e5c85cb09ac25381471fda41b47c680410fb20ba417287ed1e2a41cc47286c10a4620a4181d2c120ed0b960a382eb1fd909ae0a3851d1fd9056629c9048828f41b47c686c9028e00ec01a8f151dae0ad48028303258e20d441c912911da224446e815920921b1c82b84e111b1051e0a38ed7056a051c76b86c920da401418192c7106a20e489488ed112223740ac90490d8e415c27094cf11b241cc1768f1482b341b43648da91b5601dc372867f20ed051e364805920da3e346d48dab027e051c1028207205a418c1599005258e20e43f688ab29f2415c25384bb0a2214dc8244147828e129c0ac815da092134c028905682b3051c25390a90fd246f402f92d0828f42a43f491bd0f16401409f8da91b5646140a39049297a1b1c839851720ad051e50c8de08193028c80d80c91e2a014c0ac81471dae057425384c920c60b0c2d090b1110e33bc816415d80e6028c80d815900a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41dc7f686cf197a141437a8f1511be232c8c191af1f19018601980090002017c27484ef1dae013c816903b20da19f47d685d70072415c4558f4f0126023c0fb82051e2a07b465a404f8012000402f9057006a406c81d8ed7007241b4040808500c2237c472915f0fda372c967809109fe3c54027814080c3002401a901b010240ec994906c80bf000476b8009207641b4358805f0fd21fb48de88e5074204fa02fc0011dae00cc83680092076018426c853b092a12648318f4f00be39b418f8f8d03ee08049848fac80c3002481d80011dae057c8364035801240ec0008ed7007241b403288dd11ca46f43f687d91e9e00d429f853b20ee41243678490806b000476b8009207600e403288e50fda1f647a788df22be00d4802827d006641b4358905709d2052c967854b0122025478a907700c2174c7d6902d1196056a028c66f22d9010602f8cf2806b002481d80011dae00e483686b100c61b8c489905720ee056477c803520d90006019906d001240ec03690050002415c272906326d600cc000905709b641240368ef92009000600090730082406c036900501463fb4025827b20da1b54004903b299a014472c8f1520923d3c0ab80c1192601e4923921f0a4a1b12000d06d00da401436a8041203600cc004903b0d621bd49f888df11ba3d3c8af875d2092136c82b893b0002244c46a4041801240ec83686b1021a41cc02090570a06044c3548045057e3fb2089d06d0daa051a086c10d0e6e41da086c00920760afc7f6906d0d621b3c0209057299a3c547ca8f4f083a051a020c03320da002481d84e51976418a019d06d0df205748248145001240ec0208ed7007241b435888df11ca457c3f68dcb09fe043478a803320ae22ac7a7854b20ee1b3c027901b0dc6174c802404f801240ec8368681009e4c7c7c6403380823b5c46e912902ba41240a281132036021429d8539056e00ca089c8e50fda05748248009022640ea086d06d001240ec0208ed711be457c47287ed02ba412496792d3021a415a0aec0092076010476b8c8d20d905160208ed720da002481d815d028a057e646904882bb4c748364145828a415c81680092076010476b803920da1ac4455867d1e9e3eb42a590770d9e1bdc46088df1e2a457c0ae906326ce39dc7c6900504fa232a0aec0411dae41b4004903b0bae0dfc6f0869f200a232c49a815b840a3e320a2d02d001240ec0208ed720da051446e88e5074644a482487ed0cfa3eb429c853b1e9e017c18f8033041633146f04145801240ec83686b1244a04fe37b80c92091044e0208ed700721f64086c53b1e9d032683686cf19d502160318206810309ac836406da0da0ad47f681710012314481d4041801240ec0209005056a3fb44e7906c80cb1be4836404d86ba5072020c0411fda0afc80d804d2092019441d8f4e80cb41b4004903b0d6201047f682bf2036013482494b720ee014429f905680a341b4004903b0d623342026c0411fda0afc80d8051009a3d3a028c009207641b43588e5900d2415c4898cea809b01e40208fed057e406c025906d0daa002481d86b10a9641dc48992c3000201b446f88dd215a3eb48af912909fe20b478a94cd20ae057c7138ccb01710106836804111be00d2020d06d001240ec022915f1b96010438a90728083028c80d906d0daa002481d86b10e6e1d0c83b905729ee107478a8f951e9d00d60048f91207500ce802907719ce48ea004d06d00823fb40048ed7009a138482b84e320c6129c01990490da600d402888dd237a16a43638fad1e9e0324802827d0572232c663901a80a301047f686b3009a129c01992252091010601a8051009a129c01990490da6002476b84e320c601047d686430b5101060048ed70082016615a90048083002476b804d006a05e410c85ad20f61abc03a84a7006620c4824403380123b5c26b804d20d900268368035009a129c01990050012412436985ad20f6016426f906300823fb463888d70416080446e902d1f5a46f404083b50fea4662020c04d00b2137c8318033200a002482486d3094e01041598081205a179c7d6405980664014004804d010e1fc401a403380ca018c02684a7010e00d40198fed043e016426f84d320c641242d6838520f5016682b80c9028100ce019804d094e0af480d8c431e2a09ec01a80330706324c83986ad009a129c15e901b27e23d3c4658fad1d0623748de86d50b46418c65985a902b900ce36a804d094e00d481680590226406c7f6827b00ca00cc78a8ddd18aa41ec35792e72d8a23747d691bd1196021428c81631bde03da042c4a7010e05048ef80952092082c26a906280cb1b5402684a700ca00d2028c5ad20f500ce0198063094e023c73b805080b3043402c8009810a0022086c32d010e0b3202cd02d028a010403e8f4f027e043402c9062828b0cb43354051a0ae137c831404180a2406c00490490da609f402684a7056640b40208f15006605148e54041a0921b4c02684a700823eb402c85e720c5010601a88cb1e9e04fc020810da0921b4c02684a7006a082c04a80658fda16b447292e720f50146004904900b2418c14d820b18e20ac47f6400984fa0134253803509aa134c831905700ca41dc367805120360ac47f680371f2623943f688ab1e9e0adc816820b03fe00247d688cb1e29014602684d320ae) (q (ReplayFast.packedGroup 6 0x36b4196808f01760f3c0648a0914520b4c223839b23850326140827b085a576c1c740bba05e0b0c76c906f006e1b54234408f812a09ec7f7832d011e0dcc887408f812a09ec7f7832d089221c448b87b90f760db4385808e814702544b5806d14ce09b404b8a3d14960f441a68d4310e20cec5118dad2cc502564b5809514ce01b4196833b14460a3ca1082d314062a0411f826d088e025c51e886f14960d3449188611aaa310448d409580da02543238741014615842b18a5901222942051c7450e821cec196827d04f641448298ff91fc21984464833b0ff628341779652812b0cb465c806d0e8a1d044b5832d0ac2158c04b8447221e29bc43786b51246258490d870f132e025400c827104f6009c52480f5126e51247f282ef1e1d02562b18091005216e46aa8a1914e1024627a873c811f36b47f7939920e90216078808181ae3c5a036c34500da0cec4a7406d92ba0cb4042832d00da25242238871122e46944b3856f09ea08fc00c80270e7a57548448029019a03c450c892512de1c4c387864b12ce15bc27a8641065a111c437892300da252411f869f00421f0c390871d25c202044b991ed09aa00a484584a481030cb4223886f12461f043bb8871122e24c413887b9270646543b187530bd6221445288df0f5a159c37982c309963b4a036c931065a09c411b806d010203341698447124a21bc438870f222a248c430883f122e1c4c178864f28221f04390829707521d5c0bb868d0f720db442540818102483c4b340858e1629ba040c64114de1c2c656406d8d4e25ac4b992a90cee546c8878a6f245e156c06681850ec61c2c28385eb1ee6467c4b34065a22a248c14b93cf1c29017e3138058809f16342fc865509425542022c72d06760114027879b08021d3c2b9857b00c2017c13d801904fa0e22030c2a52cf9017e19d872d008a013c3cd874f0f2e1e348b4805f00b20194095841928f1017e19d872d008a013c3cd87490f0a1e243a7857b0ade1e5c17d80f71e2e407483e907920de1abc36786f311ba23a417487231fde1bf4361821a809f1cb419d804f064a0a94a6c80450f1a1e248b4805f25f61cbc2b9862700520184032c58d0bf2195411e863f1f0a44648bb96b280c30cec396805f0e921f24a6c80450f121cbc313878504364bec2bd85770ae6156c0278325054a1954b0c85f900c21b2424482cf0172019407b887a80cb0c54a11802e80c30a4c3c687770b1a17e42d786cb2b360a0c15a828d0bba08c407b8eb900c201945698aa915ba0d341e9837880cb019485b8ae480cb0f541d7901f1e0a40a42848ad680c32a5c54a83af1525017e396833b009e1954a6c80450f121e142c685f90e16000c02f873f0f62589c31382a709f618d48d185ab20f241948378f8f1e5240f202fc58d0b36523c26e404f8676536402287890e5a16342fc8655009e59343d896270e9e1c2c3138773054e14ec29a8003292e18d49de831d0c7e05fc93b8457085d013e098812b0676536402287890f0a17e43c98059009e14d427d91b725f61b0410d40598c7e0b5488c404f808a1e4c098812b067653643c687890f0a45a42fc8655009e4bec39785730a76086c9de8059247a02ac3344059826204ac09294d908ce006c0e885b501721b24167404f808a1e4c3e481310256049419d94d90f1a1e243c2872d0bf2195438585d50e7e000cacc854f0052177402c821b00be10bc027831d058e00d4148405f872e5cac2334059a9b21b0436185b5059e0c5494f404f85b249dc02783970ccd013e3af817b002e4c2c2da4045867645a4396858d0bf2195492885df246a128c02287b50d221cbc38b84fb05b21c2c9f780030c6a18fc02787af0f5a46743e4873f292e10bc2aa82a3063a1d6c213404f8c7e03dc1fb840107d648f48bb930b052216d43d089f2808b45a432a85f924a216342ef84a3009e128431380450f5a47a420083eb22f1013e19d872d00560064a6c85c1136101162c686550bf2177c25084a324a206dc91a833b22d2189c10d87ad0f4e0fdc20083fd07d61f1c91e917703d644642da92ad1ee6009431f86c10d924fbc07992fb0172156c29d82c91d720a4c02286470cc2230c46288111bae5b8a022caed15ca522456d40418e9e1c0c3a84039825a049c01786212ad500d619d8033859a012c163400980ce02f43ea4001a0da002481d8001097e415c256904901921ac4473906d001240ec00084c71dae12fc82b84ad209200cc7f682bf203614e42619063006a175c7d6898700b100d683680092076000425f9057095a41242538de1200a14ec66a4033806640b400084a7001240ec83684bf20ae12b482480c90986418c2638ed708ba36a46d58273008a00d411082231f5a3e340b991af06e2209c41591290ffe429c0c89005048a378415c853b0a66406c7a785d105d2019c78a87cd008e058428d80bb01e500d6019902d0002129c004903b20da12fc82b84ad209203242638ed700f2130c83185b71e2a0ba480d82b902ca401495080b91f1a005c8d788272252429c7d685d70a764982019d06d001240ec00084c71dae12fc82b84ad209201e42619063094e089c16185b720363c5416082e91fd90006836931d009e40b400480010066017c2749057006a406c81d8ed7007241b435888ab0cfa3d3c7d6806100c6401413e80410562) (ReplayFast.packedGroup 6 0xd3445a432192d637bc51f863f06422a245268439092625d462e81af033a1364133911b28da07b426dc625049d136608d8448892725ac6f78a3f19ba29a45448a4d08720f5c325846308be350c43788af2afa1732190c96b15060c842498974864325ac6f78a3f0c961c541908a6907ae131e8a091a4864318fc22e846308be11848ac935d086a0334071850f0176227408d88af0642099a249c659092325ac106939714d1083621584350419123e4d9894513861964091924088eb1f2423a448986924592240c7810b9611ce3f1942888e3118c230864b11310f16231845f07890eae32583aa88d337944d1446788ba118428591a488b708d411b844d928a271c66b89b28757118c22f83aa88973174076944a8893045405d8c5c883f13d4845858d0486090420f81db09464ef220fc113005e12142d8441d890a00ba1e5c64f0795101e2f1838487b31e3415343cb88c2118c11b8897123e1ee4434881d10ee1a2c3418ce512ee0c5c4818768878b0a749a943c187c24f5a1dfd42b08890b6e16d87d319c90ede23184610c964e7c6aa43b586ae5602140c47705021d8ca4191b70e1624248d443b1892a36449dc95750b261654b4181770902057a1d5c29d116217321d1d1a50e2a0e8648e889f0a1d0e563b187bb071f1c2ca41438988c6117c3c085ce870b08dc23184610c2e20941304383892a4a54acc437f816a17221bcc70b29910c8e1999538863f17148fa431d816608aa18cd5fd13a50c5e3458687124e20744388e1504c24a4c22241678166059a18ac81d29e50c1624a89d8860713e408942e5892a316a16dc46308be06fc2e642d58cae4ef2164c15d04dd0a661698298858b10dc151832312aa106c1e794868583445449189bc8567220c8ae8ca8853f013c31f823d092a0a7a153c04f0caa18fc11e85f90b1a177c91a829f894600a484584fb09fa006214ec46108c621a214dc437285d0a4623b86070c7a06947b5934b0b22039c05084ee850318f4a8087b9030a247cac5934a84ff15f4277424f805a093c065417d85ce0b8433b401b8cb213d4320815f02fa1064208916d0036441a0bec23d02fa18d213ec333232909ee6448c1084e31e04417426b8ea63c9a02fd1db0511006600c805e80b3006402c4039803200e2118c019189d089e00c8ca284470064513421f8032232a050c0190141087600c86e0843700643ba421380321a6a106c019189900b600c802c807f006401f401b8032006a105c0190dbd081e00c86dc840b0064368420180321b120ffc0190d0907e600c866883e3006431341ed803218820f5c0190bb1064600c85c282ff00642a0417b803214f20bcc01909b905de00c849282e300642474165803211c20b1c0191471058600c846682bf006422d415d803211320adc019083d056600c83d8829700641e0414780320efa0a2c0190761050600c8394827f0064a57412d80320c62089c019062903c600c82da8177006416a40a380320872036c019043500be00c802e80571c2ca9040278e7a18ac65f402184a2094c204861922d9006600c80a301760084013861500da09ec13f80f1047a1a7c34b827d058a53641e783f707d60b242d28029141a264c5288a2d1486191c2f9834d1512298432b863f0b1a17e401586350516205c03b91b68057191c169806d04fa09ec3ca89150f760bac85c4027804202ec0518615004e01b42d2806d058a264c07894d914a20fdc1f585f3145a290c86f8a890bf22982013c06d058a09fc13d861504fa251c40b85a5141a264c16980f129b229441e783f707d61e6c16485f3145a290c0438e132126430c86d90dd06da0ddc1d58861100e084a010c0270032028c05d861512ba45a4506942114b219041698113047a01b432380210812095c066812d29b200ac488901d0e66242a015c61512ba01b413d94d90ade0fdc488874b1ae63f6480c8a2d0e160db49b4402189ea1964506806d004200ac88d916d01fa448438e812d29b215bc1f5854f1aee176c0f841138c2a01b413e802712ba0cc4ad98a0c81e301b413e827b294102ee00c896b0c2a299c09680ba81470064036827d04f6536416480870042100401583eb03d618541fb83cf014602ec5168a4313262a2431f820d037a29840c28faf0f42446205dc06d0a5d028e036852f13d50066036867b0032009e03685a4803304b400c80bb132625ac533806d04f6160c01380cd193e05bc05a8a510be601ba013c27b00da1aac4e2896b0496204440c88c51242028c3dc87632bfe279200cc9c50032009c4ae80f100da09ec4ff945a81771a9434b8019004e03e405d871b02263c42096c06d0cb9049e36c96c30725044e38a8a5880db0d1c036410d81da190432c8123111d03ee2b880ed2aed03ce066922a819305cc01d8008817727140708a58814727044c94097a34a1c549d640958e3a4f1a047c561197102163248c7a80db0d1404a808f014601b4196833b141a025c1699421148629640428641017603340648def14590326a108a5905a636c46d68daf04f60d34203886126d2208c48a870b0fee1ee44f587630cb215bc9f984f50b3a48c205dc27b1fde36b478b825705de10b43dd91c11459021600c8027010a2712047c09504f63fbc13e9007065a023c35383c501f602ec1e783b6811f0cec0368097012a09ec7f7827d200e))) (q (ReplayFast.packedGroup 6 0x441c2d882530812104423f91a322da031409644798cae16340ce81af083239ec096802f093a0b5220cc6570b1a18fc11e82692236223c09684192589119e4f3897713d91126b3684e708f205da105c2050416268c224871508cd112610589a30c8e118c22f84610aba266c24a8d830743226416dc9152349082e105893f2d464fec204842d132a262416d897f0cae569c224911a85b7191c2318461046e22644378915088a111c3dc87bb06d20b84444420b8bd6082c4d1821198ae220a105c20b0c8e118c23082110cc2230c44c8dad0f9242dc4ca42118ab6158c4cd84f5082e1c9c00dc1290035082e323846308c225fc11b889910d2230c493881d11061984a0894f31346156c38e80fd2101081610583a104221394102848f09a20b6c4bf44d1891e195ca3a898f09a208344ca44d18c8e118c22f84611e6a20bc4ee8d8f1b060e942eb8d38891f191c23184611e6a18046c744818cae046c1348481111d0816272864708ba118c22f846105b6149479a865f118a245c3dc848f27f635f46c78d8309aa37bc8c28d690b460814684837713cd123e32f88c5122e1ee43b188c9112a117422f852f040a252c26889f50c7e1634247452f88ba35f42d18d8e8a4b18fc16d84e50c8e117422f865f118a23240378917112a1ee43b1852513da195c38a8a5b2bfe294c268895f01da136444745258c8e197c46289170f72233c43c882f0d161a1c34184e32ae649f43b444e58c8e13946298a7c8a470e8ca1d44e588ba118c22f84610a46269c29289711e6a197c464889509a229cc22e84e48a4b4fecb518a63085a138c51d452385b61444500451f92ae25dc49f42118742082c10843a3819a0e8a108c96b1516084428f8523140a193c6f289ab0a4a11cc5264525846e118c2309347234d148e1e787c918e9147e4b58a8b042229a428f8a050cae148c51f9475149a0f5422689aa8a4725ac1eb83d1135644ac526451f92d62a2c108850b10de111c32782370d161a1c344829d070a249c40e87c10f8653cc1d282a122c61e0a285c64f077f08dc2318461113108464b58211140a193c28583bf14d114763bb82a6877f08dc2318461077d142e4b5850b1bca26aa285d40312d60844502864f030a06c451f9287149a142c2d183e32049142e22e83e3203d13a650c84f50ade1ecc014873d01e217dc23b849a842325ac32b84e90a16061432b896b088a21cc40581a5135608440db85f9053e4ef2102c65708ba117c3388435270203048b6820500a640d42eb90308a17195c4b584df09d3083453444df8c7e44643b189e2891f17dc2d9448181c604b2226c1d70c02068c532441da34a0cbc89e43ff8cae08321e2c59503c2066c98c43ab9432088c12182411afe047c20e43a192d6277c323846308c20e841d583c509be26ca1e2c25b08990eae1d089c712d6277c323820b13b21174231845f08c23cd432f82371192317c4d988950e3a370c4bd84d1139a0c142b992e11cce15844e943a192d6277c32384e91366082c4ec846308c220bc79a89dd079e0e844bd84e307aa26fc1da89c28743195c0eb912b1a720e944e142db8c9213a2105c3a105b626cc10584812b96270a16dc3a105b6271c4b589df0c8a082c11b83ab078a0ffc0db81c90eee270c21883c70816501216dc3a112d6277c32284e912d60e844ef82db10ee228469142db874226cc4b589df04160b6c2408777138607542478945088e0ccc31c89b8891f26cc4e181d5026e123a1d0c20b0a1614746f283a10c8a147c274894b2b9612044ad451f8c8a146c52d85612761146e322851a874325ac4ba8a830e2a036c22e846107421eea240c64b08c6117c240451d8a16082c12a943b0816102407480e30a3e03344b5845d08c6118428e8a83140a08dc326850f8e2a226444e850e8a3b1914274851c8a43073c0ec802c8a3f25f408d81eb04cd145608d85148a3b033407480e30a2607ac63243a388ba11841d1451388ba11841d189fa8a17082c681850a89b7095c204811b04ce223c0e984db03d5046e08d8115005d142e10585130c8a13a46f285130c8a142c288851b13d9142e0d2894b04aa59c4285451b866a46aa28cc43502c9144e4b589750a222814325896b0b76118c22f8de514d20cd463d844704da28944378a3f222a22bc4ac826104c6172c52681b701fa1ddc2b7872d05223b148a34511ace2069412a850ba876102c073897d03d600bc20486090a130be4133450588760574133420b841625ec4b589ab0a0a1ddc16d450592d626ac16d8781131e25ac4d5864508e626548d589dd18be0f3c38e832d12d626ac32284e912fe10e4a17832f1305093e28184390c7e099c88d81df0c4a00b412784928a07046ca3644e988c6118426fc2371e6911ce215940485b71914231845f08e64c6a105c4df037e082c4d981c1138610e4abe420b85b6191426f81bf0382082c274845d08c6118479a89dd1afa363c0fd85a31a1113a60db89ed148a10e47dc44e588ee181472644dd89ba462a271c3d713b9082e21591f1037e10ac0e0820b280a27a2105c1b726b6082c03f845d08be40c42d1904089c310ac66444df85b6117c23186450b9a1f8c463865e89bb16440af42db92d60b6c4ef449381764a5a190c185035e067410881b702e10b6e325896b06420b6c50243898c961e040e0838907a6) (q (ReplayFast.packedGroup 6 0x7ac284437d800e25ac1368a3f05f228140d889df040a17ac32c820d14d20f5c1be8a8b0be229dc1df849115050efe31f84f5197e11dc2b585910a521c9c0e5815f09324bd21bec96b000e277c17c8a050cb2083453481b109bd0be60d8800712d6277c31f837d08b625ac00382f912ea09b451f83d71a86193c1df886e85f3116c003896b046e277c32782f9256e28fc1df886f12ed116e003896b08b626aa22ec0ab1eba027c017445b92d6001c4ef8de514d206c410285eb08b625d4327845c88bf07640e5445d846e118c2308899070a21bc0db8fb31a85116e4b5800713be50ec11b864f05f10df69ae8a6885f303344b5800713be1174231846101da143c541424d849a06bc20c821f02b601fc16a41b192d6001c4ef82f9049a06c451f81a5135606bc0ce845b140a057c118841908720df4545445b92d6001c4ef81a51356117c22d8a4c88bf06f4327838488b7001c4b5864f070a06dc4ef82050bd6101c545829f25350e2639685c085f325ac00389df0c7e0be48ac8a6886fb0e2452642f992d6001c4ef81b1147e06bc0ce81850c7e08f410285eb05f22a0c22d8a0508d2289422f8a8b0b1a195c240948b12ea29348938871109e0df43b191972bfe120c01491d088bf25ac00382f91506277c0d289ab036228fc1eb82050bd6117422f85f114ee11dc92191b709ee13e40f880bb08f2127c8738fcd0f2e1714878447992d6001c4ef82050bd602ec041807509d511a6003896b13be06944d581af033a057421d934104de2a2c0d88a3f071229340f6826684df195c096826e88b725ac00389df034a26ac0d88a3f12ee103c4388a8b08b60114512445b846e001c4b589df2cc60d34153878d14990be638a82f8863306fc1c242f992d6001c4ef81b1147e06944d582e385c61eea14ec15f1e550a2e3b993be800f001c14582050bd6117417c89cd005217b44ec86550b1a191c14e89452d2226cc6eb83ab1186274c182c55d0cc10a76003820505f227342f689d9008a26e4323858d0516158c182829d046e26cc6e1827d138d0c16323828b000e08142f58927103a1f043fb8777246626ca17cc45d0ae60c1417c845b0632135c6be4319800e08142f5831913a6158474a87c9216e271a22dc007046e26cc2b9828b128a048c95f42f9800e0be44ec86450516118c2308471076e21a448a89c30f72249c1f687632c2e2582182c007040a0be44ec86450ae60a2c2f5845f2b8a139c0598477128a274c2b08e67060a198217cc0070ae60a2c10285eb092a0be44d981d7076110162c6841709ea32fc10f91a8863308142f5847704fd0c1614e88c48517001c4bd8305000e251432382050bde27642c685f3139a17ac23184610caa12542ba92350f1a270c1c1892710d2101422d83d505150c16003897b0c8e08142f789d90b1a17cc4e685eb08d226cc32b948b13860c1491a93bd0eee06dc3e08929125a215c4508c8b110626fc3b9831888d3001c10285ef13b217cc4e686470bd6195424a93bd036e0e12233c4a303950dc6a308efc85f3191c11b8385053a06dc49395670bc9072e07380ef005d03162518d90801f0a9c14f94551b21002e007800b08c6118411b8899070a21bc0e583a50889001e102845d0c8e031400385ef06e2119c203848f08d211e46f781a514b60be451a8d7d1a120cd46ee910f06ee35a2247c00706e2148c233447993f625a44eb825488cf17bc4d185ef0c7e191c2f5840712fe119c4ca90b70ac224fc32c81230746223a233c42b0f924ea46d683b7131d0dc600385ed0bde117423c8371093a123c4ca899b08ee1f2481e4371800e17bc2f6847908ce37bc22e84d11afa11dc4cd845d1afa37746b481a508ee34244b18a3106e20ddc19a93d089a3191c231846111320be4437851f12c60a462be829088f3191c00384070bda17bc22e847913ea25fc0768de508ee252c4f68d7d05f1101e2318461046e4e7c203449da2b64d440d28994891f039c07785eb03d6379412a81a514a61024ad08cbe88cf5a8c20480ed08ce266c26c857f2b1246a2233cc5d01da19042334479a87625fa233d671032a136a003c64708c611840038a01046e226448a8467234a29f2233c64708c2118c0038a01046e2264434881d122a1eec38580fb12e20be43fb8a631126287a003c00714c610ac21a8467117a196400d911a88cf001c5318cd712e2191c231846114fa220c461889908ce37944d340078c8e11740038971091e17cc5398def08f228ec6be83d708ee523438a8a7c891f25c44d385231a0629f223cc46308c22264434886f122a249c22387bb0f86161c196802a800f0be423389a708ba35f400780071bde06946ee8d09066a35a47db910e88cf11746be845f1b0617cc53984d308ee36242b08a7c87ff125c07842f98c8e118c230889910de5512062c0c50c8e08f4231846104aa50eca898409082203343b1946f0f72245444c82371432144a060c0c104560be4023802e862f068c088940d005a076c04c822a8417118c230823710d20c5a062c2050bd6082c2f980c487071f043e187770e3a0e0a062c64708c61184062823710d2249c23340c5818a0ffc6f7858d0c8e279c4fa8655092a0a9c3c689e907a60d3414540c58c8e0314437892308cf14743e040c59bde119c0628a3112ee294a062c6570b1a18fc11e84792232) (ReplayFast.packedGroup 6 0x29ba04ac7c101922afc21a834b0eee0b4c04a830d05260e9c0f48ae2875f2abca8d8a6f2706061438585eb004d025619683b7012a1d3a103c7632559032610380c9159a0b4c1d78aeb046e111c43788610752445414b94f30c9e248c3e187c10dae1d5c38f80fd0e3a001c2238871122e25b48d28af51a8e2be43dc938314de09ac3899220875f03245668237075e2abc2038ad908e22b8c1a69663103a55ec2344471875e11cc557440781922b341d78aaf0f962be4169864f07e6101c57187c90752230c48a865f0f7217acab243a9846e445449183a910c111a66f28a9c880f0d149c243af81922b3416982372e222bd41c79115124621841d4834b15c610c41f191ac871f203c48a837b907a092a103c0c9159a193c160832f15d6245446191a5076e2bd4557856f0f96379457c87b90cbe1eec3b185eb071e07ca064c0c9080e224c575820715b20cb411b845b15c61a741e8834d153a11144aa840110de21c4149860910c2213c1d7837b08c71ddc230c7630f59116e32783eb058a521c38e841b0f86334c49680fd104653ca219c4330f924592103c407065a081a1eec35707ba521a103c90f15d610b41fb950315c61a74a8f8a9d234a068c57a95550c82518c3dc82590ec6081c718441f8802527a203caaf080e2bac1968237076e445449189d105462b8ca8f83a90f7605f44304407955e10cc19683b72bf62b8c1f39632876f203c48a820a81930edc064896d05f62b6457583db800e193c223886f12461f0c3e086d7221e29bc3b28767255d032644980c88797067465f40bd800e111c4388811221e29bc12582490dfe02f4b1e82dc81930edc56c8aaf05f6193c4b683cb15d6546c223910f10e20dd440890c70366032464343cb867e1f2480e43b7800e0bec327896d121e2bac537910f088e1ad443789230f821f0c3a992b08193001c0648248872f10248d642df901e230c48a824b2af2198216ac5f70ad60a0214ec5eb06e1002e3b995fe800f118c23082d5000e51fc49386470f821ddc11a8897123e4f9416a800708c6118411a86471e6a002c2f587c90f4d002e16a8647000e118c230947f118a19842ad82351e6a17ac493800b053a265462285f307950a7616a8647000e118c230947f046a225c48f8397103221c4223820b935a1eea005c1f7053a0f6c16f82d508c61184003947f124e258411a86471e6a101c005880504150b7e1db846308c20b54003947f124e21c42238961046a11141cb8819049627a41cf82df10d50f6e16a8647000e118c230947f118a19842ad82351e6a17ac40e892713da504420394f3052e385438e8a6301fa06dc3bb8370876f0b54323800708c61184a3f82351e6a225c48f8871103a249c4b084450eee0f3c1db81b703ba441450085ed13ea0efe3dc8763293d0ede231846105aa001ca3f8647072e2064124818510e211141e782351e6a17ac116429d853a5a3c14e843903aa001c1cb8819076e51444af43b785aa191c003846308c251fc4628661046a225c48f8397103221c44938961088a092412584470eee0f3c0a4923f2c52255a14ec3bf05aa191c003846308c251fc46286610ab608d479a85eb072e2064438892707b6258412584470f861ddc19681490e3a256c1db897103ae48cc535859705390f6e16a8647000e118c230947f118a19842ad82351e6a17ac4938a4512be0edc2b183cb94c60e0c52943bf85aa191c003846308c251fc46286610ab60e5c40c89270cb2319409187c30e3a155427e81eb014a337c066824a872f001c16a823508c611843238616870b1e243c2806c8647033418cc70b18e50b564b58007070a2a0c31e823505aa21bc438847114ba2a2a16ac96b05aa26ac003831914d2591451f87730646111cab98445065a29341e78357065e0e5c5128d590072334c1d2c2d703d90e8632c81230ae24a2a1c2d711000d0c8e4b582d513560c6453483cb14090b564b5832315060b54003831914d208d423184611132225c437892d0f861c741c28a050742289432c94530246449c4ba43a192d60e1450282d508c2118c0038235113221bc407832315060c64534824b088a111c066832d074228fc1368975024250021d0c3cf12d60e14502831914d20b54003823508c2118c44b892d0f821ddc1e88c4714990e164b5831914d20b54003823508c2118c44b892d0f821ddc30b8825113221bc2228385052e53cc2238a25074a03f4196930314990c8e16a8007046a118c23083a085ab25ac327864b140a2a2cb48953103ae18044ba8a2512d60c645348007047e0c8c54182d5127a28621c2c00712d60c64534823508c6118444c88970c2e21bc49688251b650c6620f896b06324e444d54319883e25ac66b8a050c9e0e1418c8a8a870b001c4b5841f19ae281432783bf070a203c0db81bd274a293451f878d07b5107e4b5897508c2118c0038235083e22644079450883f25ac3278a050c962a2c6e189ab000e09b451f93a5101e163411a85f9291629341a6886112d6192c545804505a628921dfc96b0a16335c50243a389ea490a1bec5fb0c7a107a17cc49509ea15acacb4205832a06420d8c595005d001e4b5800713be18fc0d8820512ea094c62e83a3150508164b5800713be18fc0d882f9140a4d7453482050bd60df44d5825508161024a1d897d272e2a0cb3880e70396)))) (q (q (ReplayFast.packedGroup 6 0x8dc2a084d903ee0b4ca288311061a21245c586db0c82297c3dc87bb0cc21ad43aa870b0e1e156c2b1850f25da1fbc06682f1029a00dc031809286f3150426c8095186e13d4323851117165144a3488190ac624841bc454189b2507c619809528422faa29fc64f14de443c22387110e1a21bc49187c128221b5c3a9853d8e4623b429145398d6a14de3b488ff0a1514ce3a980098f0622ec2854007800e002216ec00705b9064e00381928a63001cb1e4295800e0a52297c0072891004600380108a4b001c3ef400d800e0032291c0071135147e00388b88a27001c442450f800e1a32285c0071159142600388d089d7001c3ed44e5800e1f42270d3971729137eae08ca889b70b4c19882f489b325ac045449186620b4c7e042b78eda1dc40bb4161811a599a0a4d109049504ce795859102c103ce2a985552b5e126427d81f101763dca045c095029203cc0458133056e30da13fc4770c0a09fa161c60529050adea9a8151a72e30fa099c08b16a603cc61b809504da305c1eb8bf906661104438881102664e945cc4133811603cc04a8bf90292196461b8b5304da305c1eb8333088221c411f863f272e30fc2b784f524be1c2c65694c927e603bc01484832506223426e81771e55022e0798149012a022c5a28151164e54d409941518666449c8878a6f10ee1d8c38588a119724e0c441855b0ac617ac5a79483169504ce9cb8b4e811712440a4809502a213642ad85610ac6022c32c81332a6a1cb42cd8f2b0aa630e42aa8499066a13f488793830ec617ac05d85b28117025419a85630ab6196415b84f5088e21bc4388875107e245c3fd87bb0e16022ca648bf08117001c32087bb0e1632b406687130e1e1ee4491833505a60bc413986470f861f0438e87210ea60db4a2988ad047208ec07e88bb1b3e05340458782856f001c04a83350ac615842ad8bf514f6449c323910f270629bc43787630bd61c2c387871312461f0c3e0871d0e421ddc3a9874b115a22143d688ff1176237c1e782b705861da43c1925d069a0a6411c823b18fe37b4045c08b0529136624f809482a30254079814902a254d426ac211186505460798beb0292124432c80950c8e1204a108c330c8215bc27a81510ac630bc39384d3122a248c3e1871d0036514a269c7bb0e161cf20a8c661121a2314464871d122e1feca2987bb01fa1c2c97c815082bb05749a044d18be65c6a24fc335197112460798095029212448b49451102221c440a884128b61c3ca7786b5101e120406b82350c8e111c1b68bea89232e2c3238335272e32e488791ab14de2e542ad85630ec617ac3859483172103ce24f814901e62fe466e809516a62e641368c17274a205442087c901ae0cc416982f51f821c2c2488c3e81e703cc24fd169029103ce0798148893b156c14040f3886a13843e480950c8e12742ad85610ac603cc11a945129de516c06b946b101e20543b186b50e161c3c2f5884106da2fd4a418bf086db001c491833105a621843e187c105e209e43ab872106da4b8a079c64716de2e545c8833105a613d4247865f0bd653248d483950e1603ca24ec647012a1984462881128a2191c33088c5122e02545b79421172a24343dd856f09ea1c7432c870b2bbd12462b783450ea1123e46188c51246245c3e187bb0e3a4fda227c7c91e3d0e2ea4b86eb05461e420a4c09527fa05245a98bcf186e09b460b83d70c9e1a74147961512ee30ac5fc871d10de4454a7980fd289d09ae1ea932c82930e2c9fe8095089e052417d826b134a11e600383352a8a29bc887886f0d6a1c3c491896128221d4c36b88d284d702549fe844f02920e2c32382fb0d3a11e4247865f066a5514537910f10de1c3c88a8923052e2584a0886d70e46458c135448f9186233c88a8879193a53ca23cc33525510e2e04a93fd089e052432382fb0715114e1408b8a872b0e543dc438b968a297c23c8b8b071e156c2b08563186630bc27a838b0cbe17ac39e847723521c5c13f84e701ce125c03c80bb03e24a221c5c007118623144918917071650421c7c0070cc2243446188c51246245c1c5ce150f721eec3a986d70d6a4aba0a4cbc1071e0cd49cb8cb914de2f2c2ad85630e1619048f08bc682770e2c499813b02925a7a227c0950c8e113c2298b45010a2c9a229c48108f2114c2478a1b17d60f6c6f78bd8891f31ec3fb810714da2074a5a8c33122e17cc27a83798ade1eec1bc8c2e89030cd4b5a447981ae51acb889469071617ac2f98c330ab611c61408c2e88a72e2c0428b6e889f02545e096a714de32e438596d90ab6158c27a94c9178d0ebe1ab8d5c871f191c58c8b6128d651a4a77945b0bd617cc2ad87630e160a86b6c9483178d07a647582a0819310c41f1844e812b025432380c8812b0254064c96b15f100ae037802b18bd02560648abf071e2bac0f480c9157e196404a832f1972111c537855b10de1c2c38a892315ea1f0c32084f527e61c74656855500a6006a1c7c0950f9203242298abe812b2abcb888af5012a08d40648abf071e54d44918acd05a61f0443087770f922bac197910f27060ebca8d876306de17ac0f9909115b111a60a38326880f17ac14043a7aaba1f0a0f4d169159902560648abf0cb22abcb888af5046a0e3c2b795351246211456682d30f86218438e928b01fa0254575832f27ee) (q (ReplayFast.packedGroup 6 0x1a1420484130e761d142a984a32a961a2406183f7057e55c405c46898d0a10f420486550e761d142aa84fd0b36552c343d3b309a11a1639d87450aa6128425186550aaa13ecaa586852b56030c03680b900925552342c6550e761d142aa84fd0aa6166c342829f085d1a169af93b306091a0e32a8681a2ce36448b396f08cff1ed4b07467d8f121bba33dc9cb1a0119ce1b98f9a8ce3028408982328cdf1634a6180b90cd701d403c93bc86fb19541be435f9c2a2c320f1c59306bd01360f1804c86bf1e3c1af4669a2ce47fc2f246318c62566401445e18bd21e642f0465d899e130c77146438bf236fa30dc61b231118860bb84a10b31165e0eb947103fe165a30ec3f72339185e05b86e909d9176624a93b8810716342ef808324a1173638e96088b4b17e4b3985f90f1217322ccc4f50ade153a224c5ff08910c162fc85990c8e169455c8ae928ae36fc57388c306091696323858d0caa169446188c51bae2044b7545a58cc2220c2e59457177d16662fc86170b32187432386210b4a17646df880f10de245412496290889176655e85d91575169656b8ad50b4a2ad2310caad15422aac2d2c55d0b491876022861d056604ec5d18bc50666158c65c4599808a17e432a84950ae61664b3684e708fa05da30ec0450bf218741478bef216d18765af8b5516ba15741998cb88c2f17e432a861d0c8e185c2b9945707062a84b218ab48c2f191c2fc86210c2e1e3492881b70cba190cb228a8f220a59646434643951a190c550465d95262ad4321c5f328b9187602285f90c8e42dc2ad85610ac61874a2b838316be590c5d744d18b1a17e4a4584d10c422b4c5738a9715d22aa42f9855d11e9188632386170c42190cb228a9515360f442ae89b48c872a4c56885f307aa4c42310caa5151a0f5c50b461795322aacb228ad489a316342fc948b0c42172c32386170cc2230c46288c71246204440587c10eee59cc0db84d1195209245a1818d180d13465b98b7d16060f4c26846398bf212541d8c5730762189e23f84e68c4318742b190b68c3b18742b08bef171e2d246068333274d1876323866119722314199881116462dac9d28bd4889315bc32a849508920be230bcc2d05662e1a1d8c573092a19541d8812d0252254230ad11512461836a799131282117d612095ee8bcf0fdc3d645998ae612542cc45db9186547446745d98aba42da1dac3e10769174e2e98e488bab186c84b45d3a792544a2e8c4f9017516560af8595256a36422e7c4a10f121792164c43b059117362c681f1070a120c8cb45cb8ac65b422e1c61d019517062e08c8518ce4bd22e0cd910bd217ac2dcc777105d16de24a95c48b5b24b42cf45ab8f1a077431c41db8b1a0a7c6c841d183b607422d4c6551b2251542ef400f8bf2163400740718dae1ee43dd875300e116963308dbf118516864918e15222a44143dc87bb088a1d4c35a8d310019167e2ff898c811f0ccc047459d8b1a18f451741d183a200ba2ccd22703b64ee22cbc60114c908160eb8401040a55822c8d46f0826075c4be8190876315cc1d8456b8c921f9c3fb448187aa0f5c6004303a9821cf401386f106050dae0de8c26850f20fc169836b2cc50a16142828708a511e64018010879716441e5438b87c2426a031c063065a136404a8479248a0cb4240860d0f8e10041c593130f621ebc3b88145028e1d3c2c0871b298e0b643c88557886e4ffa1c5c40126261ec41c587ae8a931bac3c8454798ee3852152c2a5013e595a23cc4d900c611e42a0c32d276d14beb16844489c337842a7447989c2018c04a8479066a0bec1968c3714be2f04323838f0ab6050c131881d2a564bea28fc8c52c6e233a270d16908f101460e6819500a111e6031848101290546385953c80c7018c9f184d8817b18ec306867280c7136404a815105f6018c2708a8708f22f3c1368c170c9e14fc2238c3f10de445449194f30f821f0c07e81030e3a1b5c2b78553017a2e6414884eb9bc20cec4e844e180c6054417d84790c8e29bc887844710de248c35a89610f861d4c36b86ff0e4623ac4778513117609dc4fe83a90f0511e68b4815085431414311819526a9054604a806305422fe40a8828f179d0546150806309b202541368c170cb244ac61583d102a22e64a9c948d0366549c61f41518a220542150c06309b20254270910f14de111c3b1870b10de21dc88a88a10c8e465432f84790ab6158c2f582a089c3025427084eb14de443c35a844710ee228443789230a22572c323888319721f043e18c13184e2fd453d85630e3e0f441a6852f1b2a0a62275d10f0ec6111c43b88a110de248c7cc8647110632e43e085630eee0fe4a4f8c3888f31fdc50d847889c3111c4388917281613842b78cb92706158c2f5854087f7111c438881104960334a928a6e864f1e7c119406389b2018c1fd832689a7219428f445389d6147a1bcd16917810c9e61b806309b202541bc95351782192452f82fb071e156c2b18c2f0c1e114c17d95351782192452f838f0e5a13d42b18c2f0ab61c9c2698915222a53cc14b80fd036e4d042a98f2b093200bc0ca81830826106c19d832689ab315c3304379986e135404a406386f2018a2a0c39517210de6a0f84d8812718241404063812a2fac61b837917821fdc88a88c31042211c3fd881d122e20fc40881070c92) (ReplayFast.packedGroup 6 0x170e5dc8c210b862f822f0c44510de21dc45080d31a4617ac2f98dbf1789170e2f9869488cb0dc422980b90092156ca3a863908ca0f5461085f30055119631c837108a602e42228877114211945c785f31a4511961b88453088a21bc49186390172591432393110f8217ac2f987770c3a303205cc37108a62c9405c8b170d2a17ac6df841590de5c5a05cc453160e170c32383710092156c232812319ea2cec2c685f90d0617841e783d1166256ac1a382c7017210522f0c4452c2a21c438e859b14b9170e2298b2506e2442c54d41db8bf2076a202c5f70809114e27f84528b8308f4b3545a18c7619d22acc40122c10a9619d82a48a6b1ecc4464533886e25e2109c4370425010e35c8042878707041e14453809215741b880d30a6614d42ac83611742003c2298b6a8ab317e42ae882f1a461ddc46188c5054e36fc2bc8b5c8a6b15742ad8b15053a15e40078b048a67034c02485610aba0dc42998361159114ce2ae812304a20d84b888b6a8a2b02d4061447d92460e0a232c4950caa048caa585510b821c7427e812d18be02a42f584ec88a715e40fe8445103a080c882402ba7060cb401543718092156c069845308ca2d0c5df8c2d0be620bc62f94b528ba1ddc38e80fd036e0dc2232c4530092034c2ad855d177a0a742bc800f170d0a763248927103a231470a9411052e53cc32f87770e3a06dc07e829c88a7012406985cb0ab6114c5a18ae9185a17cc09186470cbe317c462871d1022245c2cd8f7d04a22e22229c04901a615742e58ae702465c441288b8681a717fc06942b9846e55ec0de834d07a6207440f95411092215c15c41e1831a44ca06ec4950caa4454491826304c203f40db954b25ea1c74ac385e881a7163432a84950ae648d4b3684e708fa0e140bb9100809301242dd81e101ba034c23284530c92198446188c5119e445448b8879234e25dc4868ec70dae3afc5038bd709a31eec3dc870d0e2214ca232cb0d0c8e2434b4f8661118623144679115122e21e413080670b41034e06984530c92198446188c5119e4454408887904c2134426a8b6c88a70e045d140d3961a1924592898115fa3b1c330969f118623144679115102221e41308249049611140b98067196200ec069847881bb078402485bb0c8e2fa45058b21173e243476386610dae230c46291151022245c8d38261037606e406e8b691d7e2f4c3dd87b90e1a119206ec7b90ea6092c3dd80dd01a61c34388845283c3078402486470cc2230c28a82c1197114563238661118a245c486871d19721eec19696a10af65b82268c24903f61112232c7110eca00220f0c64708ca15ac0f086611186445414b81b7121a5a7c07e8ec70eee1c742bd83718bf20dc2232c0490c8e13545df417982ee05e2213c04d0059106646788792e2d0abeb7087ba83c31354574407183c2079c01640498b76012420c8427055e0e64323890d1d8e19844598070855f191c157442780925c0cb8b44198092048c323890d1972198438e832d1186248c2bd859f082b17e4027858d1dfa166c27d81f10b5e3dcc9c3874a809301241c08be8876313548d287150c224e22024c3b10092191c76386610eee231441f82a71712124455443b1824633d42bd8c651e86079c039890d06163fe2157c2af158a2a441ea89b48093091407b947500920abc78b80e115d10e0632384d486c30cbc907431b8bf21872182c5870ea1094631f8657083203a4447407b8cae0f1403d80e901c6046c096826880f7195c1e282510a2a04b408d807a85730c241d64251885a06b412842af893e191c76384d50c8e1ddca3482a7171109965a19421164101ee88d84150b86223a039d16722f61ca42a94049809201cc03d8a13092a0ec42b995ab29720994aa580b9851a05da03dc0730caa01ec15780c30702564c15c407b80e6012405c812f00f6013c8bd40b9855e01cc024865501720ae62f092f50e72321205cc0c30caa079c03d80b908ca012c15d91fd0dce0e4c2ac879f25290abe024807322ce128c03dc3f700a901ce02482b900f617fcae285730762139c6ee8265297201cc2f28669058d09962ff86550aa21cc4182958480f70ae432a807b04ca52e42c685e084cb01ec1328535047e00a4b3584d084cb01ec097804905720abc7af82650bca0152157c049057219542a783050e965c8402a426580f604bc0248f5f04ca1e9402a426580f60c6c15c872503c209940978129047e00a432a966d06c2109c00c842e80f70ae40248655055e01ec2ad87390ab2321427e85e1036e0e0491e80f51d721534b538cb9157101ee15c82af0092195497a85e1036e0e044ed85f900f6217c3bb923715750abe15c86552236102415787390ab2566c27e8686855f4ce40f3865522360ae402485510aa60c1439482af00a90ec62ff83b08bcb1e6c3d285e4860b1e6c3d2929485730124251849522ce015424a879b00f70a9c1824055858e0b3402580b880931a143a2873b0e82195403d95ab01860afc15c807300aa44042a7867d244e01b431584fd2aaa1784024812c80ab0fdcad58495094202e4024955500aa526c036407b8d0a1d1439d865500f61a2c2a7862b09fa1784a5c812d0d121342345c07b092a0c16268830480f71a143a2873b0caa0a7c880854f0c5613f42f0807b00311a262ff80af2b89006602780188d0b))) (q (ReplayFast.packedGroup 6 0x1ad423980bb15d218fc52b8439118e202c41f88c30c8e2fa441783310eee1df4284832111ba06c406682ef04b2102c01e83eb2cb6428415890cc83630cc416982f106da0ddc68b87a51a4d04562398bbe81e7018c6198c13069210ac07987c927ba2fd478f8c2705722f2a06fc0df0112003c0d88b95022a17bc622882f119e1e0443c8b8100725c5c5b641b1836219d4622436b8f721bfc29c41b194f6191cb2281b1184e0f54ab989e32c2a523443786b50dfe248c4b083438ef61dfc29b41b1ac8a304c343892312c21ddc0ad85eb10b5056e32391ab1a4601bc46288111359037e0ad8c45118a245c40888c31246233c2f780df011206c41b1847514ae2e246aa82350492092c3dd87b9030e1ad4173870f060b20bc43587790efa1202127c0d715c106c60ad8c45118a245c40888c3124617bc04481b10f92093c6aa8b810f720f9c3b185b90f51093e9d28d5517fe1a24a28866a836319f45c4415b81be02240078c33001e02245ca864702b64e9423a8c1282b71f244088819118a248432f85f31872018c1a493c10609037e06f8089188a045446188c5222a248c408815b18d62efc21483af1aaa2ee20adcce50cd104566358b5e81bf003c3238089172a30cc007808917960d0c3e48349022a304c06f842907e618dc613841329ba33fa08ad3a5031a203c89981b106d503a61eb844081bf0d2463440bb8a06093c08a815b092602ec20580e9005a07b49e1408981be0e94213808889031f5c28540898112037c0078095090220dc3239717088a0f545f184d50ab6157461180b5018618ea240c08901be003c2a2836107025c445b7408981be02241d2c561093d022606f800f011217bc69188cf10f225dc4628917105e1df43bc83a512a601bc3dc870d0e2214da1d2c0df001e02242f7857b0055022604a83a506c21c545ec948d024a1cb404482a309010e961d2855b0c8e0f5cb0a871d05c61c2c1a3874a874b191c7638661121a1b5c46288cf122e21e44bb8a372ae6134201cc3eb06760a8c01a803919a60e949f54451a9322aa21d7c3e1075d10ce3e48f1685eb0cb417a40df81be0d0c213c5ef18a50de619f8c4a865718141954343801e018a16cc4e50fe50ab65f191a7174903261a180c883771ca43a740df801e114406f86470d1a03cc323837901e606ec60e91a7274220720ddc341086e469426a89150ab645f416c81250e5a0ab431f842725f63cac2a9868503e23dba079c3410865037e228800f1066191c34680df0c8e314c2f585f3185e161c8d2891512461f0c32c81232d1e319438e8a0f01e5037e323868d17822fac52f823705a6469438a8915123a0ea4430911512460b04420829729e61f043e182f5037206ec08486d70eae037c3c188bb0021114600784512e2217fc323868d17151146007971108a2335c5c585ef105e1e04b478b7c88a311445c58c6b16b5114632384510d1b17bc62b865e88a31f241a48b6116de15ec22885eb0be62e444ea80410e3a1ca4aa081f1037a1ec41f38b828d171df429b46898692312a26bc4d70aa505f6343951f075205f43dd468790de0edc223468585ae103431f8259084e047405d4683a4362af22f2c55b053907f632481fd0cbe27742f2945c8cfb4e946034675918a233c4088879049211142238209135a01ba335caad274a2b5a334cb5f274a2eba227c33f089d18ee1a092f68c4f013c0f846118ac213522ffc7c90b8517de19d872b2c1917a619b80c88bc3049499b45c386821cb42bd874e8b530a8c99e8cd28b3f0fac19c82a3016a0b32232c70b0e99109e21b8341011251e415580ba870710dc31f9115124645f44e8840d05ae0aac05d842704b107f61c181fd088a203c1018a40801f01140074383849207f410484448703049485e40f982d605b402380f883cf1c54a4c80e1101e205494c886110824e4a040c655085617e48e69201005a047c335816c80931ddc67e400f87020e0c02480810caa003c1068ba2810301243e4838103ce0e0c56580f701022db21c1c38103ce119454d804907062c1c215859f199a2c5a2cfc6470ad654b42b188230b5a2d221c1c64728a251aca34880f0bd6156c2b1892307062d2224ac0f70101119602487c908ca0cc41a2901c88cb01241c081e70f92034c2fc8aef0be64192228c647296a317c32f80fd0e3a230c3f085530362459a1c0c451070215842ae86472e22469438a891500de248c2f587c1131a1ddc1538aaa88a70f9c67e445180920e042ae855b19ae191cb8891a5122a245c491829d0f82167c3bb82a716b90dc6826874520c90c6e649874a83cf20cc02441db961a17cc5d041b188620f9c228840b235902e604d816c809302e41b8845303b601240d881e70be6003c5e241e78b76348c62f882f118a233c36b891710f24e0c3dc87bb2ae61ad43a986ff0f062414289832f142906c60ed84530172003c58b404983b60dc422980b90092156c2ff81b10c8e0e0c497887912ee163468f800f175d06c622981db0bfe1254024855b06e22c9458b80852b8a0b942d48a9b0c4e027408c81b083b702e431c8029003308f431f81db0b8219fc0f384fd003102e61b88453017211942f083d501a6170c3c68647063617cc1048203171e44cc5e2431b9a462314408831b16da1a545af431b87ae09240fd945d06362eba2f2c1fb13c1) (q (ReplayFast.packedGroup 6 0x53d4656436b8ee657d210dc0fd2b9d04f62b7815f08ce514c7d48719043500c6018813d0cb60dac58e8a91076a022c36786471106348c3308b250bd617b42ad8b231bde0a0457e436b86d62a4c20c865b076a022c1f08d230bd61dcc47087ac86d70ccc893886f10e221dc491891711420dac441938319722cc42f5855b0ac60e54597436ba21e1d8c32d83b5011619142f3865e827b00c432d813d0a362b0c4a683b5011631142f788c500de20bc62f89170efa1de41b5451b827a00c435c851b08fb191c32d808b066a127c22391ab0ab6158c43785eb08fa2f5235cc65b076a022c28dc5ef0a3500c635c8031163e2a54199912719724e0c438855b0ac615842f5891716720e5459d40318d7200c401e813d0d9617bc2b7802a8d972b1432d808b24363afc5b346c5865e46aa09ec03d09fe5c5c197910f027a29ba35cc0310d8a1ae454889810d8e0f3c36787730d951b3e46788792a891b2e3238a910cb6220c6918661164a17ac2b187ad16461ddc224833523ea022a363c647291a11144f196150d6a21bc37f892312c21d4c3bf853c8d730f5435c95728bcf179c4b046c580621b0e361832f221e4e0c3b185eb079e5c5c4378923216a2582361c4450d73278c43788770ec6248c45089611a46179e3bb85eb0bcd04f6437887110ee248c41f88a10279198e31e8a5c8a3b17cc33144678c82195c27a815f195a119c2a8413d8d6a191c3e189611a461984390871f0ea617cc3b488f911fa1424453827704ea09cc2b38d9f065e04f417840318cb600c45688bd116560ccc893803d10ee2284622808b08922ff42f99382806308fc01883d5163a2a4c893886f10ee248c45086b88063111443788711246204428e8031158651445b24031888a21bc4918d550cb6022c007887113c600c4a46451d9aaa196c045851d12c100c635a82d30e1e191c3e189610d7a1c843a988490ed223e428482730062286235ec75504f2191c3e187210a6d1ae632d8a931aaa220c19a8cb901162cc42b18449165d1ace59f878116a50ece32781c90f020eca358c34d2cc63d82356c58301da05aa355cc550f591aa61198c550f611a9e343948d2a9e06ca352c71501c248a48d2469f8bf6542a34dc64f046e1f0c527892705c2212234bc1cf2c411a4630483ed045d19763859510897b250462c40a985b202a203ec07d0aa5060e205818285b30b6432e81b085b312f426484cb1dcd046e7788d97096e3ba2054cee11ddd0276054809d005d043e03482d9021d0446a38811102351a362bd92be8d13249c40e89bc8c530d043968cf686bb0d1c3a8419986ba06649e145a98c5211120efc58303bd06ee2bd81ba8a07445449194f3052e03f40db944f2ab216a20efc4390a06099c0ef816a8cfb19f470a4685824a15d605a85748cfb24a442b957e8a535a34493447b816244ba0efc1df007d089e9d5892a82e705ccb8b41e5824233d432c8d2b09ea15c42aa81e503be3ea401f932710f646cc23d82268647121429442f385e60c8c178467581fa3242335c0b1045519a6169971729d20bca2d4c4370b51194e1a382878162031e2bd80c6848f0cbc11a8811050e091a31dc28327d916e61a380b12cad161e19696328aeb15d40b645398c1250ec0d285210459149605884012aa5139604c802e89a3065c0d3802e82cf15d40b344c581c22e32249c27704f22182244c71d149d109e63281230ffa166c99388b686ef1c541bb91a4874b56948d24377a3d624721b9c3eb053502e608f80b884af0b4c0f3419b901e2044160953681bf103416b93b2805b10b47ac819b005a095a040c96b01be4bcc06f808116360dcc59a826d19ae2a7a1b9c08116362ca416980df16a23374585836d846a079a040cb2901be2d440408b3504da32dc54f4081846e0b4c0f38b0b06da2cfc1a69663109a207442091d709222d4c54f857b069202021b6c23705a6079c58587c90862122454f8321aa5a55b424840df86da2cfc19082fb168e2d441b98377166a09b454f91a501be24521bbd1a5226a1e721b9c36d167e2d1c5a8905f16350db6190803916360c845a38b510e2a46945378915065a0facb19432196a22d1c1b08b2885bb03f46304299865e0f441a6829881bf248c06f42b9aa9a1f02158c33919a509c6b478b0084770f445804239824605aa0d8d0f521fe13147784173875221ba0a9c119005d04568b48b16820b05cc0c940df8bfa037a079d643282214bc223881d1da9037e0798d5501be2cfa079cb530ca62c9a06fc653163d03562f7827080ab0a8c02a403d807a037c6f78089001e03cc06a85ef188a20bc467878110f225dc5ff80392e2e2f5a06ac00f01120352079c0d518d631145d788cf10f225da06ac64700c629ec609813707ae25dc17189dd2c2a21bc43b86ff0be6248c45089e312c219843b387650dae1424791403d81be37bc044800f01e6311446189231aaa00f4603847317fd00f662288c312463554635803d183633745dc403d98d6045423980bb15d2311446289170bde01bc3dc86b50eca1c3c06a81b114ae17bc417877d0a12237401e83eb21dd03562f7806f0e1e311446289170f721d8c52b883f0c8e0da41b9803917d20b4c41783312cc60bc43bb877d047208ec06a832b05ba30b42e58525011a04140a941b1807217bc037870f188a231448b87b90eca) (ReplayFast.packedGroup 6 0xc401b801b0092507c5e94049834e2b1c0248be919d20acc5b44049834e3e645638b690c8e08fca77946928d61d8c2ad85eb0cb21ae420f928a8037006c66b801b006e00c42e48b20803700dc024847515862c7401e864700362d942aa8bd9024f17bca354049806e00c45e98b21007a2b1c590865b0aaa022c2f780d517ba191ca35854516d100de01b8cd7024e01240188037029a301cb488c0919b610e41d28bfa829b059c01b4127806e335c01b8049006217245964037824e00dc0248031283e2b4a093c037283e0124018833105a6049c9168c06824f01240188647006e14442b78b73024e51a42f5856305023012093d46b16e5006e32c842b117a006caeb40378062012401b83fd00620124a0d803680670b1c019953a806f2b4c01b8b73066207fc16980d728a2205442082f10d6e203c49195c329de1c3c35e4037965a00f42b7833105a628ac11f864109d230242f78c4518be20bc03788c511921c7438f87210ef21c2c389883f0ff6573c28492ed01fa209c06682f1029a00dc144404b84961eec0668150809301243298049034e00c4024830d07f208d4018832705a60fc4061859700c619648958add1aaa249c48b88490f720d2c3b18127009605942048391032e08640c843f18b2e018c32c83f115d2469448a912b1246355456e43f18b2e018c32c912b15ba355449389170f761c2c2c54327864e030c04380b707e10c9e32394510b9a0c9a1f8c64728a2035ca348331101e56442e5892301fa1754332432785a651a4198941715090c3618681a7886a50541f88519034e3c74055832688471d8c211430d99d22aa432383f92e260b4c1868b7d0b2e2e2c6aa8927122e1ee43b1846b1e3a0592235c413081211ba186c35728e611ac66180fd0eee0a4c3e0911f061901ae1ca8b86809300c4024806b19ae172458188cd168601ec37046e380162e1a2e4c6c3007901ae018804908ea01ac6f78b0280d711d401e806b28c61b8c03185ef007a317c38e94630036573a057c4dd2b9d01ae01e823f09d201aa051c71d043501ae2b78659171617bc06a882f18be2df43bb871d08720f840358f572b9e166409480a31bc202bc2e446e3ab560f1409ec65702791b7631e828114ba30ba024c04900621b74007803d19ae2d0c370cb452d1e0e9459b46df9aaa2cda36ec6c300911b6648b862c82ab02342b181548b1715bc32c823f0d721d1a024c0310db200f40248265ae222a6a024c6470b1617ac1329451101e248c3e083f30091162e323946a8a17142c291858b09e63cd224ec49d03e510162028a128db300c42aa86d8860b0b4c11a8cfb18be20bc03788c3118a233c38f87810e2621844088919060a05d412446d98cb208fc2b786b928a604bc03186450ee61b6420f85eb19f651ac24787c9152d107e32c823f050222fc20f46d98c8a15bc27a85ef188a01bc247870b0186422439e95948d9f15bc50c86b90c61155611f84e88903158ca34410f8e3a0e82018c0310ca6043a20bc1750901043e0878031082e003c01e8b3116665a3c1d28b2a882f15540878031082e043409186590ae24a2c57f8b790e3a32ba20bc657021a048c2b8841725162bfc5ba871d0be6317a2aac10f00621b3c007803d16622ccc2bd81230cb2191c11a85548dab23142f9865e8223204448b820a821f043c01886cf0ca6044401e8b25164e469448a89232d1e355458f41118222003a369c58300551b3e36180308d971b2c2bf86d30d9e2c9a369c5ef0be62fc2368c70b00dd1b2e2f586cb164e0a04367c5ed16451b2e2f585ef0be60a045f8419fae56067c0c092ac8d87160c11f81230cb2573c35cc72909ea14d40bb80f10906575233bc57f0501141e19795e083a719dc53785072329059eb4881230cb231940e681d302cd18b630283948bcf17ac2f6839516090c461fc860927b104463008110821f00c4329810e822304440d3811103ae029411541678ae23ea401f928b02ce4c9a087cdef0062043c188803d06c22c1a188c1232b9e1c7418897168bb30fdc1a3828d1085175638e95ce821f04dc091857b021d155616f89230cca258438e855509e2173e44c85bd005516563238c5f2c2a199410490d6862321bc4918664821f196411a825b065e0b4c63e97172a3621bc43888451022092c01d80d10b2a043c38e95cf0aaa003c01e8b4f09e24e0c8fa86450b7a2262087c30f062209d40874595846a05d4430444d918a26da211ce3129ca108a20cc7811d8d07fe1698a848063106401881ff15864e5c5eb921b0a222d920ffc59507f207fc031844d12c235543bb846b158911364938923122e1a1c8d28aa31f322b2a0ffc64703ae18042268aa32e221a1c56589230f86258438e87772466175431681fe8b2b0fe419a851b8c8e443c537844719721d8c35a886f0ac6248c3e189610dfe1ddc36b87530e46527c4758a110a25119e3c3963a88331064361971710de248c1978a6f0e261c3c88789530c8e1f0c4b087210ea614da20fc02909b9106620c841f224e21dc450886f12460ccc01885112b96220c5ff86470f864e0c65c8d550e3a17ac2ad856300c630340eb85d8883f449c438881110de248c199803128a2443c65c89610ec6158c3bb841f16e91066018912710de248c4b087770c1218720ffd5ab0c02075c1fc823f0b9e573c07881ff0b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x15562fc919c872300f40078391032110162028b448a4f31ac60e4521a34a2cea23ed1a5162d0d4e23e8b4e823b003c0c89499161103961a9824a81970b5c08b84f901ca032a04ec57f013a05b40b7811d007d146e27480628a1318f48cb91b70a4e163c0784327807a003c1938b08896b12d487e44e581e21d2a0bfd27702fd126e053954888fb5c44584447186c645a41f9d3fd07e511beac78b3888db46b4461441f8c7a13d408f8119007e0c8c01743f3883e041401883f308d71a543228431865e5c5c18f951487e700c420f83f3020a006c21885eb0bda2c5485b855b2e2e0d8443886d9162d10c61979382883f00c41f9801b162626440828645083e17acac78b3710b615143bb8b030f8248dc72295c900cd107e32285bb0cbe5174a5a8f191186072407e8a97166e15ec1f08c5f00ca1c742a98de1068e02d4061874e880b563c59b43f3820a006c6358c45119e21e41f985ef007a111c36996a087e731ac62288c5007a37bc1f8c31716b50eae2f38b068723563c59d4327ae22064210cc16d02d6026401f4037806e317a0ffc4f50ade19542cc8ca5094205ce0788cac82b70cc491140a5814a13920a9c98d178904169fe80310036054c0ad821906c2006c018815302b608640318bcb14f606440fb8173172a1924b8b868710e244544088105220905ce0c883f903fe05cc6134219978230cc10c83f9064e5c445c5432780c607fc60e82d3234a0ea448a421981122d120c8c03d169d056e0a980310036056c1b0819082b706440ad8ebf14da0c9c2bd93a10539056e007821902b62d6c169863b0d4906461c8819082e70b4c0b94391992e003a0c8c00f07223afc5af81910d050e460078bbf0c8e0dec0c8c60103210dee57493490ad6208c2d685ca864f5c4455442ad8c9252d4a2e865f22ba019a10cd4211571054e01882ad04120864031858309ea1dcc31e88cd0d2a17ac45f819f064e333c517862f0d72153ca29807f02a50c9e193835f862e21c43448446864f2c246db830d8be618b45c8421980c6160c324830d17160c5c493881d118a197c10c8ccf0c190c5e408891706f50c36466806285e31954367842506f90ab6018801b0412018c5e0832f088e29bc438870b102203ecb248b60841356ac32a856f0d9e082402780f10c650a2e01e8b188513478c88242198bd62d142f98470832306441dd42098ee6002c2c685f90c7a16bc014846d0755076e01e8b44834f19542b8941882a3171432f4031828600c40d38bd303b6050c0a88bd9034e2f4c00d8b9b0c9200c41048b6528d653bc2f68763210e2f52104c143034e2f4c6f2803082a3050c0d38bd3006205440edd3911585054600d8143173619245038611071e05445eb41a78286006c5cd8649140e00c40fb81a716ca04ecb88868715862f5c88a8583220a098c0ed8bd900ce18241408811089a2f520edc01b02862e6c0d38b650d0e00c43008dbe834f050c00d8b9b0c9200c430481a5034e2f5c26a87150aba52345ea83cf2205069e00d8143173600c4681829115862f5419a85632551064605985b6828700c4a0f8142811710a4045846e828700c40c886090c3a069c30481db0c3a1ddc1018063216e48dc722882f23ea06dc2f69495016e050c56442038c1206ac1fc859d22060eea0ffc1a3281a14845ef41e9aa421a6a0edc1db035618243b98ce916d202c4b88949517d206dc2ce930528ba2fac2f68be683b7282c3248ac70c222fa41c7856305162f9a0c8c01b00620fe40c88609038718740d3c5b9016247f4a4a4191973e2accb53851a82b7180418b410584c6019e03381050491053632491151a62441413181b31272070c0ad403180622c7400d8b9b029a31ac5ec414d8062053458e803d00362e6c324819127f62d9431e82d514ba1b545ea419180622c7401e801b173619245038ac3071e05462b1844917a9053600d803117362f4c58e803d03fa2d946358bd9029a160c07681510bd617cc5ea84772bfe53043b7849b0ed61c5c036415180622c7401e801b173631ac369814d806211f4561408b88263322018c0310036022c58687c908520534593958f27522c7a0a6c7c907e610a4007814d27f60d242c18afd0c6e104c6ae829c829b003c324898115220e3c22485631645022e00d80310cb600f40a68151034e06442f78b6f0d96022a0c8c6490cbe464c4618191222a33945f141a782a2053401e93fb18d613620a8c14d0c9200f43e483f31d7e069c2f98151205e08241019132834f059401e414d807a10a4323814d0f9210a475f8ba501aa065e9d48b9c8323230c1f9843106ae46b20a6cb550c7a0534622865f0cc22e940ed855b0809053632388c3118a44541d78a5d055a03545ce4031803600c45908b0d0c9237bc57e814d0322003c5928b2705be445449191050b8a0d7a0c8c14d161a1a1c88a8923220a53cc1af941101fa171438e9523164d056e01d8006829b2c3432489810cbe52d491788c3118a248c48b87bb0f721ad41af8c5f0ea61b5c37f851303d100c600d803d1bde056c0a681fd18d62dbc01885f302a100c691786d300610536324803d16d218f46358beb029a059e52e86d482b737bc01e8b9f16aa056c2f781db05aa2e920b2cc5f2b8e52d20a8c00b16d505365f5800b17cd012638580fa806f19d4a5a4031ae262a8a00dc01b0ca6) (q (ReplayFast.packedGroup 6 0x82c12541f9a8d22b5c0709467049507d6a0f80af0c8a067c308849f1711067e32980af155a469448a892303f102bea0f8203033e0a840fa855b047e53bc04980ae83eb158c2ad8653054a08fc0fa8b86854b18242b1855b0c8a16ec0a5954510de21c4491891712c21f0c3bb871d072a2dfc0ea83ed0792196427a84e083eb196427a85350d72153c1ff81f4854354d400d419f84061914a34849f0cc2230c4628923122e067c3dc81d508721d8c0cc81cd02e109de4db8ac88453156c3048281045209dc56f4229829608a44db8ae6841732e498b84448407507c32982030ab6082c554860905022b9c13bc277136d082e033865304161964a9a912b0036052c562828dae2e0c5c438420b954a052c84a42038c8a198446188c51246204448b8d5504062aa456e82490f7244ac0c287630c46182495642038c8a198446289171022230c4918cb9041607e2057c7630052073432c86b9015d07e66aa909483eb181c18141eb8c46446a0e6c1a9090a21fa0e1c40103f10686169832f0d0e2184a8d836f221d060e169836c81830f443534021802e0684060802082bb44ac0ea83ed038618640d0964b04a50146b388051039a05740f54051887614148b6819500a2188c0c141c3a256075415041ab87d250d20cfcd5516f9052e6aa910d0f39050e197810587a2448a061c1d508f500b62cd802c8117158c2ae8abc80cf030c045806706c600240a581050036050c0cf85eb0385067e32283630012197c46288cf122e21e4b8b91a5060a2efc7cc8b5a81870d8c0a5801b00ce022c00481050c8a16ec0a180c3085a068c0cf865f0cc217ac2f6855b06b2151495b8d1f050603342c781f50c3a2ef430b8790833f230c46288cf1246245c43c97170f7235543b18c831769030e1b1814b0036019c04596a7020a050c00480c30bd617b40d5861d0ab21ddc8fa8bbc8187191432f88cf10f25c5c1828b5a80cf019c674800880cf0d8c0a58143020a1914045819f07320a3415285eb0bda019c218800907f2030c5c3406786c6052c08285eb02860b4c322800903ee019c3dd87130e1e0d8c0a58237020a19140048203036e098491b9133103a1df43bc8919082e2122061c7730166030c3d842a58c8a197c4628917234a0596037871302c90a3604583630296050c00483f9020a0a342f581ab045a515430e428d9e321a541828aa8833f0d8c0a58143020a022c14685eb00120fe42dd801b03561dcc896822d0ab201d40cf83ba851b1914a2e865f0392233c43c9717060a2df2145c397075d022e045800883eb5c5ca748506833f067c0fa4277862e2312101c0b12929019e48a891f222a1f941309115046e098c2498066822f0ce41fa835705463d749f4967f005e045c16b82b0829700241ac828d0c121dcc1fc81ab22d2080c1528559045a0eec0cf92ad03ea163c0a54229ab46230a0c9c233045217acb77417f8c92172c52b838e828f0cecaaa85f70842051c0c9832508260ad41c6414d834610b411e8357086e05fc641413b8276053413b83a881bb551443786550c92127c2ad85630c2a03745c74213852e001ca7941c58392321a0c9c33b08d102766aa8c1a801711445744009801202742a28327001617ac238803d041208dc1f0835706c60fcc21b8647235a11b440789150cc21eec42d8777246e385472281c70b7e0714493892d112e24642808193160d082658b971115f502761b183f3121e002401e800f08e2002c2f5809d0bda08241c8840508de002401e836307e642dcac78561152a14542e1420988fa5694588409d801e0a2c5a78b4520be2cf2005c36307e6243c004800f08e2191c01e865f11862314491891708fa517470a81b70eee0e2c20285db0a410026004800b0ee611c41b183f3121e37bc10486470bd613cc291809d086e0d5c1f08213235a230c330855b0a12120c0a587872c710276202809d0bda0fc2291cb190bda2c52279c7730afa11dc140850916122bec109958f1601052e0a3835707c2084c0a580f10842496a1f8cb0902fa2cf21a1d54528f61b1a04ecb3902fa2c12005c36307e611c4487809d0c8e002427f800b0cbe231448b88c3222a0d8c1f9882f052e1ddc0db838b080a1eec3dc85db0d6a2cf40b2c2370cbe230c88a88c518be20bca79829712321bfc36b87790b8e148c79a80bf09e50276004836307e6243c238816500172c4c9c1806f065a0cd43858c5f151e1c7429940099bde0fc400485f30bde17ac1b183f3001607f43b9819f0412018c04e8b90801711c42f785f30a4e17ac1b183f306861dcc0cf800b00c62f1c04ec0cb06820272005c00b0b162eda1a1c64707aa55cc4f1948d2c2a21bc35a86ff12460d0c3e0452793fa26bc16a89f087e337bc2ce80090bde17cc23883f10c9217ac1b183f30a9a18f43b98527086e0d5c1f08213235a203c46189150cc2156c2848477170e3df4617452796fa149c16a8c188a9b167400485ef0be611c41f885eb037a33fc2a6881d0ab61b743718b8a87e32ef40058bc080130fc411b86490cbe464c63588c5122e24643dd87b90d6a20bc62f86d70ea61bfc004437186e24042299c5830e950fc66f7859d0c8e197c462847107e2191c32f88cf10f2231448b881108e20d8c1f99383105e1eecab98777135a14cc5ac459d86c6243c1f945978e5a0be22c5c78d0a65) (ReplayFast.packedGroup 6 0x15bc48b88790f725c5c3b18ab3039a16cc3968132802f59c49a8887b032a00ba005cd03000f001c07e801700d6024c0118015060658d4a28800a8047001c00b806b012604940118093002e0c12049c015000e005c035809301fa0c5c18a40938ade024c17940b38ae2107a035c017000e00545ad80b3155203f4a79881d222a245c4618883171215bcb4f94b50ac617ac03540b3802e001c0928b6905a615ec00a8b5b00ce03f42dc80b305261c74189911f2821005e00b80c50c9204440034017802a031400b812b01ee058c408887102765a9c2234163a8a25b8a09dc33b0406035c305412b802e005409596a707f60312095c017018a0054095887110ee20444508249049651440c280cd0c8e197c33085eb0ab658bc0148abb06fa26dc031412b802a005c062800700ce04ec095879d2436111c55b832d05461174b2b413baa8a2ad200bc0c5000e005c324811181fa098c40e911510de04442234017802a031400b8007024a04ec11a81a12e222e8a09dc067175e31f40184017800e13d42c180670c7a107c00b822527d903760e78198818b001c07e801500ce031409d80dd01ee0ac4550413b818a001c07e813b0c92098c40e9115122e21bc092971702c504ee00a80c516be001c09282bc818b001c07e8067018a04ec06ec64904c64454411886f125a5514b8b8447088a2a94551832d07a20374553413b802a0314550856f2a8a21c448b849f0c5a0d62062c007018a160c32480fd04c6208c496911510de207448b8447065a504438e82ae81bb504438e82c4818b001c092822e81670d1c0629440800f005434680070166037407b83030c9204ec06b94691dea172c05b96ca82775c4457440dd802a001c323856f01661a3406e813b28a251ac4078811222a248c0c9c29d0386018a09dc0150d1a001c05980dd0c8e0bc42b784ff05ae024c57340dd8c8e15bc55c94690ac6024c5de40b3800e00543468aa916b619240598611171102ce00a800716b619240338b730d1a2aa42b780b316d25c4c1699349020e329c436881d1ea21d0439d834d107e514c5be93d507d20334b208f3c81671cb44fb80632b1e513c5be400781ba486c34681930166192406e81a90cc2156c03381f5000e0cb409d819b04965264127845b2d6d07d6b888ad6832702cc06e868d0ade13d403382e5000e0cbc09d81f5158a0fa40cd82490496061417481930d3e18f405582250201066e324880f1022445449188c5053a44144b0819b0cbd07d603382e50c92001c060832d2c3215bc3968553064a557c4fb80951e5608a40fa843728f10b9616d832f00621cb44fb944f012a563c56842dba45e111c43791151246185488289610caa066e2e28094800f192411a922f2a36111c0cd80068167037400a868d0166080eb888abc816700541fd80b32d4103763468015064e080c07b82b1066a31b406e42b196be5b1c2b083351e2e3c0c3a28f0a84070c9c3468aad00ce2a9400a8aa104061574555855b0c1e0b9404a814b154e0fb416d83610562483a193c36d0d1a0c9c27f80dd866a19248d5954510de4454882892312c203742e2806286db0054193954510e2245c2b78609093e0e541acc56316b90c9e00a868d154219240338aa5064e348c1ac843105e30bc4031435995461cb44fb80950296513c55343279186233c2ed8879154e5c5c22383ed0563161c55142038c92198495482b11186176c1968aa30a062a9a0d4c8c3118a233c88a881110f244141248445036e06141e7942c818308d433088c5119e204443c82028167019c55a82351956030438e944f156d008eb8882370af6019c6038be9004630cc64d829d2d1a306a011c6090c8e019c16b8c2d016606a4011431b8e2a24540e2806e860b00545ad8303ae222efa0a8c927103a231470a815104c10bce5de82f1062e11345e042d78bda059215ec36116a90ac6b4f92a9060e2432152cdb70f7508be31e801516aa0cbc169971710e220fc31d82f2845717b4ac78c188427124c10941d987da0764117420b990e17142d4400790de21c40c78189222a204488282630496246400341f9975a17b45d841f58c0e32fc24c8112838b445449181c38bc60a5a0cdc13b0c9208dcb8b832f033621bca8d824b222a248c249818f0312034488282630f8217140858479257104ee11b82990f3a04ec43741a99bba4fb20cfc3d1038903061a680c082c746945b640c586364fb200ac0150ca602be03180ad8bf616340eb80c528e204a4089822b0156164204ec34d07a258fa02dc609034a18fc7c285b10ede3b7a00ac05b013a194ca1d94e104aa102c4be8411081218fc0b18015008e070a04ec51100b707d432980af01ee016c11a80ad01ae51442b0921b101e10cc4228923013a075421c83ed299651cc5f480fd05a60cc42018860815b507c02d80af2e221914329806715ae2ba4304814b15c2075421c83ed0332532c0b896b7035246ac11785ed015a2bba02dc1f50ab6194c05780f700ce067c0fc972d0a32181c0d480ad08fe1a8402d82bd046507e621a8aad154a157455586592b961464303916d154e06a405681b7069a08cc1e7963e833f02bc0fa8067033e1584b968b771712181c0a58b8103aa0fb4a398199025204bc33841f5a83e19140fa9469046a02bc329806703f2198446288cf102221e400582038492))) (q (ReplayFast.packedGroup 6 0x4040b6851f2c86197c0e19659041505b60a58645001613fc0038b0105ae167c58241018c8a16ec005800715f6147c32f85eb0cee148a071c047020211ac07141018016001c57d828d1619038e322800b000e2bf40d5865f136e17ac33b8b22808f074c02340c1868204843564047800e002400585830b7603041a081210a56318c0b6816b03be186431281b7008e03340e882250202038c483892710e20bac22386de8183001c0608b03164208d4b4781928183191400584ff000e04dc0a5827101820734b8b86c510de21c42f68923048e159c4b087c301a222942de871f10ce51fa0e6c5bb000e5a3c0e641d3821a002a0e8cb03013a2c020c9cb370a521b7a005c833001505fe0e29633079e4c42005c17f000e00f400581d11686064c18d969283a3001c01e800b001e0744592846b169d07461b08007007a002c00780c5164d06a62358030801720cc00381a9007a07445868009161e2c4c0078b19162e052c588800b0b3e2c520e8c007007a06a458b8361162506a60e88347035107460e88007007a08220cdc1d30a3e066c33041d1868e001c004803d03a2076457f971116610766090843b000e003c01e835303b218a439686590af6099c14993ef036e13c4a4481db03ba513c59d41dd846a1914b2182df0b9e1f020edc03916010746003803d03a2069a0eccb432e222c0a0cdc57903364cca0e8c007001e00f40918c652d1e15ec063816b00ea033403981cd13421c74007803d0cca249c408824b16122c0c0a58b00839b2c9c590814b163d06ae4678879118a2c842978afc82ff001c00781250c521cb42bd855302fe37820d4c007001e15ec0918c6519b6031cb47840911ee441c2ba8426834f04cc00d8b0e83434454491806504c650446f082dc833708d40cd885d101e2454b15419b86ce0da4a80400b8c8a002a0ccc32f0cd106562b786b88327003c0ed41038cb2040a0c8c00f032105fe19c868482c717ac16c411f823e069a0a9c03117b504ee0fb800882670d8c1f9408989fe022201ec1f7007904ae327838e820708fc26e405f8d76017a025c55b0cc22314408891700962722071c811122e092c64f87ba816f510410f92be81270cfc1f24007a83e001a011c64913c2197a006c33b0a05001e0068015000e008c8d289151246024c30080b70aba158455c8ae70c92263205bc4d50762192406d8ab88127469448f88a1122a248c88a80630126184432f81c31571002e2ae800a812719143248bc0801717b49d84007801a002c00a8bbf0c92008c57480931836001c0ee878d06f63a940bf4007801a002c00a8bbf0046024c60d83ed0c92001c61981a505ae30b407181b7016d038e3248261246e20743bb8917077d024e324958f00c60dec0228be88047040c003400d812600340118649234a135448b85e48127038c0068023002a024c41b97170f3a04ac0ee878d03564e5c559412ba72e2ada049c01500ce04aa045c0b12cf5003600380232a261d8c0718067002a002c04581f7001a443c4a18335012616ac570400d8b76003456b40e38046002c07180068117038c2fd808a81c706942fd8e49252e014c07185d303a20c72045cabd2a8a191c24f886f0116248c0a9412ba72e2ad2081c1a50a49024e19a97008047008c00a800b0c8e04dc03180932a8a21bc43b88a1038a197a05bc0b70d21024e19a954510de21dc49188a11aaa25844418c6f0eee2ee45e283ed2bb6527a011c6470046018c04980c5001611acac78acb15c20b5c7b28aee8127002c00a8067157a2ad40a58ab706c21354559808b1eca2aea011c007034a002c03386090046024c081812b046e304c53d8c270f3a0d341e8829910e22124a4682e107b5040e049800700460694323800b0c12040c095d1a50e2a2454a469115079e0a22081d58f05ae15646104093800e002c00a80670125031618d91a48127069494b80cd04aa103420486090046024c1bb91a5122a248c062943917490316a1c8d551739024e5d78bcb17720d341e8963f036e19aa011c3ed0a71002e003823d09d20054003800b0046191c06280930206018c1488609034a190411e86610cbe156c11581c509ea037448a87b90f761d8c38585b32112188c0e586b90a9e01e40ec41038cc2158c1488bbc8127031432384ff1186231488a8923020608dc9a494f3052e3854a0880fd01fe1c7436b811110d2171c04941118e021c8c43288f28207231448b88c3124619043dc8763034a182414895130b6616d45de8bc10b12188c2c78483202e0fb4081848d02ee1662081c5ed118622bc85a931a818b191c55c80c5122a247c48b911512462284330865f0ab6064a062c4ff0f720a443b18ae72a260b5c0314093aa46018a017c7770e3a0f3c196829a8047008c01781f70126003619a8a6f0e2608dcaa2886f0926443c324911504c6040c882892318f6258433283430ea60032049c023005e55144379115220a0cd418f922e805f008c324800b09fe001c11e84e900c6563c16b829105b62b7c196832f08b62b22011c007047a13a40178023066a002c003801500c6127c2b186090522052c8fa910f176e1ddc3b1806b87da1eb2017c023066a001c11e801500ce13a414881f92705008e0058007047a005427480630046156c1488abb0bda00aa011c641047a0694274860900c6191433088c5119e) (q (ReplayFast.packedGroup 6 0xc46358b6f03d203b45f583a307ae285c5f840f380fe001c099813501e631ac324800b0ae202140598317118a197c2f585f303d502ce63581fd0c924e940c6880f103244cc0118921037a17ac2f98395184602cc61740f3800e04cc0058571010a00ac18b8b33124e2074438941129e61834079871d01fa2d142a983490f92088caaf867a826b01fc0038133026a002c10180850016160c6358243171636dc18686948487002c2c18c6b06921f241118b910be6317c232806e84471f241a4809113aa1c2c244420398d6002c11e81e901f6065c274870b054a30220cbc00b047a07a407680fb09d20e8c385806f05c617cc6174135800e002c015813502ab02145844135801615c400381e901f61c2c3dd89171b6e0a745a240b387ce0682042c4e904821094059822280ff01fc04280311566191c0038b0d007a04d45aa8139174a0b542408ba0826b021403f8031000e2c3401e8ab303862e8428e88c5119e245c43c87b912ee1d8c5cf842b0f9204d403185f90ad904d63e48b0d1512065a042d3fd0109023e3238a8f156a00f49d281391022025446282d50cbe17cc55d4085800e04cc03f80850c8e023c09a815500c651ac2f5858d0c7a0b544e48871118a449c33085631779055690d8154811f2a3c55a9645157102160038133010a01fc5508b5b011e2bec5ab82e3066632e40fc870b0ab6018c31984e882ab2c4c09c8baa826b00f41598b16819f158420c408f96be023c101408580fe08f40428007019e146c03f8085000e033c2b78135038605540e3cc450f92191c24741558f92033c3238b150ade123c63741358b7601fc0428007019e191cb5381c3026a17bc622938311922ef43fd84f50ade158c0aa900f06e2416406687411f4e4d4209acb130a4646aa067c03d28422c5a042c23d00fe001c547803d0a3601fc0038a8f02662ad432380d50bde2adc2718473157101fe0428007038e033c09a806303ea13a42b7807f1b5e1ccc319413584520544635831715f9033e0e380070c921fdc5368823125a1f0c38e80cf00c6064403fc4e909ea15bca919597048601fc09a40cf810a001c0e387f7104624b432487c30e3e041c72286d7103a245c53682370ef23c642b58c6b0b7a156c43480cf0755071e0038085038e00c45518a91049e087e9d280630c86203a0e3c085000e19240e3806303ea18f413085f914ba249c46287c30f82198438e87770ab6087a130c1f5026619245528a8d09d2515c6d78aab0f9217cc112c4e31551071e6358151151a071c18b8a9a819f245c408824b0f721eec48c80ce8417082c81241518c9205420e3c649046e0b7c2498649046e0b7c88a8923038a0a5ca7987c30f8233ec03782ad038e0424390871f0ef2231438882250a1d021611e8085000e09c4117864904c213fc0e18c6b05ae2c8a138c007047a2a44127851b00790986018803d164a0594441424f98d62a420b2c649046e230c4628923038a124c48b87c30f8201bc3dc877d0ef2031637f87670a79021611e822f018a1fdc0839115118631bc7228777010a070c63581071c8a1ddcac787f7222a230c637886f14da001c59c8331088e05945a085eb08a502163fb881d122e29b4003803d07222d24302808508a65a4a062c0070b76031427f8247838607cc0b240c5800e00f40628a9a845f018c115c4e903e9033e06786b509a507fe27a86550c6259bc0ff4229807a2c941598afc844b204412489190a61087e32a84e92102020c121813484131704031420598d62a4a101cb5b155229b45c441f98c8a17bc27141f5800e003a0f8c00728d62c0a0f5c281181d07a69fd800a83bf002454941dd866214320edc40104aa18240d28511287610241199103248e07ac02d41d982ee1d220ebc33b2a7d07460228062839b1cb479741c38afa09fc23b86050796139c03c81cb23521744b174021a8e208140eb802083571bc4aca41a985a64e52027c23f0c7a19fc027858d0bf216940f88a54834f065453c415982b21eba0c9c12513ed05fe20590d281c71cb431481251d89016e02d943a808f15fc1bf402b808e038c0bf813b0bde002c2c186450cbe230c88a819327f600ac6728baa8327011c00585830056011c071817f0bde191432f88c5122e204409d800b0b0631ac5d58b5706921f2412587b90f761d8c3858a47135a0bbc6ee9098805717bc015417f80160a84071c0470bde002c322865f118a245c3dd870b01f6011c2f786450cbe231448b87bb0e16002c2c180e302021f241ae41018bde191432f88cf10f204e4635897716b5038e361800a8093043cb0a40479066001c0048047165a002c2c1864509fe038c024834101822c3cac78b2b05ae05fc0808b2e8093002c024803082db0cbc53740e3800e00240238b2d15fe038c1a0816d161e563c595817f0d0d05b6003804700122cb457f80e306821914090868712461f046aa877726062caa071c0070012011c59681a9034d011e02380070016160c32284ff01c62c4c16b816516820714080c9150c59038e02380e302020d04005858309fe052c0b68165038a21bc48a8445088e1eec3dc870b06d207a20b2c64502c905b6005800700122c441a082a307d60b1c0198ddd18910406080800b0b0611ac322800b09fe001c16b837f164504060058007161a0126197804914dd038e02380e30c8a) (ReplayFast.packedGroup 6 0x18c03fc23d0e5a01fa02cc6470cbe230c491911503ee022411b94f3052e504470a849301fe06e436b86ff0a1500c60978009007a08f4018813700b217bc28d4059802a002401e9535001200f40188137047a146c0048031007a01bc323865f118a245c3dc81c30e16190409d8c6b177a158c2b793f3209a41646ee85a30f4a19cc7f04031801200f400a80310bd617bc2f980c501960d0406081c3185e2ef402c870b0f76245488a838319fe306202cc58d0b0603b43208c490a5a4f5424184f71bae0e1448a808300b21ee2062c1c315cd00c6004803d00de1c2c07d80150012033c5448c6b15ba00e455c400f86ea083a004c0f3000e00240078031165a031419a849f221e29bc9c1855b0ac61d8c38585eb29062cba062c0070012003c0188b2d01e64e5c5984031801e001c00480f3026e00540188b3102662cac062855b0ac62cbca9a84f50e5a5664587958f00c50316003800f001200544c282fb0256113c58740318c8e1844079400f81e604dc11e8015001e031424f855b022a018c39690810caa00c208ac0f3000e04d400780c5093e158c0a58138818b003c09a800701e604dc00a82fb03ea018c0a5898b16761584441890d1d8e23143be8779122e1ee406287ba801f03cc09b815100c604d40078115047a13a20a8c135001e04540798563000e00540b48151089e065a0a8c135001e04540798563000e563c09cc1c3167104560798561000e00541c88114801f191c00380f3026e005433088c5122e1ee43b1813900c6003c0a888930c8208f458995ff2232195c014819d035e463416484f902590546007801513f25a7a09cc8c3124604d4003801505f6355436f844f02ca2c4209ac00701e604dc11e8135027215840a8806309d206420a8c0f3000e04d409c85630ac200540b981512a6a001c0cbc1c3162905460798135002a0bec11b815112320cd41ed41738c8e005417d899f066a55148878a6f23ea21bc3b387650e1e1df4491851313321f0a09cc01519723b1c486832d0eee1c741b94135800e03cc00a81350ac2158c09c85e902d3001c0e18b40827317a45a14135802a17a4003801505f626440958039162504ce2f48014826345a400a412f91260052094c33707c64faa079c0f30016044e00a81038c8203b42b88125287e064c1a0872d01c6135c0b440f3847a001c079809509d2003a079c007002a03cc8b48a8e81e7001c2dd8151122e46941238a9a805f4c4441791ab005e317a067c0150e5a08f40038095001e01fe32a9523006304c4079401b8ec6295200ac01b002a00f4018823f0d86146a00dc015007a15bc0188659047e17bc31e8128802b01fc018823f003608ac00a8b268037040c018865900fe08fc00d800715fa08a42b7863d032a4a2c059870b28b5006e0678103006201fc089801a814318f40ca80b32515006e018802b020601fc00d8ac715462a440a58ac50142147c13b41038062196411f812f007a15bc32081950a6a040a097c031000e074c32c807f047e2a44106822b1642018c19a910f14de4e0c9cb849f0ec61c2c2f68b250ab60b0c59140cf8062335c0674113802a2bf490d8b20819f01fc0038a9080b31d8c02c407f819e04dc03f803d006208fc32c856f0c7a13a40ca806328a617bc0894129832a4a2c089c6d1016504362b78659047e4b8425180f28207514c2cc80b301e2125c014810301de12148d940b3a7e6024424280b281e716642b7864109ea18c42fa84a10c6a072c2c98172819f01fc01e8031047e033c66b80f309d20252079c07f007a033c2b781c6819f01fc01e80310d86033c03f803d0c8e00c400d823f0a3604e42f78224819f01fc01e8031047e043428d80310cb201fc01e823f0bde0654a2986410ade13d40e1806f00521c2c08180ef0a5901fe0798031019e01fc11f86590f9204a408987c9026e1252094c00700fe033c018823f01e61f2432c8211160e044e2b781a681e7033c03f8031047e196466b8007151a09942b7819519c5033e32380310cb2033c0798333224e21bc4388923122e1f0c38e811309ea32e49c18a6f0ab617ac385928b072a57548cf802900a6040a089c0cf01e6449c43b88a11106001c03f921b160d03ce03f80cf000e191c018823f16060acc5a1856f02260c5c4628c6f0cbe101c5a040cf80fe00c400d8007019e1b0c079411389d22d12079c031003601fc00380cf0c8e08fc5468a970a3e348c33085eb09d21272067c64700162a6c546819b152d02ce0148102814351cc0ea80dd025e04a408980a10d2101fe0188cdd006201fc27a86410cb208fc2b781950386573c014810301de0c8a03fc031000e01fc09b8647003607d403180b32d2a0ccc13e91f5221e158c2b087770ec60cac5a440b3826e07d403186470166052c13e8561167502ce09b81f500c62d0c0678b3680ff01fc66e803080ff00c411f81d3000e2a5c1178031000e074c2dd832f06c24e0c54d81c303e500c6018807f000e04cc0058197006201fc09a80b30c8e002c2b8808500562d849d2831710322314490865f0c5a03ca09ac03100fe001c099800b026a065e0158085176104d603f80b3001603ec0cb870b0bde01ba079c5f3178d02ce018807f00160214003802b163100c603f80f303d600c40058571026a021405941eb800e00ac59381e9810a002a09ac00b010a)))) (q (q (ReplayFast.packedGroup 6 0xd60038aed065e2b3a018c00718622bcc1998bf2805f459c03e917a802f001c0838a210a7e2fda00ac00715ca0e9457b4009801245a400a940d1f32150ca70801707f200240a681a3085a56fc9238146802f0fe41ad9546802b02f40038015001245a45d98adb002e563c6014017800e05740498bb318161934aa2939710de005c60a4015801226740038015005e0024018803500a200dc5dd83d1066a448a01bc009005e005401880350b761934aa2886f222a248c13180fd0e5a15bc0e184eb0aa500d601a9169000e2eec1d28bcc806b001c326819f272e30a2018c007002a00bc0048ae5069a0f441d28af700a259dc560402f800e0054004802f186a01445e18007183e0d34396856f2cee0ecc1e78293067600cc3a5402f800e0e9460f402388021ec200bc3ed086e248c3e087770d2e52a40e58016802b00241f6833b1eba0a8c01a8388801302f40038009002a054c567801b800e09b200ad41f0046006c00a83f91f325034066802b0846002cad287b88057001c576837715ed0056003801b0012005456d401b800e008c004801b04da001c560958f15c9008e23995cb000e002400d842d0346320c3b1826d000e2b042578aec8037001c56d8bb3051e302a00ad4210a223052005c007284230a2004c1db27ea001c30481a500162e9c0048ac1066650845e6810517760fb406e80152875002e304801b000e002c00485bb159e563c5f283ed2a8a4e5c4378bf7222a248c03281c324ce50446f080fd0e3a5732005c6090012002c00dc7c70b0a168433c86230b02016a00ac233045a01d40e5400b851e001c30481a5287603340a1837715ca2bdc1f6801480134fd49fe943b000e2f0c5f68aed020e0cc40048c1f07da002c0d28609002b037422f822c8017001c0668bed05a62bb41988bc3020e08dc61a94df0e2a57449b4836906de06947984009846e07241a687812686097c40e8821103e21244238857061253fa003c0670046001c2ff8014800f008c00a80310bfa002432380070046005400580310242160c0158341003630242ca86870e3a248c35187c108361ddcb1c85f709c9001e0118015006200ac003801b005d00c600a80230016006c00380090056064c5d88b3303fa3022017c5fd1665002600d8009002a008c005802b03262de2011c015006200f4a9a802f0046191c2408007006e1364018803d0036005402385971759011e0178647004651a42ad94511022001c01b829d09b100de01186470062049c0174031804600bc1598647000e006c598848128b62cbc3858090805f008c32380070036077c01e863d005e136416a816715a900be00d8023000e077c01e801518d654d40474023802a001c00d800905f626ec57f803d005e04ac011402f803600240178b79000e2bfc01e8aa5002a158c39682f916e900be00d8009000e2bfc01e801518d6008ea9a8b568037006c011802f001600540c9800b0bd619dc2c180e3002900be00d8023006217cc2f7800b001200bc0428b908063006c0118009000e002c0178b050bda0552017c0470015008e00d8015000e008c017803703a2191c2f580150bde17b4018921b28b62d04385833f0f9256b201bc02f0036001c0118647006e018c0228014806f17ac2dd81f300630a0431e8477009500be0118007003600540e88009002a17bc2f68b050afa179c48a81c52a6a2bea011c007002a00f4011802f0566486ca2d8b430e161cb43e48458805f001c011803d04c9008e01e864700122a343088b06803700c432380590062002c00a801b067a01bc62f870b0e3a031200dc031000e00bc01180830c8e00dc1e980cb002a10ec06a80c102425774004800b0cbe231448b863d0b1a17e400d87b8819700244ee8b5a818300244ee8b8a806f002401b8b028107191c0048b7d006f020c4ee4023805e00c409b8023018200248c98c6b006e2e0a062c58314e9030609b80230c92001c00480151602197c62f94b51186176c38e80fd07522c0c168939a8047192411b801505f6008c32f818f0312230c46280570c3d00be0188647005e016632f88c51022092c066800b0c7a0c640374057a22a084a017c031005e015c66b83e70c8e002432f88c5122e1ee43b1802b0f921eac5b04057802a00c4017833d0c8e0f9cb198d0c805f00bc0f48030805f015c004802f1715015e02b8031001618f400a81e50012040202bc0070012031201bc037001500c602c80070c8e015c32f88c3118a248c40893a50182018c331803081833554a288a9480af191c00380090cbe231440889170f721d8c06080630062163431e85f92232465c02b81b5048213a2060c0590c8e197c4618923000e00246aa8b0118d604c45ac405980b20de400a40598c8e001c02c865f0a3e191c32f88c510224e9400481f1152d01660178007018200243238b0300de197c46289170f721d9c3b280cb00c60164a3a8b5a8197002400a9169020103160178b02818300240178aa881070f5c11d402f8c8e00bc00a4031807a0024003811c8013002401e8113026200c4004813b01820314065808313de2eaa065c03d0be6070c5d64083802a002401e80830062002409d80c501aa04cc5d440c5802a002401e8c6b010503060048031027607dc55a8205019d022627a92048063002401e80150206002401e8015010600c40fc80088107) (q (ReplayFast.packedGroup 6 0x18fc065863d015b5c4408e407b823607d40f981f91dd501c605f97110225011e8b4804680db04dc0104053809205cc07080bc8093036c06b80c0807f1b6c96d401d87aa0f5c0b240198c7200740148018803b18fc00e4019809200742c68253007e08fc32b863509fa006402980490bf216c200cc049003a006409b80f5025a09642058409283a05c201fc56f003a190427a86390cae08fc014810d0bea18d439287290b2603c4036803f0279013e067807d07ae0452024c01d0bf2195c0d7819d02be18fc126888e803b51d400c804f009201ec1a6801d018218e402280c5011e157c06d871503b90076027823500f60d34056804901024e94407801d10c201141698090803b013c0568049010201ec00c93a5101e08d41e98071086a053c31c80450039053e06c93a5102a1fec2af808d029e4c54404407b82ce08d40248163009e011412b8168809301242b78071068a482a024c071009215bca9a84350cae01ec8b381612a461cdc1fe803282c301c42a58ce280f701ec2c985990e6e1ccc22a845708161e142ef87a30ec101ee38c862101e1013e0278049003201141988152809f012405f8019015a040c09b804f022632a406c88150ff618e40b081b480e3006402480ad22d251d403d80bf0206059407f807107aa110443888111952013c089407b815a012403d804f0101047e6d6829880f751d411f807b274a205440887fb10e259140d484e9023e072a0d4c07b274a203c429823528ea45a432b808902aa4e541a683d30b1a17e418082fd05fe541c3408f3920020eb43bb854b2e4d047e00c80d9274e058431c811480f745a411f84e903e101c60a9833301fd007603c81a902b9006600c8347003a15ec038401d80f6006466b801d009202b408f81ad0d8602020d6d6450d86030208fc6c3022501ee00c8cd7003a048c67a8049015a13fc040807b02ca0f54263407b815a13fc040801919ae0074b2283d7068e15ec0389169083a023a038c12318ca01c40b5401980f6063c05680930092044431c80292c8a006405e407b99ba02f405680490222013c0b991690306066a024c11f015a012403d81910326020203dc049023e048c67a8cd7026e007403d83cf07aa05a41a3843b0e5a51e424d826e80f7047c361811f0af6048c1a3816b023e0d1c0248cd7026e007403d8123019a043c21d94390e5a51e420d840d07ee5632087c1b3011d012617d811f00f6335c09b801d024633d41b180ad00920b4c0d6810f0102035406e83a10d0e1c74678410f85f6335cb8b886f10e2248c4308811122e1efc0f3816703a633c408780c083cf09d4124824b0f761ee40ba818b0d6a1d540f3884b0e1e143a0f3ccf10e3e034414a41ad823e335c09b801d015a01ec0918cf505f601240f3971710e2245c3dc87bb0d6a06b20f8c1d3018106b63aa971710de211413c8363035a1c8438f85368093335c11a861303e2059c0e983d5009203020f3c861082906b6197830e823f11d48b4801b076a02b40c7819b0126067c1ea811f06d6079a08fc185031e066c08f80bd035a02b404983b5033e0f541e295ab027a079e20e8172823f02b404983b5033e063c1ea893881d713a40b9403f890e186a00ec18f024609440c783470246195c2bd80eb09fa154401291690112007416980cb046a09a40b585dd0bae00fc08e81e70c3a03fa075c657024645a4044857b041609a40ff80eb0259007600e811f041704740dc82d3234a1c5448e80f910820bd2102cca9023907c60f880d484074e2c62c41ff824650020fec6bf0f4d07e60fa84b31de507d608d81f3099212c477641f3899a132c25a411b8236365c26784b921f507c6466808083d70f841ab886f051621c20f4d169024d079621581e504aa024a0f2c1f70222067c66e812703be19f43bb82a700c5077e049819f151204420edc3470599074e04783610195072e0b195730239071e3608750800f001c3594081800e02020dcc007098906d6003827a8363001c8b741a7800e59e20d2c0071855068e0038b1a833f001c572419b800e2b3a0cbc007174d06460038b28831f001c5764189800e29fa0b9c00715ed05a60038be482cf001c5c24165800e300a0b1c007185105760038c2482ab001c60f4151800e30f20a6c007179d051e0038b988287001c61f413b800e30da09cc007179104d60038b628267001c5e64131800e2eea097c007176504ae0038bc2824f001c5604121800e2d1a08ec007186904560038c308227001c60a4111800e2b6a081c007166904060038c1681ff001c60540f3800e2d4a06ec007167d03560038b0a819f001c5a640cb800e2e32062c007172503060038b96817f001c5bd40bd800e2ac205bc0070ad102a600385648127001c54f4091800e2fda047c00716e1022e0038bf88113001c5f64083800e30ea03fc00715e501f60038c1080f3001c5f940758f661ed4036406f80f21292033c6090af6016e1e680b70115016632582350d0e5c4488a8923052e53cc70a94110efa171c44c80bf02210146325820a8043002403186010042014432084f50ade002403184490caa180411e807f03fe00a404485f50b2605dc68d81cb09464bd4200967480a30024031858d01a6016a025c67f0c4d011e0038c3528422fb201ec0a902c600f40d884c121ed00f626690f2806b00d401bc0072411) (ReplayFast.packedGroup 6 0xac34e80d50c0205cc1fc819d0182160c02d419da34a24544918e150eee4fb435583cc82e74ff4065802b0212069c05f834d07a2011425e808e8057042409a814703921934082801507324ff4065826b00560c4406a4109820a00541a393fd019604241ea828701a904269fe80cb22d2023c1978108820b4ff40658335003602fc82e8871069a04140d381352cc625640478045028d041600d8105017d04268918108820b4ff40658335020a0422085c3ef0029042600c814681cf02142b7817309d1025e0858109060e039c04b419b866a005200ec01d015e04820c7c09d017d045681f9033022a413a0b9d71f0c6502be00e815507a603fa028c541006f04dc01a833500da032c01b812b00a20fb41969633076d014609b804500c6014401b81552b1e04aa028c137008a018c01b80cf00da1824057814b031e192c098840102e601440c2962d045a20740db91ce815f04dc067812f017e05942a384012a3e02ba004c00900c504e609b80f700921a8475c8eb70a7604e201bd3e3065a4edc8b48036831f02fc0a5816682e70924a80880f0ec6214209ccf0902723c3a01fc6ff007e1b6c18592a482e30aec03d416190265302094c133083a065a088c1c102a20852018c0312086416c08890368063058409480312061058682081152069057e082812c8153129c0544031898600c20aec4bf006105462f88030827312ec0184129896e00c2093c4b3006104562568030822312ac018410d895200c207ec4cd006103d62648030816718f405940ef816a076a075c40106c9038e2bd80e280ef01d403b40698af6178201fc069007d039e1398284801b193c00640e58262005c06e407d825e068cb228134803b007403e40cf80360052046c08d0061002e0058168807b00f42778030817b409c8108f3d2556408a04cc09923c9028e15a8392813b006c05e8153014604bc04e80d728a20cc4169880f01ca248c3858715022600642b781010c961f241d340c58e3a581205ec01b014604bc122953500e1028e04e801b0146054ca28880f222a0a5ca79957b036e03f409481648147193c9a493cb1039027600d921b01fd0256a9c8871062e044a049c031011a006c12281f7026e06340498ebb10263ada049c1ab1dee588c94f4083815a0f540b3971102c501fe07981030296037203ec0dd07a2040a03dc4ed00f600c203cca89074a044a035c0ff01ea04ea015c0bf0196059c04e8146802b00546f7802b031e044400a802101260f5c0358079012a19440f44079802a00ac0c781110042024c1eb823d098e03aa035c02b031e044400a802101260f5c0cd8c5910de445420e82030c7e05cc38581c309ea15bc65680290412039c0778ce503be049c21c81ed0166099a015c01508e600aa01cc63d1022245c4e4824b0f7618ac32e403180624ff408a860300624ff408a93df27fa00e2027c2bf0d5100e601887c7022900c64b5806b00fa06d401880a3029600e2018c06b00fa06d421f807f003600c401080cf12ee21bc491804f0c7e51d4031864b0f861c7405e80790cb24e5c10180830e16514c2b780b2817b01f403f806b272e54d4041406b80fa06d403f80310042033c4bb886f1246445409c952d052e53cca088e152af601e40db80fd0e3a1ddc99a80a2806302f403e81b5006259140674031817a0314051803119360542018c07d036a02f406280a307da10fc32596430f821f0c3bb871d00d61d8c887832d053600c2035c07d036a590c3e087770c12031403580a2818b01f430480c500c601f40a581b4818b01f40da83d100fe163449c8c8112860614103808280fb019c03e801900fa0544325810d05721e04062410d80fa033c1ea80c5ad1e028a03ec0cf02721a7405180c502a2103c672807d222a0f74437971700f1031609c864f018a1114b0a886f0e3a4454a7980fd143a131c04140c5819e04e434e80a30f1a10fc1e78555009d00e600c8150802f005c00d80390e5a1a740b2833b058900e600b8137081e074200bc25b018a005c199864f04d600e40b44017818a0f5c09b80e9198221bc031911512461954a79860d002d031600d828f02a502f64b580c4814725ac0ae4039807206441f68197014602443048067033600840478ca92c8620644908e15015f118c3dc40a380720644051808f00ce486c0cd40a39a06008201cc1972c8a103c04783d9011500ae0f28015817a005404993fd031e00ac0cf83d52c8a06cca46811105da04f2015d3fd031e057c08680bd087200ac1f097110d0e05cc49187c10f861ddc38e919b052600e40cd821b1b3d00ae00a93fd031e024c05e9645022100560af802b2996057c015843b01460054a378062814700aca9a815e805702f40af8235005605cc9fe819b05a604340c780352b96067c0578927125224ac497884910ae211c43c8443073e0e741cd8161014653fa057cd55015d058611387c4805702f427f80e127fa00ac0cd415f82be05ccb8880bc82bf057c05e812702c2507c0c7819b00b207420b0d3fd024e0d7c0c7415f824e02f404993fd031e591434e8111033e07ac22383dd0069053e0dc811c815b02b4065413d8036063c0cf809307aa04f40939117088104f600d819f031e024c1ea912302590436325810c825b0064031405381ee014c781411b816a031a086c019012903d6544815481b7))) (q (q (ReplayFast.packedGroup 6 0x8e03f8164803f007c0118005001a006c057803522d204dc00c8063088a21bc4918d55001700140b4800b008e080a024cd5502c500d609b80230032018c0028155003e003407f83c310b2203442a883f102202bc1a691f70e3a0704084805b03863cbc08e833b09220222011c01f001a04dc0678023015e00d407f8155025608dc1a681372cee55ec031881d008a598c0444035826e007c067800d002e04bc01180e5023e065c02281d700f2018a011c137003e033c00683eb004600d411b8017005602ec07f952d020e20744108049108e0cb4169815b0e3a1d1c38587b68093007c0068137019e0fac01a8017004602ec01584670ea2009c190811c806b04ac048902e80471cb419d8061039a015200fc06d004a00d4052801f026e1824011877300da00d420087af2c4e00dc0a081590f6a1c1407b842f00a6012464a8f0f009e1d0c78683b901d603d4785401f8c12100498987af2c4e05dc38580230ec604dc3de891f0fca09240c282330ab208b404f80ab256600c409f85a70916145c02581d7003e154a052c0350c12100498987af2c4e001400c865902ee1e4434c86e90b321c6a01ac4010c121ebc9899627014a01b40598005004a00dc00c81770a921d1c165855b0ade021c02480348167051401281770e8e15bc0158133025631f40cb40a58c12100498981d9009f1004027407f81fe04dc00680a52ae500369fe800d0346001406e813702420cd409e815f020500369fe81370242033c1478191001a011403f400d824204dc006886f0336111a006c28f001a0642048c1f7015e0f5c002812e80a302340a88216806b1fe4125402b8af600d42bb8015005601442b7806d00a500d62b7857b0aee00541a2802b00da0cec048402ba7fa00ac2bd85770ade020406080350af600542b9855b0c9e02ca060c0bb002900ae2bd8577002a15bc2b9872d01820cec03093fd027215ec2bb80150ade020401580cf031e00942b9929f2b2a3bdc06c964502390306449857b0aee00542b78081019e030400e8045002e018c0aa89a901fd03062bd863f0ade037c396833b0aad02ee0c88017011102ce0468cec812315ec01a80150ab6009402480f700a605243a181071e221c5404840a981c204ca050c133000a058a049c5f900d5017e087808880b7009401588f0808f1c2c004c23f0cb215bc0504005994200140239169001200d405d8025065e5c440484009a2d200240238081000a51d402f8015017600949d3805b14dd017e02380050036017c9cb811280bf00140048047010245a41f5813728ea018c21c80e910e6202c437892310e20f5c9cb80910312080c32591f50f861c4c38787770efa1de428988a511be19b48668e3921de1d14b3190ed069602a41e381b70211011ea9a80050d8600d4223887110de248ca3a80630c961f0c32c856f0e3a514c92f870b0165009e07882a9006500161cc8047004e03fc06791690d8602241698025046a053c08e824b0e2a203c40a929910c221043aa82f70d76017c3b4800506aa23e2013c009024200949d28815108203048b486c3011200941b18121002a035c26d80930e16009a060c025023a45a40c18088817f03fc0c689648013532c30480c328ea0024012801507da035c02881d50872092c4078811108a21c422387070111011e05d801519ba0faca3a8439047e08c432c8047081645b42b781c309ea06541de854e814b21bc4918d55025902661978152805700ac012408f868e02d416740659f963f1c07a8fc880bb0f843c68554809b04540269037021a410a026c15d024e40c2021c0cf068e010c0458db706c2050c9e080fa808715ec21b81250c521cb4a3c82ab0b360802008c0650022033c2bd834700360d8c1cc802500760cbc0458059032d00ee01282350d0e5c44223910f14de21c4408824904960b9c43081750eaa0d5445180b7201d0046067801b00ca0d8c01283810caa0d1cb888687002221c4b8b81970c2a0242008c57b046a124cb8883991022245c124824b0f721eec0c2803b01a20bbc1738763135a01347ec886103c605d43aa83550fae21f44518011008602dc02e90d1231e1b2408c817880b7016c223823510de124c88786b52e221c3c169814310c247d43aa868a80cb5a3c067405ba9aa0242015c18d0139009602d80bf019e016c05f802b02ce019408b805b017e00ac0b38065068e023c06280c10ae20264052802502320862052c4d10196073c10e80a502dd032e1ef8bde818b4ff4065806506ee0334a214065a7fa032c0329169011e074cb8b80c110de248c00c83a1018a051a032d3fd00b602fc0158167019604d4032832f07ba023a032d3fd026a03541a3805b017e00ac0b380cb088e21bc43891151246245c1f08ce52822469403281470e3a030415495ab0b06139202dd3fd020a032c0b080d507ae131c06086c3020a4ff4065816101aa0f5c26380c1068e04d4073805a82c3019c082c02b02ce4ff40658015020a04d4aa2828f10de003404741058056059c9fe80cb002a0cd4a3a8147088e47d443987771016041406a83d72bb605ca013c60502c2009a0b9c439002a3ee40db832b021305440468214820b4ff40658015066a00ac0b39475028e47d43bb83ed0c1211849fe80cb002a0cd4887405ba7fa032c0a38067081e0352015c109026a041400a93fd0196) (ReplayFast.packedGroup 6 0xd1c01382d3023a469448a911510c209741a8834f012d002e1a382a30065001e004801500ce15ec000834706ba1d2c3e4871d0006001c005812b2822249c40883d9024200949d2805d01fd002e004801500ce002c003857b06ba1f2400183470e961cb41ec87c900060004008807c8017002400a857b06ba1f2400180070f1a0fac1a3874b0e3a504449389170f721d8c2fc87ac800f002400a857b06ba019c3e483470e961c74002800300021cb4003814d0c96002400a857b068e1d2c38e87c3125e21e40009717032d001ea08892d125e248c4118879000e1a1c01240078012005407d808119ca25dc0218100800b00040958121027606fcaa04003800a08f40048003002a15ec00083470016001c1fb842d001a10f4007874b0e521c9415b817a801f002400a8347093615ec39994c72a8601d4017871b01de0b3427d870501362bc408c8666801b002400a857b068e049439680610059001e00f800b010200140048001002a0074003800d026204cc09483a500d20a7c0a6400d8d3a131c0b1400b800a002400180150af6007c32080ed2366233400e8ddd0016003c009800d000e0482009c64109ea112a007c19301c500360008009002a0d1c04281b103de0194197809902d2022c4d48196801715ec1a380b5011e52846e387a522ce05c2002c01f004a0014006800f000e0d8c005400f803e009400680052c8a002a006c0010242068c0be80dc80170004004801500160554095958f010a04ea005c4f50002009400480150af60d1c00583d502621a1c01d832f0c2a016432a81a48017523432e81b2800b009400081a7001200541a38081010602b4b228939036611140388187031602a443783f700ae0b04804400380120054002857109fe007c0008347001606c40f7835d03761c2c38c80031fa63f5405b88a911ca1f3c07e812702ba3b047e880771f9d002e0048085002900160008009002a002c0068131000a36dc2e18168801b002c00f808107aa000400480150d3a170c094400b800204ac11b801f010205540de8009002a0d1c2bd85c306ba02243a781bb0d260b4c38e81770bb2007407f86b114661ddc09d85f90015001e000812b0c9e05540de80ff00d619f40f08777054e0092002d1a502c500060098001001a00240854001801e00341b18009002a15ec3b980170f3200040029055209e1abc47d4005800a003c2fc80170f3200040038019001e005c3d29027001a002400a8def000a1b0c0414019801e005c3d2800d0ee618142fc8009002a15ec0029169068e03f40938019059a026c00d84a5264e1b0ca26401b801200541a3800f002e1e9416386050af6013436191848033459c0268ecd0b46028a00bc009002a15ec1a380410ea20034002916907ee550c361871a8027002400a800f068e031c1108c64801f003c1fb800c801f003400480150af600148b4800f22ce01ecac1861c801f002400a800d001e001412d9169068e03bc16680b10136004c00c80170246196400d83d5034a05a40a88361070e028499395e4803700148b48191000e1b340794017801a002400a857b000a055409d8d55074a249c08e88cd002d004e00c8009002a00340078005068e0b1c16680b1050645a400980f3027606940459573065e0b4c0cc886f024643047b4803f2889004e0048015001a003c0028347059a02c404380ef22d2004c0aa816901ba054486540138c961e046aa82b9125204844058110801f0d1c888400d8032002400a834702360034004801527fa15ec0028347001e004c00f801d003608e200fc00900ce005200dd027204603f40ae81271d92407c81080a702ae1b9432c928b0915004e20083cf001e002400a800527fa15ec8b483470246336c63287290172109c039816b08124c244d080cd220e017a007c00d001200542bd8005001e10040918c650cb2206c009804d2bca122a00bc0390049003e0048015000a15ec9fe80670246319400e881b017900360048015000a15ec8b483470d1e003442186c9024631942ba800e801b002400a8347023610043478009002a15ec1a3800d0f4a071c632800f90360132006c009002a0014347857b047e0d1c014800d0246336c6328659084e02e4930816b08124c2450781812506441c07c400d806201bc01e400b8af607f41ae4009a7fa0024005921b0049002e0078009026e008431f800d07ae25dc4388873122e202c00583eb07b2018c32582b90eee005c9f2832a802f01440848185036e05fc883400b8012003c09b8021001a25dc437892307ae005c11e800b01ca3554031804509d204a2005c009001e04dc00c8063029604dc010800d12ee21bc49183d700164e5c024400baa6a002a007c009003604dc00780250042003400b812f000a008a007c09d001a00dc04a84468013006c004812b005600d4006801f0c9e04dc07f80470bd61e9430285f9012602340d08063100e24540df8109001e1ee2023c13701fe00240958035001a011c012802b0c9e036c025806300d633941f5881d1046245c4968f450f71012e32a80d3053e19bc03d4047a1b2087a01ac009025604dc01b860900da009401a80892a5a137c40e8317023900d6015804506764bec03190110e160714aec4009806a01b4012800502aa04dc00c80631aaa249c40889170f761c2c0048204806b0014006801900d5)) (q (ReplayFast.packedGroup 3 0x1c00240018c060002003c7c70001001633c8000800715dc000c009002a000c1c080050012005403380070e1600040b68190800300040029263000d000600280070e1629bc0008005000e1c2c0fd8965004a0f5c00185450131000600280070e1629bc000829724be2072000c001065e065a001c005087e000a002d3fd0006001c3858009002a019c002802500164ff405f812080170d5c1f580070e1600040058409085204ac19487ba8017001401280070e1625940c28773078100162a28009002a019c0648121000204ac1f5800707b204ec0df8467000a002c044871f0e420004095800901fe08dc1f58007002a) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43139 : (runProg 6 (evenMask 217) (s43139,get4 s43139 0) p43139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [12] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [12] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h22 h31 h46 h56 h62 h63 h64 h80 h84 h103 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s43139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,(R (R Z7419 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z574,Z4231,Z574,Z574⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5592,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u124 Z2278 124),(R Z6445 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u65 Z128 65),Z3635,Z7491,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4602,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,(R Z6008 u116 116),Z1754,Z1754⟩,⟨(R u49 Z2492 49),(R Z6600 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z303,Z3848,Z303,Z303⟩,⟨Z1152,Z4909,Z1152,Z1152⟩,⟨Z1927,Z6160,Z1927,Z1927⟩,⟨(R u49 Z2693 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4065,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1342,Z5129,Z1342,Z1342⟩,⟨(R u120 Z2070 120),(R (R Z6312 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u63 Z3018 63),(R (R Z7193 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3464,(R (R Z7435 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z600,Z4401,Z600,Z600⟩,⟨(R u93 Z1496 93),Z5663,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),Z6480,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z176,Z3677,(R Z7516 u116 116),Z176⟩,⟨Z962,Z4751,Z962,Z962⟩,⟨(R u103 Z1808 103),Z6054,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2515 113),Z6648,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,⟨Z1195,Z4968,Z1195,Z1195⟩,⟨Z1968,Z6200,Z1968,Z1968⟩,⟨(R u63 Z2805 63),Z6950,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z496,Z4086,Z496,Z496⟩,⟨Z1368,Z5225,Z1368,Z1368⟩,⟨(R u106 Z2176 106),(R (R Z6336 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u124 Z3091 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,(R (R Z7454 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4452,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1627 u16 16) u30 30) u31 31),(R (R Z5894 u16 16) u80 80),(R (R (R Z1627 u16 16) u30 30) u31 31),(R (R (R Z1627 u16 16) u30 30) u31 31)⟩,⟨(R u109 Z2364 109),Z6524,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z7567,(R u65 Z221 65)⟩,⟨(R u84 Z1029 84),Z4779,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1831,Z6088,Z1831,Z1831⟩,⟨(R u113 Z2554 113),(R Z6778 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z360,Z3976,Z360,Z360⟩,⟨(R u120 Z1237 120),Z5002,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u103 Z2015 103),Z6240,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 Z2881 120),(R (R Z7073 u16 16) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z522,Z4142,Z522,Z522⟩,⟨Z1406,Z5262,Z1406,Z1406⟩,⟨Z2197,Z6364,Z2197,Z2197⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7317,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R (R Z7471 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R (R Z747 u16 16) u31 31),Z4530,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5972 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6562,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u22 Z267 22),Z3795,(R (R Z7677 u64 64) u116 116),(R u22 Z267 22)⟩,⟨(R u22 Z1099 22),Z4840,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1857,Z6124,Z1857,Z1857⟩,⟨(R u49 Z2591 49),(R Z6823 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z392,Z4008,Z392,Z392⟩,⟨Z1304,Z5067,Z1304,Z1304⟩,⟨Z2045,Z6276,Z2045,Z2045⟩,⟨Z2942,Z7093,Z2942,Z2942⟩⟩,⟨⟨Z551,Z4172,Z551,Z551⟩,⟨(R u124 Z1443 124),Z5523,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2237,Z6414,Z2237,Z2237⟩,⟨Z3328,(R (R Z7403 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3433,(R (R Z7423 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z581,Z4370,Z581,Z581⟩,⟨(R u93 Z1484 93),Z5602,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6456,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩⟩,⟨⟨Z148,Z3642,Z7498,Z148⟩,⟨(R Z907 u20 20),Z4674,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u106 Z1758 106),Z6020,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2500 49),(R Z6608 u116 116),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z314,Z3854,Z314,Z314⟩,⟨Z1161,Z4915,Z1161,Z1161⟩,⟨Z1943,(R (R Z6173 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2731,(R (R Z6937 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z465,Z4071,Z465,Z465⟩,⟨Z1352,Z5139,Z1352,Z1352⟩,⟨Z2083,(R (R Z6317 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u124 Z3033 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R (R Z7439 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z612 u80 80),Z4422,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),Z5675,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),Z6488,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z180,Z3694,Z7524,Z180⟩,⟨(R u84 Z971 84),Z4757,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1819,Z6062,Z1819,Z1819⟩,⟨(R u113 Z2521 113),(R Z6664 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3883,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1199,Z4974,Z1199,Z1199⟩,⟨Z1972,Z6208,Z1972,Z1972⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6955,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u106 Z500 106),Z4102,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1376,Z5235,Z1376,Z1376⟩,⟨(R u106 Z2180 106),(R (R Z6342 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R Z7300 u16 16) u80 80),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R (R Z7459 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z4478,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z5926,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u45 Z2386 45),Z6538,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R Z7629 u64 64),(R u65 Z233 65)⟩,⟨(R (R u84 Z1038 84) u116 116),Z4816,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1835,Z6096,Z1835,Z1835⟩,⟨(R u113 Z2558 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z369,Z3982,Z369,Z369⟩,⟨(R u120 Z1247 120),Z5012,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u103 Z2021 103),Z6248,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 (R Z2888 u116 116) 120),(R (R Z7077 u16 16) u80 80),(R u120 (R Z2888 u116 116) 120),(R u120 (R Z2888 u116 116) 120)⟩⟩,⟨⟨Z531,Z4148,Z531,Z531⟩,⟨Z1410,Z5272,Z1410,Z1410⟩,⟨Z2209,Z6376,Z2209,Z2209⟩,⟨(R u124 (R u120 Z3308 120) 124),Z7336,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R (R (R Z7475 u16 16) u80 80) u116 116),(R u1 Z100 1)⟩,⟨(R Z772 u80 80),Z4535,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5980,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2469,Z6570,Z2469,Z2469⟩⟩,⟨⟨Z284,Z3818,(R Z7696 u64 64),Z284⟩,⟨(R u22 Z1107 22),Z4850,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R Z1867 u116 116),Z6134,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2615 113),Z6848,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z402,Z4015,Z402,Z402⟩,⟨Z1311,Z5104,Z1311,Z1311⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z6293 u16 16) u80 80),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R (R Z2970 u42 42) u60 60),Z7107,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z557,Z4207,Z557,Z557⟩,⟨(R u84 Z1447 84),Z5533,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2241,Z6422,Z2241,Z2241⟩,⟨Z3351,(R (R Z7407 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R (R Z7427 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z588 u16 16),Z4381,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1488 93),Z5612,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),Z6464,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3649,Z7503,(R Z164 u20 20)⟩,⟨(R Z934 u86 86),Z4737,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1788 u39 39),Z6036,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2507 113),Z6620,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3866,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1172 u31 31),Z4925,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z1951,Z6182,Z1951,Z1951⟩,⟨(R u62 Z2751 62),(R (R Z6941 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z480,Z4077,Z480,Z480⟩,⟨Z1356,Z5151,Z1356,Z1356⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6322 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z3051 u127 127),Z7202,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R (R Z7444 u16 16) u80 80),Z35⟩,⟨(R Z616 u80 80),Z4431,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1580 93),Z5712,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2325 109),Z6498,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3718,Z7536,(R u84 Z184 84)⟩,⟨(R u84 Z1016 84),Z4763,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1823,Z6070,Z1823,Z1823⟩,⟨(R u49 Z2525 49),Z6692,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3895,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u22 Z1204 22),Z4982,(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z1976,Z6218,Z1976,Z1976⟩,⟨(R u103 Z2832 103),Z7042,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u106 Z504 106),Z4122,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1383 u31 31),Z5241,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u106 Z2184 106),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u124 (R Z3104 u116 116) 124),Z7307,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R (R Z7463 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z718 u80 80),Z4514,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1654,Z5954,Z1654,Z1654⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6544,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u22 Z255 22),Z3765,Z7644,(R u22 Z255 22)⟩,⟨Z1042,Z4826,Z1042,Z1042⟩,⟨Z1840,Z6108,Z1840,Z1840⟩,⟨(R u49 Z2577 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3996,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1261 29),Z5024,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2025 103),Z6258,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 (R Z2892 u116 116) 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u120 (R Z2892 u116 116) 120),(R u120 (R Z2892 u116 116) 120)⟩⟩,⟨⟨Z542,Z4154,Z542,Z542⟩,⟨Z1414,Z5509,Z1414,Z1414⟩,⟨Z2217,Z6388,Z2217,Z2217⟩,⟨Z3319,(R Z7369 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R (R Z7479 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z830,Z4566,Z830,Z830⟩,⟨Z1735,Z5990,Z1735,Z1735⟩,⟨Z2478,(R Z6578 u116 116),Z2478,Z2478⟩⟩,⟨⟨(R Z294 u86 86),Z3823,Z7739,(R Z294 u86 86)⟩,⟨(R (R u22 Z1116 22) u30 30),Z4862,(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z1871,Z6142,Z1871,Z1871⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6857 u116 116),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z406,Z4027,Z406,Z406⟩,⟨Z1321,Z5110,Z1321,Z1321⟩,⟨(R u103 Z2060 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u124 Z2987 124),(R Z7169 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z562,Z4213,Z562,Z562⟩,⟨Z1451,Z5545,Z1451,Z1451⟩,⟨Z2251,(R Z6428 u116 116),Z2251,Z2251⟩,⟨Z3382,(R (R Z7411 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R (R Z7431 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z593,Z4387,Z593,Z593⟩,⟨(R u93 Z1492 93),Z5653,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),(R Z6470 u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z172,Z3665,(R Z7511 u64 64),Z172⟩,⟨(R Z957 u20 20),Z4741,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1798 103),Z6046,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2511 113),(R Z6632 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3875,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1186,Z4931,Z1186,Z1186⟩,⟨Z1963,Z6192,Z1963,Z1963⟩,⟨(R u120 Z2772 120),Z6946,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u106 Z489 106),Z4082,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1360,Z5178,Z1360,Z1360⟩,⟨(R u106 Z2164 106),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u124 Z3084 124),Z7208,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R (R Z7448 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4446,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1591 93),Z5755,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2357 109),(R Z6509 u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z189,Z3733,(R Z7551 u64 64),Z189⟩,⟨(R u84 Z1021 84),Z4773,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1827,(R Z6078 u116 116),Z1827,Z1827⟩,⟨(R u49 Z2530 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z354,Z3954,Z354,Z354⟩,⟨(R u84 Z1233 84),Z4992,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u103 Z2009 103),(R (R Z6233 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 Z2874 120),(R (R Z7069 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z513,Z4135,Z513,Z513⟩,⟨Z1401,Z5249,Z1401,Z1401⟩,⟨(R u106 Z2188 106),Z6356,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),Z7311,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z722,Z4518,Z722,Z722⟩,⟨(R Z1658 u80 80),Z5962,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6554,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z262,Z3773,Z7669,Z262⟩,⟨(R u93 Z1083 93),Z4832,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,Z6116,Z1849,Z1849⟩,⟨(R u49 Z2587 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z382,Z4000,Z382,Z382⟩,⟨(R u93 Z1286 93),Z5061,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2029 103),Z6266,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2921 113),Z7086,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z546,Z4167,Z546,Z546⟩,⟨(R (R Z1437 u20 20) u60 60),Z5515,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2225,Z6404,Z2225,Z2225⟩,⟨Z3324,(R (R Z7399 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4572,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,Z5998,Z1750,Z1750⟩,⟨(R Z2486 u80 80),Z6588,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z298 u86 86),Z3842,Z7769,(R Z298 u86 86)⟩,⟨(R (R u22 Z1121 22) u30 30),Z4889,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R u109 Z1906 109),Z6152,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6903,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4050,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1328 u30 30),Z5121,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u103 Z2065 103),(R (R Z6305 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u63 Z3011 63),(R (R Z7189 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z567,Z4218,Z567,Z567⟩,⟨(R u124 Z1455 124),Z5572,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6438,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3393,(R (R Z7415 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,(R (R Z7420 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z575,Z4234,Z575,Z575⟩,⟨(R u29 Z1477 29),Z5593,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 (R u106 Z2280 106) 124),(R Z6448 u64 64),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩⟩,⟨⟨(R u65 Z129 65),Z3637,Z7492,(R u65 Z129 65)⟩,⟨Z883,Z4603,Z883,Z883⟩,⟨(R u106 Z1755 106),Z6012,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2493 49),Z6602,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z305,Z3850,Z305,Z305⟩,⟨Z1154,Z4910,Z1154,Z1154⟩,⟨Z1936,Z6162,Z1936,Z1936⟩,⟨(R u113 Z2708 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z4067,Z455,Z455⟩,⟨Z1347,Z5132,Z1347,Z1347⟩,⟨(R u120 Z2072 120),(R (R Z6313 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3023 u60 60),(R (R Z7194 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,(R (R Z7436 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z606,Z4402,Z606,Z606⟩,⟨(R u93 Z1497 93),Z5666,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z6482,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3689,Z7518,(R u84 Z177 84)⟩,⟨(R u84 Z967 84),Z4754,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1809 103),Z6056,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2516 113),(R Z6656 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3880,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1196,Z4969,Z1196,Z1196⟩,⟨Z1969,Z6202,Z1969,Z1969⟩,⟨(R (R Z2810 u39 39) u56 56),Z6952,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z497,Z4087,Z497,Z497⟩,⟨Z1369,Z5226,Z1369,Z1369⟩,⟨(R u106 Z2177 106),(R (R Z6338 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 Z3094 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,(R (R (R Z7455 u16 16) u80 80) u116 116),(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4470,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1628 u30 30) u31 31) u64 64),Z5898,(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R (R Z1628 u30 30) u31 31) u64 64)⟩,⟨Z2382,Z6528,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z226 65),Z3758,Z7571,(R u65 Z226 65)⟩,⟨(R u84 Z1032 84),Z4813,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1832,Z6090,Z1832,Z1832⟩,⟨(R u113 Z2555 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z363,Z3978,Z363,Z363⟩,⟨(R u84 Z1244 84),Z5003,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2016 103),Z6242,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2882 120),(R (R Z7074 u16 16) u80 80),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z524,Z4143,Z524,Z524⟩,⟨Z1407,Z5263,Z1407,Z1407⟩,⟨Z2198,Z6366,Z2198,Z2198⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7318,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R (R Z7472 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R (R Z748 u16 16) u31 31),Z4531,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5974,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6564,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z275,Z3797,(R Z7684 u64 64),Z275⟩,⟨(R u22 Z1101 22),Z4843,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1859,Z6128,Z1859,Z1859⟩,⟨(R u113 Z2612 113),Z6840,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z395,Z4011,Z395,Z395⟩,⟨Z1307,Z5068,Z1307,Z1307⟩,⟨Z2048,Z6280,Z2048,Z2048⟩,⟨Z2946,(R Z7094 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z554,Z4198,Z554,Z554⟩,⟨(R u84 Z1444 84),Z5526,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2238,Z6416,Z2238,Z2238⟩,⟨Z3333,(R (R Z7404 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3434,(R (R Z7424 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z585,Z4377,Z585,Z585⟩,⟨(R u93 Z1485 93),Z5603,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2285 124),Z6458,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z152,Z3644,Z7499,Z152⟩,⟨(R u84 Z923 84),Z4675,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1761,Z6024,Z1761,Z1761⟩,⟨(R u49 Z2502 49),Z6612,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z317,Z3855,Z317,Z317⟩,⟨Z1167,Z4916,Z1167,Z1167⟩,⟨(R Z1945 u46 46),(R (R Z6176 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2734,(R (R Z6938 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z470,Z4073,Z470,Z470⟩,⟨Z1353,Z5142,Z1353,Z1353⟩,⟨(R Z2107 u42 42),(R (R Z6318 u16 16) u80 80),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u124 Z3034 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R (R Z7441 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z613 u80 80),Z4425,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1529 93),Z5693,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),(R Z6489 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3696,(R Z7525 u116 116),(R u84 Z181 84)⟩,⟨Z979,Z4758,Z979,Z979⟩,⟨Z1820,Z6064,Z1820,Z1820⟩,⟨Z2522,(R Z6668 u116 116),Z2522,Z2522⟩⟩,⟨⟨(R u103 Z342 103),Z3884,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1200,Z4979,Z1200,Z1200⟩,⟨Z1973,(R Z6210 u116 116),Z1973,Z1973⟩,⟨(R u120 Z2820 120),Z6956,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u106 Z501 106),Z4103,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1380,Z5236,Z1380,Z1380⟩,⟨(R u106 Z2181 106),(R (R Z6344 u16 16) u80 80),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u124 Z3101 124),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4494,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1637,(R Z5930 u116 116),Z1637,Z1637⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6540,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z244,Z3762,Z7636,Z244⟩,⟨(R (R u84 Z1039 84) u116 116),Z4817,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1836,Z6102,Z1836,Z1836⟩,⟨(R Z2574 u116 116),(R (R Z6783 u16 16) u80 80),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z372,Z3983,Z372,Z372⟩,⟨Z1254,Z5015,Z1254,Z1254⟩,⟨(R u103 Z2022 103),Z6252,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 (R Z2889 u116 116) 120),(R (R Z7078 u16 16) u80 80),(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩⟩,⟨⟨Z536,Z4150,Z536,Z536⟩,⟨Z1411,Z5279,Z1411,Z1411⟩,⟨Z2210,(R Z6378 u116 116),Z2210,Z2210⟩,⟨(R u120 Z3310 120),(R Z7337 u116 116),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,(R (R (R Z7476 u16 16) u80 80) u116 116),(R u1 Z101 1)⟩,⟨(R Z773 u80 80),Z4536,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5984,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2472,Z6572,Z2472,Z2472⟩⟩,⟨⟨Z286,Z3820,(R Z7704 u64 64),Z286⟩,⟨(R u22 Z1108 22),Z4853,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z1868 u116 116),Z6136,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2616 113),Z6849,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4016,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1315,Z5105,Z1315,Z1315⟩,⟨(R u103 Z2057 103),(R (R Z6294 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 (R u106 Z2975 106) 124),Z7111,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z559,Z4210,Z559,Z559⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5536,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2242,Z6424,Z2242,Z2242⟩,⟨Z3352,(R (R Z7408 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R (R (R Z7428 u16 16) u80 80) u116 116),(R u65 Z19 65)⟩,⟨Z589,Z4382,Z589,Z589⟩,⟨(R u93 Z1489 93),Z5619,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),Z6465,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3651,Z7505,(R Z165 u20 20)⟩,⟨Z936,Z4738,Z936,Z936⟩,⟨Z1789,Z6038,Z1789,Z1789⟩,⟨(R u113 Z2508 113),Z6624,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3868,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1174 u31 31),Z4926,(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨Z1957,Z6184,Z1957,Z1957⟩,⟨(R u62 (R u22 Z2752 22) 62),(R (R Z6943 u16 16) u80 80),(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨(R Z483 u42 42),Z4078,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1357,Z5152,Z1357,Z1357⟩,⟨(R u109 Z2121 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3079 124),Z7203,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R (R Z7445 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z617 u80 80),Z4434,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1581 93),Z5719,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2326 109),Z6500,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z185,Z3719,(R Z7546 u116 116),Z185⟩,⟨(R u84 Z1017 84),Z4770,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1824,Z6072,Z1824,Z1824⟩,⟨(R u49 Z2526 49),Z6696,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3923,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1209,Z4985,Z1209,Z1209⟩,⟨(R u103 Z2004 103),Z6220,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2868 120),(R (R Z7053 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u106 Z505 106),Z4123,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1386 u31 31),Z5242,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u106 Z2185 106),Z6350,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7308,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R (R Z7464 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z719 u80 80),Z4515,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1655 u80 80),Z5956,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2412 109),(R Z6546 u116 116),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z256,Z3767,(R Z7646 u116 116),Z256⟩,⟨(R u29 (R u22 Z1044 22) 29),Z4827,(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨Z1845,(R (R Z6110 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u49 Z2578 49),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3997,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1267 29),Z5042,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2026 103),Z6260,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u49 Z2895 49),Z7082,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z543,Z4155,Z543,Z543⟩,⟨Z1416,Z5510,Z1416,Z1416⟩,⟨Z2220,Z6392,Z2220,Z2220⟩,⟨Z3320,(R Z7376 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R (R Z7481 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4567,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1736 u42 42),Z5992,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2483 u80 80),(R Z6580 u116 116),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z295,Z3824,Z7741,Z295⟩,⟨(R (R u22 Z1117 22) u30 30),Z4863,(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨(R Z1894 u39 39),Z6144,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6863 u116 116),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4030,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,Z5116,Z1322,Z1322⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z6301 u16 16) u80 80),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u124 (R u106 Z2988 106) 124),(R (R Z7173 u16 16) u80 80),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z563,Z4214,Z563,Z563⟩,⟨(R u124 Z1452 124),Z5546,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2260,Z6432,Z2260,Z2260⟩,⟨Z3384,(R (R Z7412 u16 16) u80 80),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R (R Z7432 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z594,Z4397,Z594,Z594⟩,⟨(R u93 Z1493 93),Z5654,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),(R Z6472 u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3668,Z7512,(R u84 Z173 84)⟩,⟨(R Z958 u20 20),Z4742,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1799,Z6048,Z1799,Z1799⟩,⟨(R u113 Z2512 113),Z6636,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z331,Z3876,Z331,Z331⟩,⟨Z1190,Z4932,Z1190,Z1190⟩,⟨Z1965,Z6194,Z1965,Z1965⟩,⟨(R (R Z2785 u86 86) u126 126),Z6947,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z491,Z4083,Z491,Z491⟩,⟨Z1362,Z5222,Z1362,Z1362⟩,⟨(R u106 Z2170 106),(R (R Z6330 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u124 Z3085 124),Z7240,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R (R Z7451 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4447,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1593 93),Z5756,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2359 109),(R Z6512 u116 116),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z194,Z3735,(R Z7554 u116 116),Z194⟩,⟨(R u84 Z1023 84),Z4774,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1828,(R Z6080 u116 116),Z1828,Z1828⟩,⟨(R u49 Z2531 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z356,Z3973,Z356,Z356⟩,⟨(R u120 (R u84 Z1234 84) 120),Z4993,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R u103 Z2010 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2875 120),(R (R Z7070 u16 16) u80 80),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z517,Z4137,Z517,Z517⟩,⟨Z1402,Z5253,Z1402,Z1402⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),Z7313,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3581,(R (R (R Z7468 u16 16) u80 80) u116 116),Z87⟩,⟨Z724,Z4519,Z724,Z724⟩,⟨Z1659,Z5964,Z1659,Z1659⟩,⟨Z2435,Z6556,Z2435,Z2435⟩⟩,⟨⟨(R u22 Z263 22),Z3774,Z7670,(R u22 Z263 22)⟩,⟨(R Z1091 u86 86),Z4833,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1851,Z6118,Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z6809,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z383,Z4003,Z383,Z383⟩,⟨(R u93 Z1287 93),Z5062,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z6268,Z2030,Z2030⟩,⟨(R u113 Z2928 113),Z7088,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z547,Z4169,Z547,Z547⟩,⟨Z1440,Z5516,Z1440,Z1440⟩,⟨Z2230,Z6408,Z2230,Z2230⟩,⟨Z3325,(R (R Z7400 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R (R Z7486 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4597,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,Z6000,Z1751,Z1751⟩,⟨(R Z2487 u80 80),Z6590,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z299 u86 86),Z3843,(R Z7770 u116 116),(R Z299 u86 86)⟩,⟨Z1148,Z4904,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6154,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z6917 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4051,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1329 u30 30),Z5122,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z6308 u16 16) u80 80),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u63 Z3012 63),(R (R Z7190 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z568,Z4219,Z568,Z568⟩,⟨(R u84 Z1456 84),Z5587,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u106 Z2272 106),Z6440,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3395,(R (R Z7416 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,(R (R Z7421 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z579,Z4235,Z579,Z579⟩,⟨(R u29 Z1478 29),Z5598,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6452,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩⟩,⟨⟨(R u65 Z130 65),Z3639,Z7494,(R u65 Z130 65)⟩,⟨(R u22 Z900 22),Z4604,(R u22 Z900 22),(R u22 Z900 22)⟩,⟨(R u106 Z1756 106),Z6014,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2496 49),Z6604,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z306,Z3852,Z306,Z306⟩,⟨Z1155,Z4911,Z1155,Z1155⟩,⟨Z1937,Z6164,Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z4069,Z459,Z459⟩,⟨Z1348,Z5133,Z1348,Z1348⟩,⟨(R u120 Z2073 120),(R (R Z6314 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 Z3028 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,(R (R Z7437 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z607,Z4403,Z607,Z607⟩,⟨(R u93 Z1498 93),Z5667,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z6484,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z178,Z3690,Z7520,Z178⟩,⟨(R u84 Z968 84),Z4755,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1815,Z6058,Z1815,Z1815⟩,⟨(R u113 Z2517 113),(R Z6658 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3881,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1197,Z4970,Z1197,Z1197⟩,⟨Z1970,Z6204,Z1970,Z1970⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6953 u116 116),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u106 Z498 106),Z4097,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1370,Z5229,Z1370,Z1370⟩,⟨(R u106 Z2178 106),(R (R Z6340 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u124 Z3097 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,(R (R Z7456 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z671,Z4471,Z671,Z671⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z5906,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u45 Z2383 45),Z6534,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R Z7577 u64 64),(R u65 Z227 65)⟩,⟨(R u84 Z1036 84),Z4814,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1833,Z6092,Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z365,Z3979,Z365,Z365⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5006,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u103 Z2019 103),Z6244,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2886 120),(R (R Z7075 u16 16) u80 80),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z525,Z4146,Z525,Z525⟩,⟨Z1408,Z5268,Z1408,Z1408⟩,⟨Z2199,Z6368,Z2199,Z2199⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),Z7323,(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z767,Z4532,Z767,Z767⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5976,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2466,(R Z6568 u64 64),Z2466,Z2466⟩⟩,⟨⟨Z277,Z3799,(R Z7687 u64 64),Z277⟩,⟨(R u22 Z1102 22),Z4844,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1862,Z6130,Z1862,Z1862⟩,⟨(R u113 Z2613 113),Z6841,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z398,Z4012,Z398,Z398⟩,⟨Z1309,Z5102,Z1309,Z1309⟩,⟨(R (R Z2051 u39 39) u56 56),Z6284,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u62 Z2953 62),Z7100,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z555,Z4202,Z555,Z555⟩,⟨Z1445,Z5527,Z1445,Z1445⟩,⟨Z2239,Z6418,Z2239,Z2239⟩,⟨Z3337,(R (R (R Z7405 u16 16) u80 80) u116 116),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R (R Z7425 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R Z586 u16 16),Z4378,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1486 93),Z5608,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2287 124),Z6460,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z159,Z3645,(R Z7500 u64 64),Z159⟩,⟨(R u84 Z924 84),Z4733,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u49 Z2505 49),Z6614,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z321,Z3857,Z321,Z321⟩,⟨(R Z1169 u31 31),Z4923,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R Z1948 u46 46),Z6178,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2742 62),(R (R Z6939 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z471,Z4074,Z471,Z471⟩,⟨Z1354,Z5143,Z1354,Z1354⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6320 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u124 Z3035 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R (R Z7442 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z614 u80 80),Z4426,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1532 93),Z5708,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2323 109),Z6494,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z182,Z3703,Z7532,Z182⟩,⟨Z980,Z4759,Z980,Z980⟩,⟨Z1821,Z6066,Z1821,Z1821⟩,⟨(R u49 Z2523 49),Z6676,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z343,Z3885,Z343,Z343⟩,⟨Z1201,Z4980,Z1201,Z1201⟩,⟨Z1974,(R Z6212 u116 116),Z1974,Z1974⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6957,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z502,Z4104,Z502,Z502⟩,⟨(R Z1381 u31 31),Z5237,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u106 Z2182 106),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7305 u16 16) u80 80),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3561,(R (R Z7461 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z714,Z4495,Z714,Z714⟩,⟨Z1650,Z5938,Z1650,Z1650⟩,⟨(R u45 Z2395 45),Z6541,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z247,Z3763,(R Z7637 u116 116),Z247⟩,⟨(R (R u84 Z1040 84) u116 116),Z4820,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1837,Z6104,Z1837,Z1837⟩,⟨Z2575,(R (R Z6784 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z374 u16 16),Z3993,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u29 Z1255 29),Z5016,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2023 103),Z6254,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 Z2890 120),(R (R Z7079 u16 16) u80 80),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z539,Z4151,Z539,Z539⟩,⟨Z1412,Z5280,Z1412,Z1412⟩,⟨Z2211,(R Z6380 u116 116),Z2211,Z2211⟩,⟨Z3317,Z7353,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R (R (R Z7477 u16 16) u80 80) u116 116),(R u1 Z102 1)⟩,⟨(R Z774 u80 80),Z4554,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨Z2473,Z6574,Z2473,Z2473⟩⟩,⟨⟨Z288,Z3821,(R Z7706 u116 116),Z288⟩,⟨(R u22 Z1111 22),Z4854,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R Z1869 u116 116),Z6138,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2617 113),(R Z6850 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4025,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1316,Z5106,Z1316,Z1316⟩,⟨(R u103 Z2058 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u124 Z2976 124),(R Z7117 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z560,Z4211,Z560,Z560⟩,⟨(R u124 Z1449 124),Z5537,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2247,(R Z6425 u116 116),Z2247,Z2247⟩,⟨Z3357,(R (R Z7409 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,(R (R Z7429 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z590 u16 16),Z4385,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1490 93),Z5620,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2310 45),Z6466,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3656,(R Z7506 u116 116),(R Z166 u20 20)⟩,⟨Z953,Z4739,Z953,Z953⟩,⟨(R u103 Z1796 103),(R (R Z6042 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2509 113),(R Z6625 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z328,Z3873,Z328,Z328⟩,⟨Z1180,Z4927,Z1180,Z1180⟩,⟨Z1961,Z6188,Z1961,Z1961⟩,⟨(R u62 (R u22 Z2754 22) 62),(R (R Z6944 u16 16) u80 80),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨Z486,Z4079,Z486,Z486⟩,⟨Z1358,Z5159,Z1358,Z1358⟩,⟨(R u109 Z2122 109),(R (R (R Z6325 u16 16) u80 80) u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3081 124),Z7204,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R (R Z7446 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4435,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1582 93),Z5720,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2328 109),Z6504,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3722,Z7548,(R u84 Z186 84)⟩,⟨(R u84 Z1018 84),Z4771,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1825,Z6074,Z1825,Z1825⟩,⟨(R u49 Z2527 49),Z6704,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z347,Z3935,Z347,Z347⟩,⟨(R u22 Z1215 22),Z4986,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u103 Z2007 103),Z6224,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2869 120),Z7054,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z506,Z4124,Z506,Z506⟩,⟨Z1394,Z5247,Z1394,Z1394⟩,⟨(R u106 Z2186 106),Z6352,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7309,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R (R Z7465 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z720 u80 80),Z4516,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1656 u80 80),Z5958,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6548 u116 116),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u22 Z259 22),Z3769,(R Z7651 u64 64),(R u22 Z259 22)⟩,⟨(R u29 Z1057 29),Z4828,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1846,(R (R Z6112 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u49 Z2579 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3998,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1278,Z5059,Z1278,Z1278⟩,⟨(R u103 Z2027 103),Z6262,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u49 Z2902 49),Z7084,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z544,Z4156,Z544,Z544⟩,⟨Z1419,Z5511,Z1419,Z1419⟩,⟨Z2223,Z6396,Z2223,Z2223⟩,⟨Z3321,(R (R Z7387 u64 64) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4568,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1737 u42 42),Z5994,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2484 u80 80),Z6584,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z296 u86 86),Z3825,(R Z7742 u116 116),(R Z296 u86 86)⟩,⟨(R (R u22 Z1119 22) u30 30),Z4870,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6146 u116 116),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6886 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4031,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1323,Z5117,Z1323,Z1323⟩,⟨(R u103 Z2063 103),(R (R Z6302 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u106 Z2992 106),Z7174,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z564,Z4215,Z564,Z564⟩,⟨(R u84 Z1453 84),Z5553,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6434,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3385,(R (R Z7413 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z595,Z4398,Z595,Z595⟩,⟨(R u93 Z1494 93),Z5657,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z6476,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z174,Z3671,Z7513,Z174⟩,⟨(R Z959 u20 20),Z4745,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1800,Z6050,Z1800,Z1800⟩,⟨(R u113 Z2513 113),Z6640,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z332,Z3877,Z332,Z332⟩,⟨Z1191,Z4966,Z1191,Z1191⟩,⟨Z1966,Z6196,Z1966,Z1966⟩,⟨Z2787,Z6948,Z2787,Z2787⟩⟩,⟨⟨(R u106 Z492 106),Z4084,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1363,Z5223,Z1363,Z1363⟩,⟨(R u106 Z2171 106),(R (R Z6332 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 Z3088 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4450,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1604 u127 127),Z5774,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6516,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,(R Z7555 u116 116),(R u1 Z195 1)⟩,⟨(R u84 Z1026 84),Z4775,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1829,Z6084,Z1829,Z1829⟩,⟨(R u49 Z2532 49),Z6766,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z357,Z3974,Z357,Z357⟩,⟨Z1235,Z4996,Z1235,Z1235⟩,⟨(R u103 Z2012 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2876 120),(R (R Z7071 u16 16) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z518,Z4138,Z518,Z518⟩,⟨Z1403,Z5258,Z1403,Z1403⟩,⟨Z2192,Z6360,Z2192,Z2192⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z7314 u116 116),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨Z88,Z3582,(R (R Z7469 u16 16) u80 80),Z88⟩,⟨(R (R Z745 u16 16) u31 31),Z4520,(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5968,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6558,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z265,Z3793,Z7671,Z265⟩,⟨(R u22 Z1096 22),Z4838,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1853,Z6120,Z1853,Z1853⟩,⟨(R u49 Z2589 49),Z6819,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z385,Z4006,Z385,Z385⟩,⟨(R u93 Z1292 93),Z5063,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,(R Z6270 u116 116),Z2041,Z2041⟩,⟨(R u113 Z2933 113),(R Z7089 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z548,Z4170,Z548,Z548⟩,⟨(R u84 Z1441 84),Z5521,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2235,Z6410,Z2235,Z2235⟩,⟨Z3326,(R (R Z7401 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4599,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u106 Z1752 106),Z6004,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2490 49),Z6592,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z300,Z3845,(R Z7776 u116 116),Z300⟩,⟨Z1149,Z4907,Z1149,Z1149⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6156,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2681,Z6918,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z441 65),Z4054,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1330 u30 30),Z5127,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u120 Z2068 120),(R (R Z6309 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u63 Z3016 63),(R (R Z7191 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z569,Z4229,Z569,Z569⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5588,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u124 Z2274 124),Z6442,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3399,(R (R (R Z7417 u16 16) u80 80) u116 116),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3432,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z7 1)⟩,⟨Z580,Z4369,Z580,Z580⟩,⟨(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),Z5599,(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61)⟩,⟨(R u106 Z2283 106),Z6454,(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z141,Z3641,(R Z7495 u116 116),Z141⟩,⟨(R u22 Z901 22),Z4673,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1757,Z6016,Z1757,Z1757⟩,⟨(R u49 Z2497 49),(R Z6606 u116 116),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z308,Z3853,Z308,Z308⟩,⟨Z1158,Z4912,Z1158,Z1158⟩,⟨Z1940,Z6172,Z1940,Z1940⟩,⟨(R u113 Z2720 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z460,Z4070,Z460,Z460⟩,⟨Z1350,Z5138,Z1350,Z1350⟩,⟨(R u120 Z2075 120),(R (R Z6316 u16 16) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u124 Z3029 124),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R (R (R Z7438 u16 16) u80 80) u116 116),(R u65 Z29 65)⟩,⟨Z611,Z4404,Z611,Z611⟩,⟨(R u93 Z1499 93),Z5674,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z6486,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3691,Z7522,(R u84 Z179 84)⟩,⟨(R u84 Z969 84),Z4756,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1818,Z6060,Z1818,Z1818⟩,⟨(R u113 Z2519 113),(R Z6660 u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z3882,Z340,Z340⟩,⟨Z1198,Z4973,Z1198,Z1198⟩,⟨Z1971,Z6205,Z1971,Z1971⟩,⟨(R u120 Z2817 120),Z6954,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z499,Z4099,Z499,Z499⟩,⟨Z1375,Z5230,Z1375,Z1375⟩,⟨(R u106 Z2179 106),(R (R Z6341 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R Z7299 u16 16) u80 80),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R (R Z7458 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4474,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),Z5922,(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6536,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,Z7614,(R u65 Z232 65)⟩,⟨(R (R u84 Z1037 84) u116 116),Z4815,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1834,Z6094,Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z366,Z3980,Z366,Z366⟩,⟨(R u120 (R u84 Z1246 84) 120),Z5007,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u103 Z2020 103),Z6246,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 (R Z2887 u116 116) 120),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z530,Z4147,Z530,Z530⟩,⟨Z1409,Z5271,Z1409,Z1409⟩,⟨Z2205,Z6374,Z2205,Z2205⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7335,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,(R (R (R Z7474 u16 16) u80 80) u116 116),(R u1 Z99 1)⟩,⟨(R Z771 u80 80),Z4534,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5978,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2467,Z6569,Z2467,Z2467⟩⟩,⟨⟨Z282,Z3800,Z7688,Z282⟩,⟨(R u22 Z1105 22),Z4849,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R Z1865 u116 116),Z6132,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2614 113),(R Z6842 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4014,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1310,Z5103,Z1310,Z1310⟩,⟨(R (R Z2053 u39 39) u56 56),Z6288,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u62 Z2964 62),(R Z7106 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z556,Z4203,Z556,Z556⟩,⟨(R u124 Z1446 124),Z5532,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2240,Z6420,Z2240,Z2240⟩,⟨Z3339,(R (R Z7406 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3451,(R (R Z7426 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z587 u16 16),Z4380,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1487 93),Z5611,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2288 124),Z6462,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R Z162 u20 20),Z3647,Z7502,(R Z162 u20 20)⟩,⟨(R u84 Z925 84),Z4734,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1786 u39 39),Z6034,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2506 113),Z6616,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3861,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1170 u31 31),Z4924,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨(R Z1949 u46 46),Z6180,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u22 Z2743 22) 62),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨Z476,Z4075,Z476,Z476⟩,⟨Z1355,Z5148,Z1355,Z1355⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6321 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3041,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z615,Z4430,Z615,Z615⟩,⟨(R (R Z1552 u86 86) u126 126),Z5711,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u109 Z2324 109),Z6496,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3716,(R Z7533 u116 116),(R u84 Z183 84)⟩,⟨Z988,Z4762,Z988,Z988⟩,⟨Z1822,Z6068,Z1822,Z1822⟩,⟨(R u49 Z2524 49),Z6680,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3886,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u22 Z1203 22),Z4981,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z1975,Z6216,Z1975,Z1975⟩,⟨(R u103 Z2829 103),Z7039,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u106 Z503 106),Z4121,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1382 u31 31),Z5238,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u106 Z2183 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R (R (R Z7462 u16 16) u80 80) u116 116),(R u65 Z66 65)⟩,⟨Z715,Z4496,Z715,Z715⟩,⟨(R Z1653 u80 80),Z5946,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6542,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z249,Z3764,Z7643,Z249⟩,⟨(R (R u84 Z1041 84) u116 116),Z4821,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1838,Z6106,Z1838,Z1838⟩,⟨(R u49 Z2576 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3994,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1260 29),Z5023,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2024 103),Z6256,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 (R Z2891 u116 116) 120),(R (R Z7080 u16 16) u80 80),(R u120 (R Z2891 u116 116) 120),(R u120 (R Z2891 u116 116) 120)⟩⟩,⟨⟨Z541,Z4152,Z541,Z541⟩,⟨Z1413,Z5298,Z1413,Z1413⟩,⟨Z2215,Z6384,Z2215,Z2215⟩,⟨Z3318,(R Z7361 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),(R u1 Z103 1)⟩,⟨Z776,Z4556,Z776,Z776⟩,⟨(R Z1733 u42 42),Z5988,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2475,Z6576,Z2475,Z2475⟩⟩,⟨⟨Z291,Z3822,(R (R Z7722 u64 64) u116 116),Z291⟩,⟨(R u22 Z1114 22),Z4859,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z1870 u116 116),Z6140,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2626 u116 116),Z6856,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z405 u80 80),Z4026,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1317,Z5109,Z1317,Z1317⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R Z6298 u16 16) u80 80),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u124 (R u106 Z2986 106) 124),Z7154,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨Z561,Z4212,Z561,Z561⟩,⟨(R u84 Z1450 84),Z5542,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2249,(R Z6426 u116 116),Z2249,Z2249⟩,⟨Z3359,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R (R Z7430 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z591 u16 16),Z4386,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1491 93),Z5638,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6468,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨(R Z167 u20 20),Z3663,Z7510,(R Z167 u20 20)⟩,⟨Z954,Z4740,Z954,Z954⟩,⟨(R u103 Z1797 103),(R (R Z6044 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2510 113),(R Z6630 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z329,Z3874,Z329,Z329⟩,⟨Z1181,Z4928,Z1181,Z1181⟩,⟨Z1962,Z6189,Z1962,Z1962⟩,⟨(R u120 Z2763 120),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z488,Z4080,Z488,Z488⟩,⟨Z1359,Z5160,Z1359,Z1359⟩,⟨(R u109 Z2128 109),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3082 124),Z7206,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,(R (R (R Z7447 u16 16) u80 80) u116 116),(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4445,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1590 93),Z5738,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6508,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3729,Z7550,(R u84 Z187 84)⟩,⟨(R u84 Z1020 84),Z4772,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1826,Z6076,Z1826,Z1826⟩,⟨(R u49 Z2529 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z353,Z3939,Z353,Z353⟩,⟨(R u84 Z1232 84),Z4991,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2008 103),Z6228,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2870 120),(R (R Z7068 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,⟨Z1396,Z5248,Z1396,Z1396⟩,⟨(R u106 Z2187 106),Z6354,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z7310,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R (R Z7466 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z721 u80 80),Z4517,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1657 u80 80),Z5960,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2421 109),Z6552,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u22 Z261 22),Z3771,(R Z7654 u116 116),(R u22 Z261 22)⟩,⟨(R u93 Z1082 93),Z4829,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z6114,Z1848,Z1848⟩,⟨(R u49 Z2586 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z380,Z3999,Z380,Z380⟩,⟨(R u93 Z1281 93),Z5060,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2028 103),Z6264,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u49 Z2908 49),Z7085,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z545,Z4166,Z545,Z545⟩,⟨Z1425,Z5512,Z1425,Z1425⟩,⟨Z2224,Z6402,Z2224,Z2224⟩,⟨Z3323,(R (R Z7398 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R (R Z7484 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4571,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u106 Z1749 106),Z5996,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2485 u80 80),Z6586,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z297 u86 86),Z3830,(R Z7748 u116 116),(R Z297 u86 86)⟩,⟨(R (R u22 Z1120 22) u30 30),Z4871,(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨(R u109 Z1905 109),(R Z6148 u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6902 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4032,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1327,Z5118,Z1327,Z1327⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z6304 u16 16) u80 80),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2999,(R (R Z7188 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z565,Z4216,Z565,Z565⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5554,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u106 Z2270 106),Z6436,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3392,(R (R Z7414 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R (R Z7434 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z599,Z4399,Z599,Z599⟩,⟨(R u93 Z1495 93),Z5658,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z6478,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3675,Z7515,(R u84 Z175 84)⟩,⟨(R Z960 u20 20),Z4746,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1801,Z6052,Z1801,Z1801⟩,⟨(R u113 Z2514 113),Z6644,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3878,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1193,Z4967,Z1193,Z1193⟩,⟨Z1967,Z6198,Z1967,Z1967⟩,⟨(R u63 Z2802 63),Z6949,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4085,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1364,Z5224,Z1364,Z1364⟩,⟨(R u106 Z2173 106),(R (R Z6334 u16 16) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u124 Z3090 124),(R (R Z7295 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,(R (R Z7453 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4451,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,Z5802,Z1606,Z1606⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6520,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3741,(R (R Z7556 u64 64) u116 116),(R u1 Z207 1)⟩,⟨(R u84 Z1027 84),Z4778,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1830,Z6086,Z1830,Z1830⟩,⟨(R u113 Z2553 113),Z6770,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z359,Z3975,Z359,Z359⟩,⟨(R u120 Z1236 120),Z4997,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u103 Z2013 103),Z6238,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2880 120),(R (R Z7072 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z519,Z4139,Z519,Z519⟩,⟨Z1404,Z5259,Z1404,Z1404⟩,⟨Z2193,Z6362,Z2193,Z2193⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7316,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,(R (R Z7470 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z746 u16 16),Z4529,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6560,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u22 Z266 22),Z3794,(R Z7672 u64 64),(R u22 Z266 22)⟩,⟨(R u22 Z1098 22),Z4839,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1855,Z6122,Z1855,Z1855⟩,⟨(R u49 Z2590 49),Z6820,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z386,Z4007,Z386,Z386⟩,⟨(R u93 Z1293 93),Z5064,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2043,(R Z6272 u116 116),Z2043,Z2043⟩,⟨(R u113 Z2934 113),Z7092,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z550,Z4171,Z550,Z550⟩,⟨Z1442,Z5522,Z1442,Z1442⟩,⟨Z2236,Z6412,Z2236,Z2236⟩,⟨Z3327,(R (R Z7402 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,Z7490,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4601,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u106 Z1753 106),(R Z6005 u116 116),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2491 49),Z6596,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z302,Z3847,(R Z7797 u116 116),Z302⟩,⟨Z1151,Z4908,Z1151,Z1151⟩,⟨Z1924,Z6158,Z1924,Z1924⟩,⟨(R u49 Z2682 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4055,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z5128,Z1341,Z1341⟩,⟨Z2069,(R (R Z6310 u16 16) u80 80),Z2069,Z2069⟩,⟨(R u63 Z3017 63),(R (R Z7192 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z573,Z4230,Z573,Z573⟩,⟨(R u124 Z1458 124),Z5589,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2276 124),Z6444,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3417,(R (R Z7418 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43139 ok43139)
