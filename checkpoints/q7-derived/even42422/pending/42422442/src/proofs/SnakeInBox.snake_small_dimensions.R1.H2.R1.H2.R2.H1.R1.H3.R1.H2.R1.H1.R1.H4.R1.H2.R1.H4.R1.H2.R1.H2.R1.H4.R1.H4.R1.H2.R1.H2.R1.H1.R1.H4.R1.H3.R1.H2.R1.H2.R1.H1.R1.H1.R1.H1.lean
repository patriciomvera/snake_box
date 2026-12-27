import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s35873 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 972859988790083606) (lf 57349)) (node (lf 10478164998020038606860) (lf 5829873768000938803216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806208975238779568176) (lf 8265006130714777223212) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 1098969578946330662) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432583) (lf 734172510832263184) (lf 15570878568) (lf 84122371432583)) (node (lf 128105521160357) (lf 7084252369413516525592) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939107644646129676) (lf 14227767368) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 1062968266563715099) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783713206178758790) (lf 774706001822973982) (lf 972886384317235268) (lf 783713206178758790)) (node (lf 26941189365777) (lf 7084324429206577840156) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761367) (lf 1062934733606715404) (lf 1761367) (lf 1761367)) (node (lf 16577798361) (lf 891813890416377864) (lf 16577798361) (lf 16577798361))) (node (node (lf 7822230220957683957892) (lf 107214463926324) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 954849988058906654) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 11007123492) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 101164599672846) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3473751) (lf 9445705825730765193238) (lf 1597587)) (node (lf 855771350710796430) (lf 8264852992934283558928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1663171) (lf 864786790799114286) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 138005084799024) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 963859940119330832) (lf 140751984918616) (lf 9597722763)) (node (lf 11745452171) (lf 810740302104395800) (lf 11745452171) (lf 11745452171)) (node (lf 53331750395921) (lf 1130485978969063432) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040960233) (lf 6789032397843495747592) (lf 16040960233) (lf 16040960233))) (node (node (lf 10035389090457605734408) (lf 107213927809068) (lf 1044949476047650896) (lf 10035389090457605734408)) (node (lf 64324987412501) (lf 105563585773596) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571222) (lf 1130511268139532302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1108019664322756792) (lf 1107994369112064008) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 711652314142883974) (lf 963877535526600768) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564861) (lf 864786797241565230) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 15570526312) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 1107994369514717198) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 127554489745446) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 7822194185559232315408) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023044231) (lf 864790089333997620) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 1130522266879852612) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017453136398098436) (lf 107212584845336) (lf 9445615762534310641702) (lf 81000834017453136398098436)) (node (lf 130303739125925) (lf 7822284261949826400280) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 972862740790706184) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 9445399573259522048008) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 9445777915210640457808) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 11275583518) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691760790363645214744) (lf 698140415546802196) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248821441) (lf 9445795890026731372552) (lf 17248821441) (lf 17248821441))) (node (node (lf 48932092846089) (lf 116561319460940) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548349) (lf 1008911880922333248) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 882795697320525860) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211569) (lf 7969732111551181389844) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 3178869) (lf 118759604551736) (lf 10134560903)) (node (lf 6912598055) (lf 864770298393133072) (lf 6912598055) (lf 6912598055)) (node (lf 12101460473106039078920) (lf 123157382692916) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 197919140249672) (lf 138004548599916) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 2080514063) (lf 864776894858919964) (lf 127556637229104) (lf 2080514063)) (node (lf 61026184060943) (lf 711654507863588892) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307530437) (lf 1130493675819008012) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662517) (lf 129751499767816) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525670547) (lf 13087637548) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437260579666500304918) (lf 7084360459103108497438) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 778323) (lf 1130537656821645332) (lf 778323) (lf 778323)) (node (lf 3293449) (lf 828739301008605196) (lf 3293449) (lf 3293449))) (node (node (lf 972861642219094152) (lf 1008923977362178134) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684992669) (lf 15033761888) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564909264) (lf 91269867372582) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375425) (lf 9445831925420820168724) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 891820488425766934) (lf 1138821)) (node (lf 846763051944411276) (lf 7084252365015470014480) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705568816) (lf 963864884029227052) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1990819) (lf 107762541953072) (lf 1990819) (lf 1990819))) (node (node (lf 92918464454789) (lf 783715955024183312) (lf 16510402678) (lf 92918464454789)) (node (lf 1044936279962468516) (lf 85772107743256) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1504262754990161994) (lf 14227767372) (lf 1504262754990161994) (lf 1504262754990161994)) (node (lf 7315693613) (lf 1130537661385048152) (lf 7315693613) (lf 7315693613))) (node (node (lf 44531361898509) (lf 878307491057238046) (lf 7969930296323065118788) (lf 44531361898509)) (node (lf 1466419) (lf 783712101901647900) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1098963530625744908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248985305) (lf 891820487486242824) (lf 17248985305) (lf 17248985305))) (node (node (lf 47830836387863) (lf 1008905279020490804) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 116558836432926) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956932425629850) (lf 393243) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490077) (lf 118756785979406) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 13288898596) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 810740301567524880) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55531042086981) (lf 8265006131814288850990) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 108864000450616) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 13087408144) (lf 134156257230956) (lf 1155085)) (node (lf 26941055131685) (lf 6420241640352802766872) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1130493675550572552) (lf 1728595) (lf 1728595)) (node (lf 16040927441) (lf 8559919828922833928200) (lf 16040927441) (lf 16040927441))) (node (node (lf 114908697043081) (lf 105564391891008) (lf 1062968272603676760) (lf 114908697043081)) (node (lf 64324987297813) (lf 954848888547278876) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 1130517865209397262) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 8707800026287440527368) (lf 2056427) (lf 2056427))) (node (node (lf 963857191877664902) (lf 12885450816) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 2056381) (lf 1008901985317683246) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 15973179502) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 101165002326036) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 12348489776) (lf 11074183301)) (node (lf 125905692598437) (lf 783705504831881232) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575395639430) (lf 105565196386356) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 1071964473856475204) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720901) (lf 954846689523949592) (lf 7969930279830390702118) (lf 86321394720901)) (node (lf 846771849111306380) (lf 954846689523990552) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135158293) (lf 1071941932593037320) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 7674521149379438624776) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509587) (lf 864785690951942188) (lf 9445777919608686968920) (lf 46731190509587)) (node (lf 6936804533563976614036) (lf 774706002158518302) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272279) (lf 1130493676355878932) (lf 15101272279) (lf 15101272279)) (node (lf 3227907) (lf 81373255860236) (lf 3227907) (lf 3227907))) (node (node (lf 10330573028832560988168) (lf 123158389325900) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532541) (lf 117659019165768) (lf 532541) (lf 532541)) (node (lf 12987084341976316444752) (lf 972867689868099620) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3391797) (lf 891813891221684244) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 135252279214136) (lf 11208351879)) (node (lf 783718705347707014) (lf 79169938063376) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 876619) (lf 954868679756578880) (lf 876619) (lf 876619)) (node (lf 1908965) (lf 138005085470836) (lf 1908965) (lf 1908965))) (node (node (lf 87420906365067) (lf 107212853280796) (lf 1153049056546455600) (lf 87420906365067)) (node (lf 34637770711055) (lf 86871887822876) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510599237781) (lf 137998104920076) (lf 121510599237781) (lf 121510599237781)) (node (lf 1103514964915290292) (lf 891802895299936264) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108525703317) (lf 95662612439086) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544570589206) (lf 8264952079822667284510) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 614427) (lf 747682760361295894) (lf 614427) (lf 614427)) (node (lf 3162383) (lf 7969876222341210996748) (lf 3162383) (lf 3162383))) (node (node (lf 972878684850651272) (lf 15033720928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592287) (lf 783720898263105580) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 1130511269750145062) (lf 942183) (lf 942183)) (node (lf 3506497) (lf 13288783894) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 9445615753738217619478) (lf 1138823)) (node (lf 8117414155484147122316) (lf 756691608480759824) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922748) (lf 11543347244) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 114359611818032) (lf 7047258181) (lf 7047258181))) (node (node (lf 684626317392527492) (lf 864770297789153296) (lf 129756331606096) (lf 684626317392527492)) (node (lf 1400875) (lf 6641539518842936737816) (lf 1400875) (lf 1400875)) (node (lf 5436448841) (lf 123159530176596) (lf 5436448841) (lf 5436448841)) (node (lf 15906676909) (lf 1071986464089030764) (lf 15906676909) (lf 15906676909))) (node (node (lf 26939175837705) (lf 86866519416862) (lf 8560262135479863541828) (lf 26939175837705)) (node (lf 12148170899) (lf 810733699665920028) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 698140415144149006) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443449529) (lf 8707745983091911983112) (lf 16443449529) (lf 16443449529))) (node (node (lf 5838725143) (lf 105564055601216) (lf 5838725143) (lf 5838725143)) (node (lf 499739) (lf 783720904437121068) (lf 499739) (lf 499739)) (node (lf 794717) (lf 16845832248) (lf 794717) (lf 794717)) (node (lf 3440927) (lf 135249460641806) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 129753378816036) (lf 2483134469)) (node (lf 417827) (lf 954855489643642896) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 11677532206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 972878684984377400) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932939) (lf 774708756306296856) (lf 135256305746036) (lf 42333143932939)) (node (lf 59926672416805) (lf 7084333434206809341976) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839151123) (lf 828747552714588168) (lf 5839151123) (lf 5839151123)) (node (lf 17248919761) (lf 891790800671850504) (lf 17248919761) (lf 17248919761))) (node (node (lf 114358941237384) (lf 116561320149076) (lf 1099005865715728488) (lf 114358941237384)) (node (lf 93091568025196665124454420) (lf 116558702215196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348809) (lf 1130531059349127182) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711438234930348092) (lf 8707836055084459556872) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 31337759301653) (lf 116559171977288) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056383) (lf 98967321411636) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 16846340214) (lf 778327) (lf 778327)) (node (lf 3375405) (lf 118757188632596) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3506539) (lf 14496235568) (lf 1105927)) (node (lf 125906229502117) (lf 95667175669776) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 954862082686812212) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1107993270875504708) (lf 16577781927) (lf 16577781927))) (node (node (lf 6346382602072256233604) (lf 10939990040) (lf 9445777892120896274470) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 116558433779736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327672045637) (lf 1107970729612066824) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 90169080578056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465157) (lf 94568939356204) (lf 9445831973799331790956) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 94568603549726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622493337) (lf 108862054236180) (lf 123709622493337) (lf 123709622493337)) (node (lf 3416479) (lf 9395634188) (lf 3416479) (lf 3416479))) (node (node (lf 119307280507029) (lf 963886874261880899) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094009373) (lf 117659019165772) (lf 4094009373) (lf 4094009373)) (node (lf 123709890961617) (lf 1062939682415673380) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359031) (lf 891820488291549204) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 118760409858116) (lf 13356032135)) (node (lf 1035923583015338118) (lf 1008885487811264528) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 7896161332227578953792) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1044949473161969744) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938927759) (lf 954852741669879836) (lf 936857586492899384) (lf 96217938927759)) (node (lf 131404458746023) (lf 864783497901375516) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510330671253) (lf 108862054170636) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 9445480638052814864392) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 11677319203) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639449) (lf 7822284265248361283614) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 138001998069782) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 1044943974597197836) (lf 3457297) (lf 3457297))) (node (node (lf 221195) (lf 756688309945827344) (lf 221195) (lf 221195)) (node (lf 12953575599) (lf 7084360466799689891884) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 1130517866820010022) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 129752439291926) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 7969930271034297679894) (lf 1204363)) (node (lf 10551960982613777399830) (lf 7084261372214724771856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 810743595270570030) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 129752774836272) (lf 7315693605) (lf 7315693605))) (node (node (lf 756688309946753156) (lf 79169938022416) (lf 127557845188696) (lf 756688309946753156)) (node (lf 90068884478223274941366282) (lf 7822131139562495524888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416017) (lf 698136016694919176) (lf 5436416017) (lf 5436416017)) (node (lf 7449927727) (lf 1108016360619688046) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035244958226898321416) (lf 10940039198) (lf 9445777908613570691140) (lf 10035244958226898321416)) (node (lf 1482805) (lf 864776895194464284) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 1130493675953225742) (lf 135804653068487) (lf 135804653068487)) (node (lf 15638143161) (lf 972886380290703368) (lf 15638143161) (lf 15638143161))) (node (node (lf 118208171548823) (lf 105558217089088) (lf 118208171548823) (lf 118208171548823)) (node (lf 417835) (lf 94569274900524) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 1622171) (lf 6241820701) (lf 6241820701)) (node (lf 3178789) (lf 891820487888896014) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 101166210285606) (lf 4630814725)) (node (lf 1466531) (lf 6641602564839673528336) (lf 1466531) (lf 1466531)) (node (lf 116561454579844) (lf 8265096203806836424750) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449944167) (lf 138001998446660) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217707533) (lf 864780748853870616) (lf 972886382169751588) (lf 42334217707533)) (node (lf 90673421184014633310388236) (lf 7084360455804573614104) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16309215443) (lf 108862054137864) (lf 16309215443) (lf 16309215443)) (node (lf 130857723298000) (lf 891794099206782984) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12013707411) (lf 783720896249823267) (lf 8560262142076933308496) (lf 12013707411)) (node (lf 99517816152213) (lf 864783498035593246) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332377) (lf 1130534357884059662) (lf 53332287332377) (lf 53332287332377)) (node (lf 8657838145) (lf 8707908112678497615880) (lf 8657838145) (lf 8657838145))) (node (node (lf 48932092846103) (lf 589891) (lf 48932092846103) (lf 48932092846103)) (node (lf 1400987) (lf 105564391145536) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 1130494776941264932) (lf 15101321375) (lf 15101321375)) (node (lf 3522861) (lf 135249863294996) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1543626759) (lf 3309933) (lf 17180917808) (lf 1543626759)) (node (lf 8412526037914533249156) (lf 7822230214356251344912) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333810761) (lf 7896161325630509187124) (lf 57730333810761) (lf 57730333810761)) (node (lf 197919140266084) (lf 138003206422616) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 774704907278172292) (lf 783715955829489692) (lf 108864805044272) (lf 774704907278172292)) (node (lf 26941189349391) (lf 6346391615862070296604) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974726248130400632852) (lf 698140415009931276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852564533) (lf 13288669192) (lf 7852564533) (lf 7852564533))) (node (node (lf 86321931657363) (lf 1008900885470511148) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825524759) (lf 7822203200455068467230) (lf 3825524759) (lf 3825524759)) (node (lf 778333) (lf 1130522263658627092) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 118756651761676) (lf 3547567) (lf 3547567))) (node (node (lf 119307280490633) (lf 14227767331) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559213) (lf 1008922876038611028) (lf 12953559213) (lf 12953559213)) (node (lf 9445746397716005191888) (lf 1098968479434702884) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391803) (lf 1044943975134068756) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205138888510980100) (lf 3506557) (lf 135253084520516) (lf 9740205138888510980100)) (node (lf 101716168335497) (lf 117657408552976) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947140) (lf 117660629778496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 1130534362313244752) (lf 15906726091) (lf 15906726091))) (node (node (lf 711647915559436422) (lf 10940022812) (lf 7969930289725995352120) (lf 711647915559436422)) (node (lf 1071952929991475342) (lf 1008898685977493532) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834406036) (lf 972862741059141644) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896633) (lf 972852292208689160) (lf 16577896633) (lf 16577896633))) (node (node (lf 6641530511650192507012) (lf 864790088998453300) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703129) (lf 86866519457822) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 1044920335768289302) (lf 1827019) (lf 1827019)) (node (lf 3375385) (lf 675618012652552206) (lf 3375385) (lf 3375385))) (node (node (lf 1269899) (lf 684626313029550096) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 7896017206044386557996) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1130531060959739942) (lf 1925351) (lf 1925351)) (node (lf 3375437) (lf 891802896239460374) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90119) (lf 3539277) (lf 891813891355901974) (lf 90119)) (node (lf 85837127663780156267462668) (lf 756690508969115664) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241712) (lf 105564659515436) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925315) (lf 1107976778201088038) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454791) (lf 734173610343907344) (lf 15839314028) (lf 92918464454791)) (node (lf 128104447385737) (lf 702645109585575960) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114897932) (lf 14362001480) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 1130533263338471512) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 878296495940796446) (lf 1044943978355294276) (lf 1187857)) (node (lf 35737416622097) (lf 774704902915325980) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426915254295) (lf 1130533258238197772) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577798329) (lf 7674674271766769500168) (lf 16577798329) (lf 16577798329))) (node (node (lf 7822230220957885309060) (lf 954862087988478004) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288604825) (lf 963857187447865374) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728667) (lf 16845668388) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 107761669537806) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 9445777883324803252246) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 86871082516496) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728707) (lf 864786791067549742) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 135250333057072) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 1008895936393117712) (lf 129757942218856) (lf 13624254603)) (node (lf 15772016811) (lf 864783497632940056) (lf 15772016811) (lf 15772016811)) (node (lf 53331750363153) (lf 10402988040) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248936173) (lf 7231754255613330292744) (lf 17248936173) (lf 17248936173))) (node (node (lf 79724190736521) (lf 95668787241006) (lf 1107999870830952528) (lf 79724190736521)) (node (lf 31339638464533) (lf 85767007830044) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 108862054187022) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153056760108089528) (lf 1153030365385850888) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 7895918115861830975622) (lf 1008911880586788928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 95668786495534) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 16846225512) (lf 15101304989) (lf 15101304989)) (node (lf 3326245) (lf 82473304375316) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 130853024677926) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 8264916043329066860560) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 126458200121538) (lf 864790089602433076) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577798375) (lf 1044942876092203076) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720907) (lf 89620398833688) (lf 936857585284939814) (lf 86321394720907)) (node (lf 130304812884133) (lf 8265006119719660945432) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933972369477) (lf 1130522262853320712) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679251) (lf 82472499068936) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 810742495423397932) (lf 9445831958406169002064) (lf 1220629)) (node (lf 134702591025301) (lf 6420241643651337650206) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509781) (lf 10403086356) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162371) (lf 9445831918823750402056) (lf 3162371) (lf 3162371))) (node (node (lf 10330428896601853558792) (lf 117653516156963) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575925) (lf 12886278208) (lf 4362575925) (lf 4362575925)) (node (lf 12987084341976450695256) (lf 1130511269615927332) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3244337) (lf 8560027921910960783380) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3195253) (lf 127555697705016) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 7822284257551779889168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101532535098593320968) (lf 105558217130048) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1908967) (lf 130855172530286) (lf 1908967) (lf 1908967))) (node (node (lf 3154255887) (lf 878307490923020316) (lf 135253218738224) (lf 3154255887)) (node (lf 25841409253391) (lf 711654508132024348) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311307530389) (lf 747682759690207244) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443547861) (lf 134149546344456) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136283283) (lf 95668450951214) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544570687526) (lf 810734799177547806) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 778315) (lf 10403102742) (lf 778315) (lf 778315)) (node (lf 3326217) (lf 108861046784012) (lf 3326217) (lf 3326217))) (node (node (lf 972878684850667668) (lf 14362001475) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 6641611587432091074604) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691536) (lf 828753601303609382) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3408193) (lf 90170020102166) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 7674728322658879438870) (lf 1204357)) (node (lf 990878240020267148) (lf 702640711539064848) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624304824) (lf 11543314476) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 138001863180336) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001325701) (lf 810737552788455440) (lf 17181491328) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 756691609017630744) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1504253957957566478) (lf 14362001484) (lf 1504253957957566478) (lf 1504253957957566478)) (node (lf 7315497005) (lf 1130538760896692312) (lf 7315497005) (lf 7315497005))) (node (node (lf 26939175854089) (lf 89620801454110) (lf 8560226106682844512324) (lf 26939175854089)) (node (lf 434227) (lf 8264925057125391384604) (lf 434227) (lf 434227)) (node (lf 119311441748167) (lf 1107970729880502284) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248985273) (lf 7674728314962298044424) (lf 17248985273) (lf 17248985273))) (node (node (lf 47830433718279) (lf 12080930868) (lf 47830433718279) (lf 47830433718279)) (node (lf 864792845361676440) (lf 8265105202209998159902) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810525) (lf 1269808) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 127552879132686) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 114360215797796) (lf 2483101701)) (node (lf 303139) (lf 864783497096069136) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 105564793733166) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 138001998348344) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944059559947) (lf 734172511369134104) (lf 135255768875116) (lf 15944059559947)) (node (lf 59926672416811) (lf 7822194189957278826520) (lf 59926672416811) (lf 59926672416811)) (node (lf 5839167571) (lf 747682759421771784) (lf 5839167571) (lf 5839167571)) (node (lf 17248936145) (lf 78074452492296) (lf 17248936145) (lf 17248936145))) (node (node (lf 79724123619464) (lf 11275624520) (lf 1098997069622706264) (lf 79724123619464)) (node (lf 93089501971846011145191444) (lf 963856087936237596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348821) (lf 972862741193359374) (lf 53332287348821) (lf 53332287348821)) (node (lf 8658002029) (lf 9076734907762302648328) (lf 8658002029) (lf 8658002029))) (node (node (lf 963857191810515078) (lf 13087801408) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 11678318638) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 16846274670) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 107762072190996) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3228009) (lf 13153894448) (lf 13221666949)) (node (lf 99517145063557) (lf 783705505100316688) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575395639430) (lf 98961147363380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1130534361507938372) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 963853888912908312) (lf 8560262118987189125158) (lf 95117487743109)) (node (lf 1062952877763674276) (lf 10201137176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610181) (lf 1130534357481406472) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 7969669054559328321544) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004497941) (lf 878307491996762156) (lf 9445795934007196483672) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 774706002426953758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509721) (lf 747682760227078164) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260675) (lf 666609713886167052) (lf 3260675) (lf 3260675))) (node (node (lf 10330573028832560971784) (lf 1335372) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074925) (lf 123156577386568) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179345) (lf 1130522264732368932) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424565) (lf 7674674278363839266836) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 140749837434936) (lf 13355835527)) (node (lf 1035923583082487970) (lf 954842291477479440) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 15772246155) (lf 963875879145537600) (lf 15772246155) (lf 15772246155)) (node (lf 15638241449) (lf 138005219688566) (lf 15638241449) (lf 15638241449))) (node (node (lf 96216999387275) (lf 89620667269148) (lf 891820490707468344) (lf 96216999387275)) (node (lf 61026049777679) (lf 774711505353801756) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771141) (lf 828747552983023628) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 7969732104954111623176) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 107214061273134) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544167936022) (lf 98966650126366) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 12765570287955020955674) (lf 85222217875478) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3244303) (lf 8560172032700990390284) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 7895990184446622285868) (lf 516143) (lf 516143)) (node (lf 843843) (lf 108862792491046) (lf 843843) (lf 843843)) (node (lf 3522881) (lf 114359276273686) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 936857584211197974) (lf 1204359)) (node (lf 1302559) (lf 6346391609265000529936) (lf 1302559) (lf 1302559)) (node (lf 140750441922744) (lf 116559775957036) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258149) (lf 138002668585008) (lf 7047258149) (lf 7047258149))) (node (node (lf 756683911430455428) (lf 89619861930000) (lf 134154378182736) (lf 756683911430455428)) (node (lf 3154485291) (lf 7084261376612771282968) (lf 3154485291) (lf 3154485291)) (node (lf 6510223437) (lf 123159664394326) (lf 6510223437) (lf 6510223437)) (node (lf 130307833233580) (lf 1130534364192292972) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 44531361882121) (lf 954849988058832926) (lf 8707836088069808390212) (lf 44531361882121)) (node (lf 16308936883) (lf 810733699934355484) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 10403037198) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248887001) (lf 9076680864566774104072) (lf 17248887001) (lf 17248887001))) (node (node (lf 87421443301523) (lf 105557948653632) (lf 87421443301523) (lf 87421443301523)) (node (lf 516147) (lf 810742502201393196) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 13153894427) (lf 6510321693) (lf 6510321693)) (node (lf 3473695) (lf 140747018862606) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 135250937036836) (lf 4630618117)) (node (lf 1351843) (lf 1008898685172187152) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 963865983540887598) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1130522266074546232) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559941) (lf 878296495538143256) (lf 140753998184566) (lf 15944059559941)) (node (lf 59926672416781) (lf 7895990173451506008088) (lf 59926672416781) (lf 59926672416781)) (node (lf 102158438002440724053245970) (lf 1130504670667014152) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248886993) (lf 7969633025762309292040) (lf 17248886993) (lf 17248886993))) (node (node (lf 114358941221000) (lf 1376419) (lf 1108013064970485864) (lf 114358941221000)) (node (lf 93091568025198314593222676) (lf 117658213859356) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287348761) (lf 1062927584632987662) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711438234393477180) (lf 9002983960264349253640) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 48929945346069) (lf 116553870278723) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466539) (lf 954862088324022324) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 17181139072) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 127553281785876) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3178861) (lf 15838576688) (lf 1006706695)) (node (lf 6641602578041397330052) (lf 7084360451406527102992) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57730333745221) (lf 963869282075770932) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 114362498113616) (lf 15503777959) (lf 15503777959))) (node (node (lf 702640716170477700) (lf 10201096216) (lf 108863999639600) (lf 702640716170477700)) (node (lf 1062952877763625100) (lf 8265105198911463276568) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 1130538755527983112) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 9127198728) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509573) (lf 107213927055404) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424645268) (lf 6641611579735509680158) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368537) (lf 138001998053396) (lf 14564368537) (lf 14564368537)) (node (lf 3449251) (lf 101164465455116) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462601) (lf 963886881576763476) (lf 101715094462601) (lf 101715094462601)) (node (lf 499757) (lf 123156577386572) (lf 499757) (lf 499757)) (node (lf 141302345474265) (lf 1130533259848810532) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408183) (lf 7969876226739257507860) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3416479) (lf 127556503011396) (lf 1122313)) (node (lf 101716168335525) (lf 9664299024) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388872717) (lf 8265096213702441074752) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 1130531063778312272) (lf 7315742763) (lf 7315742763))) (node (node (lf 96217938911371) (lf 954848888547205148) (lf 972886383511928888) (lf 96217938911371)) (node (lf 131403384938639) (lf 92369446338588) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 138001997987852) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259798) (lf 828737101985349640) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 117108525670533) (lf 11678277678) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543129) (lf 7896071241543333707806) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 936833944711200790) (lf 2056413) (lf 2056413)) (node (lf 3490065) (lf 1153030365654286348) (lf 3490065) (lf 3490065))) (node (node (lf 1286299) (lf 6346364587667236257808) (lf 1286299) (lf 1286299)) (node (lf 12953575583) (lf 810742495758942252) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 972868789379727398) (lf 1990885) (lf 1990885)) (node (lf 3342661) (lf 134150485868566) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 8560226081394077073430) (lf 1335435)) (node (lf 10551960982613777399822) (lf 711647910793822224) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 680003) (lf 810743595539005486) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 138004547862576) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 107212048007184) (lf 129756868477016) (lf 1006739467)) (node (lf 11745468587) (lf 7895918115857467949080) (lf 11745468587) (lf 11745468587)) (node (lf 6510223377) (lf 1130481580922486792) (lf 6510223377) (lf 6510223377)) (node (lf 16040943791) (lf 1130538762373087342) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389073414974177288) (lf 10603749406) (lf 9445795923012080205892) (lf 10035389073414974177288)) (node (lf 31339638579221) (lf 7822284264148849655836) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 747682759824424974) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913527000) (lf 1044943974328762376) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 118207768879239) (lf 107215269232704) (lf 118207768879239) (lf 118207768879239)) (node (lf 417819) (lf 963864889532268588) (lf 417819) (lf 417819)) (node (lf 761933) (lf 2056390) (lf 761933) (lf 761933)) (node (lf 3195173) (lf 7969876223440722624526) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 107763280150566) (lf 9463472261)) (node (lf 1351717) (lf 7084324422609508073488) (lf 1351717) (lf 1351717)) (node (lf 125357547602052) (lf 116559910174766) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986815079) (lf 936856485035114564) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 878307490654584856) (lf 1044943976207810596) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 810731500642664472) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134419) (lf 138001997955080) (lf 14430134419) (lf 14430134419)) (node (lf 140753462198480) (lf 7674512142180183867400) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 9076770976141740277840) (lf 14161191059)) (node (lf 103916265447589) (lf 92369580556318) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972287513) (lf 1098963530759962638) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105569) (lf 9076842994153359736840) (lf 2105569) (lf 2105569))) (node (node (lf 31337759285257) (lf 1597512) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 105564391178304) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 90170355744804) (lf 14967038111) (lf 14967038111)) (node (lf 3359023) (lf 140747421515796) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3342701) (lf 107764488110136) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 8264952072126085890064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 8265096207105371308084) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621353597059760200) (lf 127556637646952) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 774704907479523460) (lf 878297595318222876) (lf 972885277557686320) (lf 774704907479523460)) (node (lf 61026184060971) (lf 6420178592157042720796) (lf 61026184060971) (lf 61026184060971)) (node (lf 102762974708232082422267924) (lf 10403020812) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852433461) (lf 114358336749576) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190675) (lf 1008900880973979692) (lf 99516071190675) (lf 99516071190675)) (node (lf 7986421799) (lf 7895990176750040891422) (lf 7986421799) (lf 7986421799)) (node (lf 761939) (lf 1044920335634071572) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 129751768203276) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007061) (lf 14228414548) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559197) (lf 14228455508) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976714764496) (lf 1130537657895387172) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506491) (lf 8560262109091584475156) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205143286557491204) (lf 3539325) (lf 140750642741316) (lf 9740205143286557491204)) (node (lf 128105521160359) (lf 123154966773776) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344237589254090412032012) (lf 123158187999296) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 1130537660848177232) (lf 15906726059) (lf 15906726059))) (node (node (lf 783705509597364358) (lf 10469531676) (lf 8560226100085774745656) (lf 783705509597364358)) (node (lf 1071961176664260750) (lf 11275567132) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9002984002601856041108) (lf 1130522263121756172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249001705) (lf 1044909887320358920) (lf 17249001705) (lf 17249001705))) (node (node (lf 7822122132367603810436) (lf 98966985834548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526453) (lf 954849988058873886) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 1130533258909286422) (lf 2056415) (lf 2056415)) (node (lf 3408153) (lf 891795199121080334) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 684626313297985552) (lf 1286173) (lf 1286173)) (node (lf 35738222010417) (lf 98967589650476) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990887) (lf 1062940781927301158) (lf 1990887) (lf 1990887)) (node (lf 3391821) (lf 7969732112650693017622) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 7674674279463350894614) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 6346382602065745772560) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705601592) (lf 94563100852268) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925283) (lf 1130538757541249062) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325703) (lf 92369916657680) (lf 15973531758) (lf 92919001325703)) (node (lf 128105521160329) (lf 702645109854011416) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449747531) (lf 15033172040) (lf 7449747531) (lf 7449747531)) (node (lf 7315742797) (lf 1071975468972752984) (lf 7315742797) (lf 7315742797))) (node (node (lf 9346855575561) (lf 810734798842003486) (lf 1107994373138595908) (lf 9346855575561)) (node (lf 35737416605713) (lf 94568469331996) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856315822162) (lf 1071941932861472780) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16577667257) (lf 7969822176946659196936) (lf 16577667257) (lf 16577667257))) (node (node (lf 1237015) (lf 1008905279020367907) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 1008893184392658974) (lf 12953526441) (lf 12953526441)) (node (lf 2056395) (lf 11141341222) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 13288718350) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3277145) (lf 11006246948) (lf 1089541)) (node (lf 999903581552459926) (lf 774711504548495376) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 7822284274044454305838) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 882806692436803640) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 10939924496) (lf 135255500439656) (lf 13624270987)) (node (lf 15771984011) (lf 1008898685709058072) (lf 15771984011) (lf 15771984011)) (node (lf 15101206673) (lf 16845438984) (lf 15101206673) (lf 15101206673)) (node (lf 16040960209) (lf 891789701160206344) (lf 16040960209) (lf 16040960209))) (node (node (lf 114908697059469) (lf 95668786454574) (lf 1153035867104739408) (lf 114908697059469)) (node (lf 64325255864357) (lf 954848888547246108) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061472918) (lf 138001998004238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153055660596461752) (lf 7969930263337716285448) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 963857191877664914) (lf 1008911876090257472) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548459) (lf 95668786528302) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 15838961772) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 7674521155976508391444) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 135251071254566) (lf 11074117765)) (node (lf 99517413531813) (lf 94567664025616) (lf 99517413531813) (lf 99517413531813)) (node (lf 117661100425350) (lf 7822284277342989189172) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638257863) (lf 1130531062973005892) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743115) (lf 107212584878104) (lf 972886382303969318) (lf 95117487743115)) (node (lf 130303739076749) (lf 105563317338136) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369429) (lf 1130531058946473992) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577896691) (lf 7231799291609604079624) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496403) (lf 878300894926897196) (lf 8707908156658962727000) (lf 15944596496403)) (node (lf 103915996881045) (lf 6641602572536254922782) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384981) (lf 16845537300) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 78074720927756) (lf 3195139) (lf 3195139))) (node (node (lf 10330573011789929414664) (lf 123156241842252) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575917) (lf 11274911816) (lf 4362575917) (lf 4362575917)) (node (lf 12987084341976450695248) (lf 108862658273316) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3309873) (lf 1062930883168043028) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 129754720993336) (lf 13355786375)) (node (lf 96218610196615) (lf 8265006115321614434320) (lf 96218610196615) (lf 96218610196615)) (node (lf 630859) (lf 963875879145504832) (lf 630859) (lf 630859)) (node (lf 15638257833) (lf 138004682817646) (lf 15638257833) (lf 15638257833))) (node (node (lf 3154370575) (lf 89620667236380) (lf 140750776959024) (lf 3154370575)) (node (lf 61026049810471) (lf 7822131141761518780444) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470319301) (lf 1130494775330652172) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547829) (lf 135249057988616) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321931657349) (lf 95662612267043) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512784544570687510) (lf 810734799445983262) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 680011) (lf 16845553686) (lf 680011) (lf 680011)) (node (lf 3358987) (lf 7674674273965792755724) (lf 3358987) (lf 3358987))) (node (node (lf 7969822186296669536392) (lf 14362894422) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 532543) (lf 7084333445201925619756) (lf 532543) (lf 532543)) (node (lf 843877) (lf 1130504672680280102) (lf 843877) (lf 843877)) (node (lf 3440961) (lf 10066722838) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 8560172038198548529174) (lf 1335429)) (node (lf 990895282651873428) (lf 7822122127965194256400) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 954857684640301100) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 13288824880) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001391241) (lf 810727102260609040) (lf 118761215164496) (lf 92919001391241)) (node (lf 1044936279962468488) (lf 6346391613663047041048) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12322920488879407054862) (lf 15033172044) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 13429720636300764741676) (lf 1130533264412213352) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44531361898505) (lf 86866250981406) (lf 9076734940747651481668) (lf 44531361898505)) (node (lf 417811) (lf 95667980976156) (lf 417811) (lf 417811)) (node (lf 119311441748119) (lf 1130538755796418572) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443580633) (lf 7969876220142187741192) (lf 16443580633) (lf 16443580633))) (node (node (lf 5838675991) (lf 12080144436) (lf 5838675991) (lf 5838675991)) (node (lf 499763) (lf 117658348077086) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 2056240) (lf 6510321749) (lf 6510321749)) (node (lf 3359007) (lf 129751902421006) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 118758262374436) (lf 4630585349)) (node (lf 319523) (lf 92368640999440) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 95662612480046) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676901) (lf 936849887965347896) (lf 15906676901) (lf 15906676901))) (node (node (lf 42332338626571) (lf 734173610880778264) (lf 140753327095916) (lf 42332338626571)) (node (lf 59926403964941) (lf 7895981166252251250712) (lf 59926403964941) (lf 59926403964941)) (node (lf 7718215763) (lf 1130494775062216712) (lf 7718215763) (lf 7718215763)) (node (lf 17248919785) (lf 639585917098639368) (lf 17248919785) (lf 17248919785))) (node (node (lf 936828446616682632) (lf 11275624524) (lf 1153040265151250520) (lf 936828446616682632)) (node (lf 93091568025198314593337380) (lf 1008892084881031196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106603593) (lf 1130522263255973902) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711438234930479196) (lf 9445669789237164769288) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 1253401) (lf 10939367496) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 864790095776448564) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 16375513115) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 13288767508) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 1622064) (lf 13221798021)) (node (lf 125906229469349) (lf 7822203192758487072784) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933703852101) (lf 954862082686779444) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 1098986071620747332) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293082253) (lf 1008895936929988632) (lf 8707836071577133973542) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 963853888912982040) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 1098963530357309448) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 8559964864919107715080) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 94568939323436) (lf 9445804950002544263272) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 7822194193255813709854) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384921) (lf 1130504671472320532) (lf 14564384921) (lf 14564384921)) (node (lf 3293443) (lf 7969669056758351577100) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 622659) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 1376328) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490649) (lf 1044925283906158628) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506485) (lf 7969822183543728963604) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 13289160772) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 9664266256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128656485138570) (lf 1008911876090331200) (lf 128656485138570) (lf 128656485138570)) (node (lf 15638241449) (lf 972891879123910736) (lf 15638241449) (lf 15638241449))) (node (node (lf 87420906365063) (lf 85767007789084) (lf 7674728341350577111096) (lf 87420906365063)) (node (lf 91276186993368266130636814) (lf 783718704608559132) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311307415701) (lf 882790748511567884) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 8707601867903835865096) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108257235077) (lf 1008901984982138926) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 864777994706092062) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 882790749182656534) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 936857583540109324) (lf 3408145) (lf 3408145))) (node (node (lf 237595) (lf 15033983072) (lf 237595) (lf 237595)) (node (lf 516127) (lf 8264925065921484406828) (lf 516127) (lf 516127)) (node (lf 106994141370981130044981282) (lf 138001998200870) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 118757322850326) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 972886381230227478) (lf 1335431)) (node (lf 10551816850382935736334) (lf 6420178585559972954128) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 140750441906360) (lf 117659287601196) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852630117) (lf 138003205521456) (lf 7852630117) (lf 7852630117))) (node (node (lf 756688309476966532) (lf 79169669586960) (lf 135253889826896) (lf 756688309476966532)) (node (lf 3154468875) (lf 711652308840333336) (lf 3154468875) (lf 3154468875)) (node (lf 5436448785) (lf 698134917183275016) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 1008895937332641822) (lf 8707908145663846449220) (lf 44533509398541)) (node (lf 16308920467) (lf 8264952078723155656732) (lf 16308920467) (lf 16308920467)) (node (lf 119311441649815) (lf 16845488142) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248886969) (lf 9445615746041636225032) (lf 17248886969) (lf 17248886969))) (node (node (lf 118207768879251) (lf 107215269199936) (lf 118207768879251) (lf 118207768879251)) (node (lf 516139) (lf 864785697729937452) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 13154607172) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 828740400520232974) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 140748495257636) (lf 2483200005)) (node (lf 1368227) (lf 11275468816) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 1008901980485681198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 1130537659237564472) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957921293) (lf 783715955561054232) (lf 8781397866791225835556) (lf 24740957921293)) (node (lf 59926403915789) (lf 8264925054926368129048) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 882790748243132424) (lf 14430150867) (lf 14430150867)) (node (lf 1153052362330144976) (lf 8559928836122088685576) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1543675923) (lf 1376323) (lf 1153049061244272744) (lf 1543675923)) (node (lf 101716973740197) (lf 123155772080156) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106505241) (lf 1130533258372415502) (lf 48934106505241) (lf 48934106505241)) (node (lf 1711431637323710524) (lf 9076770936559321677832) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 31337759301641) (lf 116561319460936) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 1008905283852566580) (lf 1466523) (lf 1466523)) (node (lf 778271) (lf 17181925504) (lf 778271) (lf 778271)) (node (lf 3457325) (lf 129752305074196) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3195245) (lf 15972810800) (lf 1543577607)) (node (lf 8412526040113757855906) (lf 810727102596153360) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166948361) (lf 1008905279020564532) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 138002669551696) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774698310208405636) (lf 13087473688) (lf 936849882931986480) (lf 774698310208405636)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 698136016963354636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679253) (lf 101164197019656) (lf 7852679253) (lf 7852679253))) (node (node (lf 46732801187861) (lf 954857689941966892) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825623079) (lf 7084333437505344225310) (lf 3825623079) (lf 3825623079)) (node (lf 15101272217) (lf 936833944576983060) (lf 15101272217) (lf 15101272217)) (node (lf 3482023) (lf 13288701964) (lf 3482023) (lf 3482023))) (node (node (lf 119307280507017) (lf 1008922871206674499) (lf 119307280507017) (lf 119307280507017)) (node (lf 499741) (lf 1376332) (lf 499741) (lf 499741)) (node (lf 141302345474257) (lf 1071946881670430756) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424567) (lf 936857584076980244) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 129755526299716) (lf 40133852274697)) (node (lf 92919941079177) (lf 8265096187314162008080) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162573) (lf 116561118134336) (lf 59928820162573) (lf 59928820162573)) (node (lf 13355938164705535279146) (lf 1130533262801600592) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 96217938911367) (lf 954870333855924252) (lf 1044943977549987896) (lf 96217938911367)) (node (lf 855780147877691534) (lf 954855490448949276) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406084) (lf 936833944040112140) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249001717) (lf 882780298319101960) (lf 17249001717) (lf 17249001717))) (node (node (lf 117110136348821) (lf 11677491246) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953542169) (lf 8265006123018195828766) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 1130517865746268182) (lf 1810587) (lf 1810587)) (node (lf 3522833) (lf 8560262104693537964044) (lf 3522833) (lf 3522833))) (node (node (lf 1302683) (lf 6641512492847125954576) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 810742496027377708) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 1130522264866586662) (lf 1876163) (lf 1876163)) (node (lf 3408201) (lf 135249997512726) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597579) (lf 3408215) (lf 8560262110191096102934) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 711647911062257680) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 8264952088618760306734) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 130852286480432) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885787659) (lf 954852740864573456) (lf 130856380121176) (lf 2885787659)) (node (lf 11611234443) (lf 8264852997332330070040) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395977) (lf 698139315229851656) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 5460866824533992112136) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389090457605750796) (lf 13087522846) (lf 9445831951809099235396) (lf 10035389090457605750796)) (node (lf 29140480991253) (lf 7896071240443822080028) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 85221681004558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153056760913526968) (lf 1062958372838277128) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 118208171532435) (lf 954868679756505152) (lf 118208171532435) (lf 118208171532435)) (node (lf 352283) (lf 1008900885806055468) (lf 352283) (lf 352283)) (node (lf 6241755165) (lf 13959913552) (lf 6241755165) (lf 6241755165)) (node (lf 3227941) (lf 972886380693356558) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 13288914982) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 774698305577123856) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276495052932) (lf 117659421818926) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 1130517868833275972) (lf 7047274535) (lf 7047274535))) (node (node (lf 80999653353768227677749252) (lf 89620398800920) (lf 1107994370991112228) (lf 80999653353768227677749252)) (node (lf 90673421238057828838834188) (lf 8264952076524132401176) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309182611) (lf 936833943771676680) (lf 16309182611) (lf 16309182611)) (node (lf 140753462165712) (lf 7969660047360073564168) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 12013723795) (lf 783720897659125804) (lf 8707908152260916215888) (lf 12013723795)) (node (lf 103916265447573) (lf 963862689837924382) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287234073) (lf 1107970730014720014) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105537) (lf 9445777875628221857800) (lf 2105537) (lf 2105537))) (node (node (lf 48929945329673) (lf 116559171977292) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056347) (lf 954868685393788992) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 137999715532836) (lf 1843297) (lf 1843297)) (node (lf 3457327) (lf 738671705970737172) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 13289062456) (lf 2617434119)) (node (lf 1368103) (lf 98965710602256) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 116560312827956) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 138004280164456) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1171471) (lf 810737553593761820) (lf 1044942872669356080) (lf 1171471)) (node (lf 26941189316623) (lf 6641539521041959993372) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726246480931749908) (lf 16845471756) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13724904574675183108148) (lf 118756383326216) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235091) (lf 11544059948) (lf 117108257235091) (lf 117108257235091)) (node (lf 7986421783) (lf 8264925058224903012382) (lf 7986421783) (lf 7986421783)) (node (lf 761931) (lf 1071941933398343700) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 135249326424076) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007049) (lf 14227767363) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 1008923975550238806) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 1107975678689460260) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522875) (lf 9002983966861419020308) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205143287027277830) (lf 3383707) (lf 13960265808) (lf 9740205143287027277830)) (node (lf 128104447402121) (lf 5829873772398985314328) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827885064449117683724) (lf 116553870311496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 1130538760359821392) (lf 16040943819) (lf 16040943819))) (node (node (lf 783713206245908618) (lf 13087506460) (lf 9445669815625443835960) (lf 783713206245908618)) (node (lf 1071961176664227982) (lf 6420241642551826022428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002017000365523092) (lf 1044920335097200652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001689) (lf 1152996279987863560) (lf 17249001689) (lf 17249001689))) (node (node (lf 7822230220957885309074) (lf 98966985867316) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973658265) (lf 963857187447832606) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826971) (lf 1130534358420930582) (lf 1826971) (lf 1826971)) (node (lf 3424537) (lf 91268994875406) (lf 3424537) (lf 3424537))) (node (node (lf 10478020865789331144716) (lf 7822104113566684741648) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 70922862567473) (lf 864785691287486508) (lf 70922862567473) (lf 70922862567473)) (node (lf 1892547) (lf 1130533259983028262) (lf 1892547) (lf 1892547)) (node (lf 3440973) (lf 828744798566744086) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 1106053) (lf 3408207) (lf 9445561710542689075222) (lf 1106053)) (node (lf 121506572181645) (lf 6641530507245635469328) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601584) (lf 954857684640268332) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1990851) (lf 138001057775664) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432581) (lf 774698305241579536) (lf 16376184948) (lf 84122371432581)) (node (lf 828755251310133384) (lf 7895909108658213191704) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449747471) (lf 963886874261880908) (lf 7449747471) (lf 7449747471)) (node (lf 7315693645) (lf 1130534362850115672) (lf 7315693645) (lf 7315693645))) (node (node (lf 26939175854093) (lf 864777994370547742) (lf 1153030369412382788) (lf 26939175854093)) (node (lf 1369121227842879504) (lf 7084333436405832597532) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12617996333166656897046) (lf 1130534357749841932) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 17248985321) (lf 8560117987306438590472) (lf 17248985321) (lf 17248985321))) (node (node (lf 2080579607) (lf 1008905283517022260) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 10603823134) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 16845684774) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 114358739402766) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3359067) (lf 107763145932836) (lf 872488965)) (node (lf 999903581552459918) (lf 783718703803252752) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 46734412161093) (lf 7896071250339426730030) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 1130511270958104632) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 9664225296) (lf 140753058660456) (lf 7453250302387237781643)) (node (lf 1417261) (lf 11275534360) (lf 1417261) (lf 1417261)) (node (lf 15034097808) (lf 738675560167014408) (lf 15034097808) (lf 15034097808)) (node (lf 17248936169) (lf 7969624018563054534664) (lf 17248936169) (lf 17248936169))) (node (node (lf 114908697059465) (lf 98967322124340) (lf 1044953874094162008) (lf 114908697059465)) (node (lf 64325255864341) (lf 10469572636) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 936833944174329870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 8560226073697495678984) (lf 2056435) (lf 2056435))) (node (node (lf 963853893275631750) (lf 12886237248) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548443) (lf 954858789789138990) (lf 1548443) (lf 1548443)) (node (lf 123160135106716) (lf 16846258284) (lf 123160135106716) (lf 123160135106716)) (node (lf 3211559) (lf 9932505108) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 140748629475366) (lf 13221601413)) (node (lf 95119098552453) (lf 7084333429808762830864) (lf 95119098552453) (lf 95119098552453)) (node (lf 126457193447558) (lf 8265006135112823734324) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638257831) (lf 1130533261996294212) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049483) (lf 954852741401444376) (lf 1153030367399116838) (lf 95118293049483)) (node (lf 130304812884109) (lf 83567984574488) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135158341) (lf 1130533257969762312) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 891795198718427144) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465171) (lf 864785697394393132) (lf 8781695132953935151192) (lf 29139004465171)) (node (lf 134702322458773) (lf 7084324430306089467934) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441764505) (lf 738675560972320788) (lf 119311441764505) (lf 119311441764505)) (node (lf 3219847) (lf 891790800940285964) (lf 3219847) (lf 3219847))) (node (node (lf 10330573028832560988180) (lf 123151745384515) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575901) (lf 116559507521608) (lf 4362575901) (lf 4362575901)) (node (lf 12987084341976450662480) (lf 138001998184484) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3375413) (lf 7231952420594004721684) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 130854232637496) (lf 10134610055)) (node (lf 127005338443943) (lf 105562780467216) (lf 127005338443943) (lf 127005338443943)) (node (lf 7181279307) (lf 12885491776) (lf 7181279307) (lf 7181279307)) (node (lf 15638257833) (lf 134153707413620) (lf 15638257833) (lf 15638257833))) (node (node (lf 81604190059559036492267526) (lf 85766739353628) (lf 1044953867785797680) (lf 81604190059559036492267526)) (node (lf 61026049810447) (lf 8264852999531353325596) (lf 61026049810447) (lf 61026049810447)) (node (lf 117112149942421) (lf 85221546786828) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443416757) (lf 140746616209416) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339658901) (lf 95668450983982) (lf 99516339658901) (lf 99516339658901)) (node (lf 11437512781245633052694) (lf 7896017198347805163550) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 679963) (lf 738675561106538518) (lf 679963) (lf 679963)) (node (lf 3195149) (lf 891820487754678284) (lf 3195149) (lf 3195149))) (node (node (lf 972878684850667656) (lf 15033172003) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592303) (lf 783720897994670124) (lf 4362592303) (lf 4362592303)) (node (lf 827427) (lf 882796796832153638) (lf 827427) (lf 827427)) (node (lf 3473729) (lf 101165136543766) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 8707745990788493377558) (lf 1597573)) (node (lf 990895282651873420) (lf 85771570872336) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151800) (lf 963864884029259820) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 16845946928) (lf 7852597349) (lf 7852597349))) (node (node (lf 6198790635083801870468) (lf 864780748316999696) (lf 127557308317776) (lf 6198790635083801870468)) (node (lf 1044936279962452104) (lf 6420178589958019465240) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1712209) (lf 117661971955796) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 1071984265065775208) (lf 15906726061) (lf 15906726061))) (node (node (lf 44533509398543) (lf 89620801486878) (lf 9445669822222513602628) (lf 44533509398543)) (node (lf 942131) (lf 7084360458003596869660) (lf 942131) (lf 942131)) (node (lf 122610110881991) (lf 698139315632504846) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443580601) (lf 8560172030501967134728) (lf 16443580601) (lf 16443580601))) (node (node (lf 2080563219) (lf 13087703092) (lf 2080563219) (lf 2080563219)) (node (lf 499755) (lf 123155906297886) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 12349300792) (lf 6510321741) (lf 6510321741)) (node (lf 3408159) (lf 130851414065166) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 127554355527716) (lf 1409392645)) (node (lf 352291) (lf 92368641032208) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 1008901980485648430) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 1130517868027969592) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888523) (lf 92369916723224) (lf 135255903092846) (lf 24740957888523)) (node (lf 26941055082509) (lf 94568200896536) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 137997836484616) (lf 5704933395) (lf 5704933395)) (node (lf 15906709713) (lf 7231763262812585050120) (lf 15906709713) (lf 15906709713))) (node (node (lf 114358941237388) (lf 116559508168788) (lf 1062977068696698984) (lf 114358941237388)) (node (lf 93091568025198314593337364) (lf 10469605404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603545) (lf 1044920335231418382) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711438234930479164) (lf 8560262102494514708488) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 13745439023113) (lf 13086851144) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 98967321378868) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 16846323828) (lf 6510338079) (lf 6510338079)) (node (lf 3326251) (lf 114359142055956) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 13959299120) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 8264925050528321617936) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 12080185396) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 1130537660042870852) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 10200834072) (lf 9445705834526858215462) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 10201169944) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610133) (lf 1130537656016338952) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 9445408580458776805384) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801155093) (lf 107213927022636) (lf 9445840978799563292776) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 7895981169550786134046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272277) (lf 882790749048438804) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 90169349013516) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462613) (lf 1597516) (lf 101715094462613) (lf 101715094462613)) (node (lf 499765) (lf 116559507521612) (lf 499765) (lf 499765)) (node (lf 141302345490641) (lf 1130531060825522212) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522869) (lf 8560117993903508357140) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 114362363281476) (lf 13355901063)) (node (lf 1035920284480454790) (lf 954842291477512208) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928551710789) (lf 12885524544) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908905) (lf 1130522267685158992) (lf 1908905) (lf 1908905))) (node (node (lf 96216999387271) (lf 107212853313564) (lf 8560172056890246201400) (lf 96216999387271)) (node (lf 91277957943850287122169870) (lf 810740302372831260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206597) (lf 1130511268005314572) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 9445471630853560107016) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136316053) (lf 1008901980485607470) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543157) (lf 864777994974527518) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 108862054252566) (lf 1810643) (lf 1810643)) (node (lf 3440913) (lf 972886380559138828) (lf 3440913) (lf 3440913))) (node (node (lf 253979) (lf 5756068777307456864272) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 95669054717996) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 936839992360697894) (lf 1892581) (lf 1892581)) (node (lf 3195205) (lf 127553416003606) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1044943975268286486) (lf 1597575)) (node (lf 10551960965571011592206) (lf 6641539514444890226704) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 123156845821996) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 127553751547952) (lf 7315693637) (lf 7315693637))) (node (node (lf 756688309946753158) (lf 89619861962768) (lf 140751448047696) (lf 756688309946753158)) (node (lf 7181033515) (lf 711652309108768792) (lf 7181033515) (lf 7181033515)) (node (lf 6510223433) (lf 1130480481410842632) (lf 6510223433) (lf 6510223433)) (node (lf 7449960495) (lf 1130537662861443182) (lf 7449960495) (lf 7449960495))) (node (node (lf 44533509398537) (lf 1008893184392585246) (lf 9076843027138708570180) (lf 44533509398537)) (node (lf 1089970077883973778) (lf 98966515908636) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 135804116164759) (lf 738675560569667598) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248755897) (lf 936857583271673864) (lf 17248755897) (lf 17248755897))) (node (node (lf 87421443301511) (lf 105564055633984) (lf 87421443301511) (lf 87421443301511)) (node (lf 516123) (lf 94569274867756) (lf 516123) (lf 516123)) (node (lf 761941) (lf 16845930564) (lf 761941) (lf 761941)) (node (lf 3522847) (lf 882783596853985294) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 11140464678) (lf 4630683653)) (node (lf 1400995) (lf 6420241635954756255760) (lf 1400995) (lf 1400995)) (node (lf 125358554259650) (lf 11677564974) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892455) (lf 108864805756996) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 810737553325326360) (lf 9445480653445977653284) (lf 42333143965709)) (node (lf 90671650296583557193433100) (lf 95667712540696) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14295916691) (lf 1130511267736879112) (lf 14295916691) (lf 14295916691)) (node (lf 140753462198504) (lf 81372987424776) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10134659219) (lf 1597608) (lf 1153052359779156078) (lf 10134659219)) (node (lf 101716973740181) (lf 783718704742776862) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287332425) (lf 1071941932995690510) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105473) (lf 9445705818034183798792) (lf 2105473) (lf 2105473))) (node (node (lf 48929945346057) (lf 589859) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056371) (lf 12080971828) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 747687708499165220) (lf 15101321431) (lf 15101321431)) (node (lf 3506477) (lf 134150351650836) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 16509747248) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 810727102864588816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 12080218164) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 118760544624728) (lf 1908841) (lf 1908841))) (node (node (lf 774704907479523466) (lf 734173611149213724) (lf 972878680487821360) (lf 774704907479523466)) (node (lf 26941189349415) (lf 123155503644696) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762089264516544363790356) (lf 698139315498287116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679221) (lf 107761266884616) (lf 7852679221) (lf 7852679221))) (node (node (lf 83418980840614172431630340) (lf 954857684640227372) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825623063) (lf 783713201413275678) (lf 3825623063) (lf 3825623063)) (node (lf 1008925627905638552) (lf 972862741596012564) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3514795) (lf 114358605185036) (lf 3514795) (lf 3514795))) (node (node (lf 101715094446217) (lf 1008922877850550356) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559221) (lf 963886879764824148) (lf 12953559221) (lf 12953559221)) (node (lf 141302345441489) (lf 1130534359360454692) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359035) (lf 972886381096009748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9739988966106397196292) (lf 3473789) (lf 134153572876356) (lf 9739988966106397196292)) (node (lf 128104447402149) (lf 116557896908816) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 8265105220901695832128) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1071971070926241872) (lf 16040960235) (lf 16040960235))) (node (node (lf 6420178585566483398790) (lf 1008895937198424092) (lf 1107994372333289528) (lf 6420178585566483398790)) (node (lf 1071961176664260774) (lf 963862689703706652) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8117540287063797563540) (lf 1130517865075179532) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896681) (lf 108860778348552) (lf 16577896681) (lf 16577896681))) (node (node (lf 117110136283269) (lf 864790095440904244) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288703145) (lf 105563719991326) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 972862741730230294) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 82472901722126) (lf 3277077) (lf 3277077))) (node (node (lf 1269907) (lf 7084234350616960499728) (lf 1269907) (lf 1269907)) (node (lf 105565935485086) (lf 7822230229749414133804) (lf 105565935485086) (lf 105565935485086)) (node (lf 1876131) (lf 1044926383417786406) (lf 1876131) (lf 1876131)) (node (lf 3457353) (lf 140747555733526) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 8707836062781040951318) (lf 1335443)) (node (lf 105014031999119) (lf 7822131135164449013776) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 98967723868206) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 134150821412912) (lf 6778560549) (lf 6778560549))) (node (node (lf 80396297311661228071944203) (lf 954842291477438480) (lf 135254426697816) (lf 80396297311661228071944203)) (node (lf 15772000427) (lf 86871619387416) (lf 15772000427) (lf 15772000427)) (node (lf 44535388905489) (lf 698140414741495816) (lf 44535388905489) (lf 44535388905489)) (node (lf 131407344877742) (lf 76974940848136) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10035389090457605750792) (lf 94569275613228) (lf 972891882009591888) (lf 10035389090457605750792)) (node (lf 64324987412517) (lf 8265006121918684200988) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191327264458147414166) (lf 882790748645785614) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153056760913395896) (lf 1098987169857306632) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 118208171532423) (lf 954870336271843392) (lf 118208171532423) (lf 118208171532423)) (node (lf 11584834534455200006170) (lf 11544100908) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761885) (lf 16846028880) (lf 761885) (lf 761885)) (node (lf 3260709) (lf 1044943974731415566) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 118758396592166) (lf 11074084997)) (node (lf 10773348927599370608674) (lf 774698305845559312) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026937276495052932) (lf 123156980039726) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927719) (lf 972885282054144068) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017446539126980612) (lf 83567716098072) (lf 1153030367264899108) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 98966247473176) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8929188018558074372242) (lf 1130517864806744072) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753327947984) (lf 8707529810309797806088) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 14161207443) (lf 878297596391964716) (lf 9076843033735778336848) (lf 14161207443)) (node (lf 101716973625493) (lf 1008898686111711262) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438565912) (lf 1152999578522574862) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17248821441) (lf 9003074032256896827400) (lf 17248821441) (lf 17248821441))) (node (node (lf 48932092846101) (lf 116553870311491) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150015983770) (lf 963875884648546368) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106390194929471084095537232) (lf 1130504672546062372) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3178801) (lf 7231862348601457147924) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 114361557975096) (lf 9597689991)) (node (lf 3154436103) (lf 864770298124697616) (lf 3154436103) (lf 3154436103)) (node (lf 57730333745161) (lf 117659824472116) (lf 57730333745161) (lf 57730333745161)) (node (lf 197919140266056) (lf 129755660902508) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 25840603766799) (lf 864780749122306076) (lf 118760544075824) (lf 25840603766799)) (node (lf 61026184060967) (lf 7084261378811794538524) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400518164) (lf 738675560435449868) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662549) (lf 127552476479496) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339626131) (lf 11543273516) (lf 99516339626131) (lf 99516339626131)) (node (lf 7986274327) (lf 95668115193886) (lf 7986274327) (lf 7986274327)) (node (lf 761883) (lf 1130534358286712852) (lf 761883) (lf 761883)) (node (lf 3227913) (lf 140746884644876) (lf 3227913) (lf 3227913))) (node (node (lf 828746454143238280) (lf 14228676692) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 14362673238) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 1130538757407031332) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 9445705824631253565460) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143287027277828) (lf 734170311808974864) (lf 14497136728) (lf 9740205143287027277828)) (node (lf 101716168319113) (lf 6420169582758764707864) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947084) (lf 622664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 1044953871208480856) (lf 16040943787) (lf 16040943787))) (node (node (lf 783713206245908614) (lf 774708756708950046) (lf 936857587298205764) (lf 783713206245908614)) (node (lf 35737416622125) (lf 6641602571436743295004) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834291348) (lf 1130531059214909452) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249001657) (lf 7231952413996934955016) (lf 17249001657) (lf 17249001657))) (node (node (lf 7822230218758660702340) (lf 98961147322420) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 10603790366) (lf 12416622761) (lf 12416622761)) (node (lf 1728715) (lf 1098963531296833558) (lf 1728715) (lf 1728715)) (node (lf 3522841) (lf 9529851918) (lf 3522841) (lf 3522841))) (node (node (lf 10478164998020038606868) (lf 83572547584016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 70922862534705) (lf 7896071249239915102252) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892515) (lf 1071947981182058534) (lf 1892515) (lf 1892515)) (node (lf 3457357) (lf 108861717872662) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p35873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f620e843ca56b169410552b38afe15e428e47bf87660bd23d2c7bf0f494aa620e92a8a56319c434652af868605f2956c5fd0bfe008a955c41f0c424aa6023843a908721b442185ec80ff08d4137407d80fa000403f52a7882e00b421952a3883a4a8a91cc7830f1d1fbe91c87eea54b08140c052a3809610f28fec64723f94a8616e8262a53f0b54080484f908e196a3d6c84f0f594a7632486f30a23180434f450d8a2214342c4529b85be098a292c4170c36132c21945238a4615dc292529980e2475294bc4b50a414a56362862f0c154a4e2668432a52318bc275922ca2ef10748bb484f8fbe213c32c476190661d82947c1d500c2025290ec03b0246496a433c22b24391dae11682dd04c6039c3d488670ed54a36005800703414a2e00381a28887107c2215289850a025a1a9c06b088d0d3e1a983a3069d4a1e2d085b70bb546e603891b8a50b06642dd8520a50705a42d284f8a503144c221527f8e722f820d4c1a91f5206f483041a9837607047d841a58352004c0d2527d9d6e3b8c1948ed0a4f708cc0228252a4f30fa42d7855ca4ef04dc0bc52758b3602e4907868b057649ce43b87b590be1ed23dcc7ed0f7149c6319825aa4df139c2c44227874e0e842dc8226a4db04dc0d1526b8e761782934c7fb10e6201a933c7df109d09061158031056a0902932c13702fd498e1c292618e7a026292fc69f0d71497605080f6a4b7028406a525582c24952138c2350ca209c292cc3f1238d10fe20e85a1087d178e1c280988bc3178c2b685e08fbb0e7c3f687dc8fab21a43ea5257883a18bc21f85a509e6455a92ac5a522ad494e16582d3053a034a107c1f3041d49461c2840aa49f16e42ed524d8142034a925c1f903e6034a431c84910da218a924c0a101f1491e11b829d004549161f8840a90cb1e7c42ec85d10c9490e1d383b90591490611a864d0c1548fe07f875aa47b04fc28684bea47701e43cdc79b247321b43ae484b90961f0e43387c2a46f196c131923581fe211a3dfc86b0f7d48ce22e8cba9ac338d41918d60a4631354917c875102721a4409522d883a010421e522b8c161c9c365858890e30f9c201475190e21d4441b85c2a4530f1c20252278b221cb2218c417086148961158240a4470184048522185120a3c13280908d8f1c9c363521f882e184422784308d8f1b1c2c4521d8646184c01a8242a4371844229865ca43304dc0bd521788ca163c23d40db833216ec11440d781ae002406d5215894204722aec55d0b85484e0f783ed030e0862908c1ef07de039410d51f587ce47d2907c3d30d161cca906c3c90b2216ac905c5c50abb101c241c83d107e1fa2112c1f5044911f623e855d090510562c685370b7d104e3a98790830707b42e184cf03fd05f60be800b0305026620a83a10825025e04c8007012d48260258438a40f12ec01080130a42147c32784468e8f1d743a2c0050e8e1d12902c67d08d9480e05180d4889701bc225520190721df6434877c8897107c28d864f089547fe3128436a3fb08d413d826e89df0444277904ca3f7184c1204449883e1122277c11100ae01448ea903689cb13942778588a3f318e432f51f78dce1c828fac3c9080d111620f8444a3e71074119804d004547c68f5865ca3df0a6c16451ed9a7234dc2c451eba3ce21228f4c633009a10ea3f8c8330fe1479e436879aa3cb0dbc55044458a2a11123d1c64523c1112628a84488e9f1d3c3d140a783f2029a412c85d1049478e20f8444a3c3107c22351df8c96477632982f6a3ab107c8ea51dba35234728e5c24700451d663cb85c50eb221023c6d1cb0f19476624591d78eaa1e4a8eac653088d474e328826ea3a308d413851cf826e06828afc5a322bd47361f0820ca39721f441a51c982e60584011416d82ba05b401151c785360bea106c5a50419471620f844aa387107c329844aa38308d43298270a37f0f6c20851bd870a0e1c55351b583e646d2402c87d10091dde42e877690af219c42b47cf8eb21f3a8ddc86d0fdd46e6329826e903721f440d48098f0620da3aac75510111ece43987b2a36f45b441b481f903621f443747538ea6207a8dac3db041d46ce3f888330f41208e1ec91988a8315043f7886d104546c63e588690f0946be0cc81e6a35b19748d5c7ef10da21228d4c1f503f203e28d3c7cb10d221d28d2c29b05ed468e3c48878a34302a43419198a33f0f64205519d86f2458a8cdc23704720efa8ccc29b059d465e1d282f6a2fb0f948be5195a30a10128c9c7550ee204728c8c7e30f0721cc3c14773a30a100a3abc7570ee5463e122918d87ba0b223e4c8730f91462e21084230b1114262558508a3130a6c1ee83bea30f07b42cf81fea30b45b43f1518387be46060b391569437039450d517f841e082c1ef817ea2fb0c2c1b2517b8b3e1cc28bcc16f03d145de317843ca2eb1e6407fc86b0f4903f607e801101fd1fae3ac87ea8f7b217c3de47bb90fa1eea8b9c137004545c60fa8226a2df12d427c516d90e621c28b5c7e122d321f43c64795907e1e528b3c0a9059d45961bb916387ae102a8b0c3dd0595457e1f0820e8f131d5c3c4515d83da02d4100915b823a1e0c439876ca2b316b42e2420d83e605a4106515783e608328aac1ed0b260f1c0ff45c983de16bc1f482188b8f17242ac85c6a2a70dcc204c3e50811) (ReplayFast.packedGroup 6 0xb8c17487b18fae1ec415d53a5805211549a753a3808a095a3cdc61d065201dc3cd8242a70f01249c353a18b7645c29cfc13101ad1b263648316a54b010c952539d808e10e29cdc61326dd499e3199266a7334c6c03c53978c26143a98dc76126354e56309863923e24dba96bc02700a64b5a9c9c137067e05fa9c8c2732371470e28a91c2a4cf013421e450fa4ce01e2285c50f0a1616229c7c4ed24114e3631292a889e7012c279538b88fe4e263ff87daa68f09dc9a3529b8c7e4a6a9c3c2810c4e4e1619f8258a70701c43d153818c7e20ba9bdc32526f54dfe03787a2a6fb19141a953778c7e009c0829376a6f7187412153798c7e015c086937785d64dd603c923f04c54dce329826ca6e3018c04a522383aa488a8d6d1ad08614dbe01882af24494db601b832304854dae01f8283251d4da628a9300a6cf13649b2c81310194d8e8f5865e90970c1c425865ea6c315b4290535f8bde47829aec3dd23314d6e0ca8140a6b34bac35c535780c2074c04a53558c4e095a9a9d2eb0f461ae29a8c0390c3e4d3c19187f30e9e090a9a7c4cd08654d3637384faa697187c91291b308654d268f8882aa68f191c03f53458c6609629a1c3ad059d4d063198256a67f0194049533d90ce4cee8f388490cb14ce60208092a66f0db40f153358072184c32d884923ce4894153921ca667184c32e52358c7a48d2998c019034d4cbe17992fb8c9a4742439c2f310e513a697d921e89c713a4271532d8b864cae3b28836a64b0a8c30550bd83b24c927fcd0bd1ff14ca61f98410a64f1b9c27a5325898205ea991c3a5041d4c861f8840ea46b48d495046618cc24a8298fd1bb263b212432f531b909a197a330c0ff0cc1486e8dd884924354c66307865ca43f00cc90f53178c3610ca98ac18d030e2df2989c61110894c46020930f8c4a10ea986c3db22ad4c2e1f98220a6130c440a050bd8a0642f2983c43b087218bc27c4661908e197e33085e50cbd4c162dc8222a6074c0481444f389e645da980c06523c54bfe032886ca5fb37146e38588a5f746ac9495235a46a4a4a969d2930c2200dc42491bb08654a8602d92d2a52b18f413152938c22196a93ac64b2389487e239921ea46f1c943628722a42f18ac21d520d8cda1c0438686d10c15218e31d86c10cb2218c36e51fb8186008a8bfc5b922e145f639f8098a2bb168c105487d8aee13e2439c64d04d91dde3068658800b1ddc002486d8c8a47120c1c59303051b1e8c586c690d7017c8f0476b80b61daa434c7392419217e0f9917e90a30f448ae48458c7a48da41fc60d0cb520f631e865e90670f4c93a483180a64b4a417c057254120b620e9294905708ac8fd48298926485a0ffc1ed03fd08560f78214843707bc10d423f845608fa11ec22b0479090e1158242840307b4100420383da080a0fec1ed03f910b620b842c885f105c2174435882e10d2413c36f22f908760f7821c843307bc10c421783de085a131c22d04c51fb622992928f2f1fb43cb478b8fda1e2a3bfc7ed0efd1dd63f687748f5f20fc3d74817907e20f2400c83f102d1f7e41f880085331f7c14c47638fbe1d8a3a6c8330e991ffe42f87fe8fef217c3fb477190be1dc23e5c8690f951d9643987648e9721cc3a547fb90e61fea3ecc87d0fb1027e43e809e8fa321f43e8476790da1d9a259c86b09651d0e43587428ceb214433a45ed908a17b22b5c8310ad52036415856a8fb720b42b547d9904e15aa3d7c82f0ad51d96414856a89672034259439f8fb60e7a3a5c7d9073d0a663d78298813f1d9404f40058e9600123a4c74900091d0e3a180048e9b1d3400252b583e64ad297cc64b0885493e2d1924ea50f150c943528983ba4a221a9c41f06a549c6119927084831864120523d884648f206dc1f501b548162109204a42316d49085209883a4822222c06f088947fe20e91fe889301bc224515f83e6457a0a0c1f702811b4639386d084db08d4136426b846a09aa236c42108d908260f98208841707cc105421183e6084212dc23304b50966119825884ab08cc12a42578466095a134c23504d110e620e84388d031ca4340431784720c5a25fc423097d094e1198252844707d4111422983ea08a2110c1f5044145ee1ea917a8877107421d4437883a10da8fec06d23f94bde03891c0a3d310748f452f58326008a971c45325c54bce2d2817e85a71b1437942cd859a0e9416952f18286078a949c03725254bbe0bc801901a14bb603292eb8c964782974c62b255109be11a864d04dd4b9e41b85c0a5cb15bc28e5237845a0b7c91b52e3806e486c8d59292a5c348d432e52df846a194413551d3846a474a940c64f25014b7641b881190e62042949c4170c224a4a96dd19108011b1e3638589027e12fa96cc071238549be09d858889e313c49374433882e10ca96bc10500f14b560368270a53708b494d52d38c7a4a82968c0a30b114b3e03591c4a59b184431c865aa597044403c52678ec6499c32d52c9a4ce1d8a3f7c7ef00f54af60eb92bca58f48fc03b44e389c61622962c645088f107c032844690ab21b442a52c38c36134c36e476990d61da2958c2b30c2e11dc95852c18f4a0c1a95fc1d9257b00f404a52bb8c4a4ae627692a28faf21f43eb839ea54308b495052b783b200f404851b9846a46e227fc1cd012913ee27d856f09fd)) (q (ReplayFast.packedGroup 6 0x8a6e8c93f03f207d408081f703f2459411a8023083a53ea680cdd129ce34026e8c2af056637428b2d16505c20b746ff51658b0e15f42ba85831a360b7c8f64e1983f207d40804953874e0ee41678e1912a6339a405c3a707720b3c4058e1919ce397c4a9cdbb056a07dc0fc895308ee53d47044e5f83ee07e41198023083e38324a7cde705ba347a47fc1f703f223fa405ce5f03ee07e440582b10566337c11994e4924307e40fa810123520b540819374920748fc03c48ff84ae08cc2fa802290170e9c1dc82cf29de397ca7b88ff12a653e424780dd0d2a07dc1d781f903ea253ca7f8233004617d4481892104b616d42329165091a252c40583e90f2e086aa7fc1f703f2540401194ff1241540648f94ff8d520a2aa7ec3e90809254e0fb81f912a2254c01154f9a9f211d42388ceca9f333d423b8e3a929f07dc0fc94f329fa008c4a994f9129d53f64a8894d29f312446ce48ff877207dc1d781f903ea0bd449f94fb004623fca7c8950a9f707d44a9890329f3039468f847719a953de0fc81f729eb107401185f7087553ce09391a89cbf07dc0fc94ed004617fc8f08e5ea9e3049c07b54ef83ee07e411a8023083e53a472f450f8c22143aa76c41f1cbd53ae99d882aa9d3107c20e8cf10566254c23b8e36927f07dc0fc893f1276008aa73c2b119bd5396011841f19e133ae08191a884ab07e40fb91f319da009401f8049192a335c22b92d30cb6134c4268d090ec218c4a7181bb19d609cc12a54e383f207d403e93c1020603e466a425586820952a70c0bb0401537e0b7837d03c9537634e91e0a9b70e2433781e500920a3aa6cc4930b1e02ec10093df298d535e39c8591232a1ccaa6ac7d50fc9534e11b823505e953462d280a5014216241d4820ea99f164ca05534d82ee4d32a66c19d033e008aa65c3472941532615082faa98f163ca3454c58b5631e2a61c5bb0332088aa60c48b0eaa2082a5fc5bb03320892a5ec593296152ee2c994b11012170aa5cc49b0b5a52de2c994b1296b20242e254b38afe15e4290438f84360afe3c685c285730afc1c782b8a933151ca4c54b187a202d410051198b5e2dda887c4511e013cf6228844f1e793c568878f1508ba4462a57c4c7090152b605480dd025d52ae2cb86db0e6a48bca5254a98cf211b2a53c5b70a92176aa52c4ab0a5e1362a51c59b27ae51daa4ec3c505fe5272a50c63104b50bf6132828685f30bf41d682f8a93f05a495a548387be520a907c58f2826483aa4ec2930575526e25587d8a93305a427b54978b46460aa4ac73b0bb9524e1f882f6a92302a4104548f85260c04419548d8db60cbaa45c4bb028152261f883db070e1cfc207548787ae0de4207548580d209a2a31d46310e9520e0b38208a84f050ca13548187e246729f7c3d127de1b6c3c5887b28ed51fe2cd873285530aa4195547d80da473aa3dc37b081d51e61c68360a7cf1d2c3e98360863b1cdc04c4203863a080a8d3d1a7065920062d093e68f9b0cbc3e387cd0fae20042b384d8a8ef1a2c2cd8734a8eb166c90754738db65112a38c393065d51be046838928db19bc147546b8286135aa34c46508fd519e2aa85dca8cb12942ef546390261362a30c74d0bd9517e348868f0c1551762a7941ea8031cf4a00545b879e1b6c3985459848a0c441a4543787c20334104815902ca02040469247286d4bc60c292f0a8ab032ca2a54578aaa507aa2ac0c50045514e2528132a8a318ac21e47af8f5e21e2201c403289f4614399541f8e76507aa26c46508f1512e39b941ea89305bc27c54478b46457c8ab8043018e05640115445879e502439854438faa1e42a20c62f087550fe2d19156a8730f84a1c543d896e0502a1dc78b103150e62d193d4a86f033410482cf05920594a1954118b6a5042a1ac2c9286718b412c543187aa167c3418732a85f059c1a6542d848a0d2aa15c3d927f550a625a851ea84f1b4c1a65425819a0822a11c73d282950861c3917ca83f12942f0541d8b6e152c2ee541b82de0d32a0cc1430699505e042828ea82b0e1c04c541390f2205c2df541181ca08728ebd1d709194fae1fa93eaa81f193c221540d8d060b3aa05c14b03fd50268d3832ea80f0ecc16554058e7e5002a01c17522ad50061bd8098a7ff204c26a53fd8b6e15242ee53fb87e210429fcc3f105f54fde2d1930ca7eb1cfc9f6431f863e0af29f3c5b727cd4fce2d884ab271211e29f8d3df08f54fbe1e585950176055410153ed8a9e4fa29f5c0f122fd4fa62d085dca7cf150c2ee53e58e7e178a9f1c0f105f509ae323826aa7c34f4c0e153df8ffe1e1a9eec64f088d4f6e3ef8878a7b311b42c453d790ee1ffc23f53d5819a083a9e9c7830ef54f4627c84f5279f012c90b53b580924ed29e6c04904a54f2e2d191b4a793168c10753c780de478a90ac0b901be0c0410d9215278b1dc43c953c38c3e4dba9e0c053021601da9dfc03926f646cc29253bd808606040f982070b1145ce0339172a77704dc8f953b9a6de044491d413982720c5a9dbc069265d4ed609d8178a76700ac088923b27354ec603d84ef00f94ebe03592ea8fdf1fbc29253ad826628ba98bc4d3262d4eae31992a890e701a443953a98c7a1972952c043254a06048cd91faa74f0f6c20542e98c2600ac029875d0eb6479c07f882b048620c494a830b0796) (q (ReplayFast.packedGroup 6 0x330420f9281088a47846688c9f0ca60d7c655497183f207dc8f982331b160ee41d7845f08ae38fc6768e491c6e009c088841f004601246a78c9d05f6347c04d805305c211146b694dd026a25d44b88746993b0ee41d781f903ea04048ee835298971d7403b4b2380a6015469584491a212c268ea828a935f53c46b64255a75e04b2027cd8b1946013c1208b09193a09544d785870afa15d42c192fd27664e5402b80531cc637ac9978d22935f07dc0fc91f31c6e394c119802703ee07cc0fc921f08e61fcc4d78bc516461d8c011824b27620124625814b1aa1095665182411b16013c5848c9d004e07dc0f985750b0607e420f82551cda33346e4823323e6008c71f8049243e11cc27b8d570fe62c8c63e814d0ec64ec2666d3b3272a015c0298e851be6215469542558482362c0278ca3161232746178ccd1b022c241208d8b1946013c64e8cd9185e333420f81f703f208cc8f98023009209547248d4f23f2009c424884d23761d849d894dd035a53c46854255883e009c12a8849109a46ec3b08d67243e4ec4a6e81ad29e235ca12ad2cd252618dc31d82551d313366617931b19b1359e0fb81f9046647cc01180491aaa487c6a74d0b83ee07e46b38d7323e6487c6b64cd9804e4ec496b8079035a015c02a94f11ad221546884ccd804e0abc9cd93b30f3a1e8402980550f861d8418393b105aa06b4a788e191a2132766178cf919e2327466f802b2636538c03c81ad00aa32c264eccf1083e07dc0fc82330c5a47cc0118ced004a012466b8c9d29c653740d68cb1a9e2336264ec75d0ec246ec4269317259a4a4c6848d050c7618f433b8d0b19c61b149204c2f822e044467a4b099b32328c32b82410d4a362c3418b092352362c1dc83af05f6306452491c122c93066085811119a92c260fa83b903e60ebc0fc84a523c24ab432982f7020245945848ba3185e30b4145824b048e30645f383cd29b1095628991c4809f362c0fb81f9009e095464a8cb523e6327465342559b160954676865f0222009c424884d23ce1d849cd93b100f237040e080571c4a38dc9c88de684ab362c0fb81f303f247cc12a8cdf0c2600ac32f8849109a479c3b0824329c60c640d681b7037a336466b804b24ed095664e81f903ee47cc98d802703ee07d49d881ad036e095264ed36327350d1e03e93b1022e33d2027cd8b263632741a3931f005a184421287ed086614942608d8f1afe04449d88079035a013c02b81f31c024abc6a5404f9afe4ec40db81ad03ee07e411a8cb104e633346a8804f29ed33360f981f5199935fe0f98cd71a120d0c0be81ad039e01ec02a8cd8996307cc0fa93b1035a06dc6588ccda8fa05f41a18d7e996346e46a84c9d868e32546588c9d0c6e18e431d863d1992334465591d323a24edc13982d51932329c08382af10953276019861103ee07cc32e92e3109232748dd91e7086614949e184c1199a329c1a1804903010d1e30881f703e64c7432e92e3109221348dd91e70ec253d464a8c9d00664f0c2198525194e13046668049068e060298ed31d0c7a07dc0fc91bb23ce1fb432f884d0ec253d464a8cb9195632749e18235194e0124a7bc41f004553d601681c12762538aa78c1f703ea14540d154ef8c761972a76c24f059113a622784e8a55b07dc0fc92aca9d317e434954e78d5e09061208d8aa9cb04542398a3e848309046d254dd80aa06bc03b53c1a5d638da958c09b020e02fa120d2b104814e9632694dd04d94ac69758d989caf2e64675c089147e04546ce49539ca6116c72b485583f207d417981009017479c3e0424187720ebc12082f705f60b54405802510aa34044a98619244a1e743e1830707720ebc67582fa90ab0ee41d7824105ee0bec0fc81f510aa040c07c485585aa21526e8d28d1ad921560fc81f723e64ac442a8dd11cc54ac66e88cf090ab0acc18387c110aa4ac471b8dd18ca60d4a4a9c5870afa15d42c189531ba14dd60fb81f5035a06bc12ac1a11acd090612a82411b013a462d7838e9ba30d4c97e49538ca63712120c95304aa36a468082410f3a1f0c58181f903ea0404689495392a6202c12a8da91a02009466f8c950c3248943cc80ff1ba2338c72fc0572535374697b8cf092a7254c66d4be983f207d4a784953901601041d383b9059e09546d486711a0207e40fa89530c3209043ce88570f864ac434694f9160653c468f4b0385c2041c1834953808207e40fa8dc108ee2fa45cc82e1011203dc68b4859820247b212acda903f207dc8f9880b009200fc01283a707720b3c42c8b0319da325466b861712a6338c13686370c8e095467e4b0385662c0c23b8c1096070acc5818de704da194c71b4b0385be2e4242cc049007e07e40fb91f3004a092c6e882b310b232d40888b031bce37ee16f863f00ae0c1c3d28262960707e40fb91f325ee38da42cc2b303e611dc30b92b117d22c0c5fa885905be1fc4218843502aa352c64e827708ae356a6e8c049007e07e40fb91f3004a33b464a8cd70c2e254c671827719fa18e412a495383f207d416f863f00ae098c3d387ab23761d849d28cf9020233549e08cf1035e111466c480b9b4a0e9c1dc82cf03f207dc4058233004653a472f480b90160e9c1dc82cf03ee0ebc0fc89531a02374417b823512c2008a6e8cd0103ee07e449f8dd11d220b7c6fd823529da) (ReplayFast.packedGroup 6 0x90405e86af19b607e40fb80bf0046107c1208003017a02bc6c583a7075e04bc35286b104da09e413a840d085e05244a5426d877207cc1d782f717d2459446d893f017625aa097ccdb03f207dc05f80230482000c05e80af1b160ee41d382a7059209d4097841f1cb504be20f83b9075e1a9417b8be91bd6348c73192a10f4a2c0a05fc241000602f46c583b9075e08d435282f717d245944b940af817a000c6c583b9074e02bc11982c9123e02fc15794f3046a338c1d794d319aa0b7449140bf8bfe08cc3e040af800602bc05f8d8b025e336c157939b0f3a1f0c6cc92eb193a36a45818d12825f00fc6c040af83f207dc05740bf9b42539c05ec0bf017a193403f8003017e08d40978cf51b160ee40fb83a703f209e413a82c910d609b4011841f1ca509b68158e2d074e07cc1da803d011235541a48ceb06462bfc05b8a38825f000c05f82350c36362c1dc81f7074e07cc1da81f919b60454097827d04f209d4164826d083e008c01e808901160d241a38873089e03046a78a0513e6052c51c48739c86373415794e484db09b472d474fa36610c2136c5870afa15d42c18e37243e1fcc3a7939b25f904be00180bf046a186c136894f025e113c71b412f929e02fc00182350c3638dc0fc81f7017e08d447f80231b1602f44398cdb022a11cc097889a91ff253c6c5826d017e000c11a861b19b60ee41d3803f059223fc90f87f30e9e4e6c6e2494f817e4e9405e48ff807e03045cb426d848202fc00182350c3602f43508d8b19b60ee40fb83a703f2390c2398e5b083e008c01f82c91b9a0abc72b40bd9b16000c05f80bd04ea47542178d8b000602fc11a861b04da02f41d383b904ea0b244a78cf51c7639dc738902b278618e4308933a817b367400180bf046a07dc0fc80bd1b16000c05f826d11fe08d430d83b9074e0b244a7d1d519e238dc2398c05089e396a47fc2a7129e00fc47f495399fa0abc6e6494fa37210ba435ccf5055e40aa060c0c119d909b61dc83af017e191c001827d04da0bec4358d988bcf053ca5541499b660ffc6c740bf817e052405f93af1b3110be2c3857d0aea160c67882af25f902fe05f8d9d0006362c12085e7085e459435087c510b24e6c3d087f11276487c4a7493b8c56010421d48599a5e0b746fb47c59b6e0b7468b442f9b16179c1d783b905ea0e9c05f82c9085e17fc49d82af0f8347846e2442f9b3a362c2f38115075e0ee417a800303ee07e403b842f00451d9e51b80891721186e0fb81f9083a010401145e7875e0ee417a8d9d0006362c6788ce319aa043c16e842f09d74ab48f0442f885e292c2488a48885f02245d1849117490d1e5348a0b017628f211eca03145e02ec512414987720ebc4b840c1855e370205fc1f903ee08cc00180bd807e02be0118077883e3662001cb091962000c729404f864a2e4a001c0771962000c71b847319e1000e03b80af018212446c58b09185e013c6588e5b0482161c1dc81f70afa0ebc2ba858303f207d420e91f30d4233c497e8e63055e02fc24387c10f8a348c3b391e70ec2040411e8079068e0bdc0018235017a008c0a5804b1aa103060fb81f912ca47cc4b4407780ee02be6588cb880ef09046c5804f161232c472d858703ee15f42ba858303f230bc057845112a633c471b92bb23e6354497e82af00ee02fc3508e62817f07e40fa8b03060e4a7c6914077804e1f043e2876723ce1d8405f80c1047a000c0a58076815f32c467880af02920e9c1dc823b059230120a4ccb10b0e15f42ba858325fa02bc0138d8b161230bc120804f1962396c5e282771bd6015c03c875d0eb61d9c07f92b1253609dc3508587077215f41d785750b0607e40fa82f710b102be217875b01fe1d746c582af004e09040278cb11cb632d48dd82af054e07dc0f981f91b8a47cc71b86a1082e10c473185e70c364a6c7338deb09d609dc6a88af3015e052265acd8b161230bc0278cb11cb6015c6f58dc504ee4eb2217cd8b055e0a9c5848c2f009e32c472d842f00ae01546f58dc51ade09dc47f91fd009238a46a881bb00f910be6c58027161230bc03c4149a3761d140a4842e9963013c3d18da0995738940e08e3e994f01e491f929a992b015c963929a983739dc2288e48983304ac5134b09809e539c6d041db83ee07cc024833f03b605e24b8c2f71c3125a6013802d19d92596015802719bd13ae02494ca809f090427586a5009d24e69758cb908ae4f02027c24109d619dc02783b903ee0e9c0fc879b0c5647cc16486928f371e6c22b845d1c751e6e65e844f196913ae0278d8b04820ee41d389710592325422f8457127233e466f8ced19e200ac31593cf086e327466b84eb1832335468480530f3606b40d78cb09273327c6d48c9d12d224e46e489651a5525a66e089651a3d24e664e83a7076a18ac90b804b086e13ac1a889391a8e343c4b2c2af2736202c581493987720ebc64e82fb0222009c32b81f312720abc68b809b00a60b844b480bb183625940a58c4a92d32c2457649658176051c4b289690e8924e60888027194e1d9c8f3939b1a2e026c02982e1017a24e449e8be3028e1d12653c111004e1d743e094dd16060c1c68891c322c9327e2c3857d0aea160c97e8c9f1cc532564b88d8b192a33246538c9f8c72184c99d939a92e3013c0fb81f923e625c465a84531972)))) (q (q (ReplayFast.packedGroup 6 0x1eae03892ea8d8b042c693407d8182366420f85eb008a010c30883471b4a25ac03e8d55259a1a946ae407d9b32107c2f580c100860114308896b00e20d1c03981f300fa1d748f386c510aa039c815882b054e4e7a362c07107720ebc36282fb25ed1b1606e866080fb107c2f58043008a18444b5865300e201e403e8053037a2c8c42a8661a59a161e2c3857d0aea160c8f687ab1ced0d1e6cc80c1068e198400380470086011442588730d8a21543b186110cbe25ae00381f5109221348dd91e70ec210cc03c807d00aa06b43f9928d1a811fce51993748ec707d46e08d4f0c26392431c865b109a1d8403e94dd035a3742362c007008e21cc0228043083e36943b18dc11a9e347c309805300f21d743b091e7109a090c32d83290c7618e47268e510d8a39223b1c00710e60114021848f083e01cc6d281f30ec604c406b82a70fe61d743b091e7109a20ac96692931a8e18ec98b896a8fe701e40298d128ec707d43f9876300f201f40298055035a4a346884a33829e090a4b5cdd51bba3764362c6770d8a18a4920487383ea040c08b810d24923472425c661000e212c0818117021a476a425c0c10cc2010c00383471b32212c03c807d00ae01540d68d4b1ad253c40de8df29097030433080450086011c00683471b321d84426884b12d6015c439496b8ec221343ae91bb083e36946f388591a9619dc32593172526380431d86291c061b14305484b9b8236dc30893a88cc3366420f85eb068e03040f981f901b2492c15381030cc220ac3d0876100f220b602b8d848cc3492c0818da503f207cc06c82c5083e17ac6dd8db700ae01e43ad80ff106220b494a43479b32107c0608da503e607e4012802b068e17ac08b80d9054e0b146db8661109620b641682d510d525966e08d4f0c5a25ac162825b067e0a321a3c1f303f20d1a4a9c007235123fe15380d8905b07cc0fc826d1a2d0d1e01283468f5704948d44347805636ec136c2c501b103066d28003017a001c02880c1068e01a4416826d0f56338c01380790ec2213490b88588f57000c1a38069105a3694060826d0f5623fc0138cf091ff18f40018051000e02f46d280790eb61d8407f884d252a398c16f9217252638223d5c00300a202f470b8cfd1bee3a3c0138ca684db09b43d58e5a905b369400180c100a202f43528e5b19e2394c013845d27310d1e06083471cb6348c67887ab26364b5a3d5c45723d238da217c61108610d1e060800300a202f46d2896504da01e43ae91e71cb63834217882b1b8909b67068e5b19e2117472986a5193d039e3528da4818302f400180731b4a01c403580e705160304096834704d90306039800300e2039c14583af00d60ee417a8051000e36943529217018237dc6db8de119c61eac6f340c1800601440608e1d1d1e37546828e490f57115c9d940c192ca490c0018051017a23fc3d5876100f220b41758b91140a030422b8952940b385c22b8e0891ff18fc94d826303b70bac68e40e7800601ac038806f00a202f40398da5140a0a3407386a523d2076c70e8e091bc2347470b8ce708ae4dda0edc1db11fe34dc6978d1b2626347a47fca330eb61d8407f884d10b220c49c08e8e90b337dc6ff92cd1bcd076e8f48969105a216422b87a51bce35b40ed88311a9e1eac3b094dc90b320b44b48cfd1af237dc42c8e430136115457f482d9a5e115c68f40e780e6000c0388a05051a0ebc03583b905ea01bc0288007017a04b441688ff01ce34bc22e8d2681cf01cc6d28b0308ba1e6c22f8d7319ea37bca288e6d004e026c16e84ed01ce35543ad94dc960733f46bc8df710b239c4013809b08b62bfe0738e7f0eb6076ca6e8d5a91ff01ac037807100a22bfc67e8d791a5e37dc42c88fe95ff01c40358aff22ca292246dcd271ae633d46f78a33004e026c16e88da95ff00546d286770c5a005c325860b00d601bc038805115fe346c6888cd50c7a009c03c8761109a0d7c32d8d3d0c1e1b1469d4aff80e228cc3ad80ff25423612519d2d719b520b6001806b00e201bc00a8da51bc2347470b8ce71ad6384431e802708ba4de496b8e1d0eba1d8433b864b2376213490f835f1c12388c41693191c3d28165198e1719ce000c0358d1d00e23784028807315fe4ddc5028e1c95ff115c8f48e089467000c1d7806b077201c417a80bd00e628148b28c18940b000c0358da50d4a04b41a349f38d4a38424b5c04512d525c60e6808e92d718b41628256929f048c001493f800e00ec00148ff804e4b5c04d88db81ce1d6a44dc3b9074e07cc0fc80d301ae01141654769825200ec04945eb83ee07e411a80710045063e30f803924764892073c22d0ed203fc13180e70bd6063c3a1487388ba18f49cb486b80d63862287c79b0a1e38ea405c59f07aa1cca3e0d16b08091e9622b845f1c7d0ed61da8d228ecf01c49b9474f8fc6100230dc7b50fcd0ed62438e62868f1a8c05e83a7075e0d1c5198db308221ce451543478d4615f42ba85de84db07d450883b9075e0bec51380e51a3a45940388d2284834e6c0abc80b060d04be16e8b90817f0b7c960929a800b00140ab40bd8006362c66d81070222344c02f8ca2815f00e430f874f2785000e05e8241074e0ee400180af007e0b243528d8b075e336c6d480bf05f632746cc40bf807e36041578be91a26041c1708766815f) (ReplayFast.packedGroup 6 0x13ea6aac5b30435354606f81870429353e3f0840090670f24a3a883310f60e543f584069a971ed4a4e4d47848a1e6c1a44d41830a078a69ec29f0d0134ee3cb87c49a6f0f942024b0987be2c22697c1910b660862695c3dd048a1e6c1a84d2782de13ea691c68313da27a4181830500a230fc60b868f0d22329a68fcad71a3b0dcc8244d1b849a0a3a68bc59f29613446181830517c230fc60b82451a1f0a6c8b04d0b87ca101a684c3b305a11b5636a88429a0b0dcc2004ca7994e0eac46d4cf581720aea678c5ef0de533ae3ef87b699cf336435b4ce387be455a66fc3dd04a2336e14d82ca99b31a6c34e860a99af0fbc90a4cd590e650da3f9c3f10fe5334631e883e999b07cca684cc98792535a660c3d129b132f6227923484db187413645e7879e179a65cc4b5293132d624994c699630f7ca174cab879a502a653c3dd2859327e01c934a806f00dc9a744b3883612ca04fc1f1013d0a66117829893eb0f444fa47a58aa61e92362c3d50d8932760328768985f01bca784c1b8b2e516a60cc1cf28f92fa61e9947696470f849ea4b098b4a500a581c41f25012bfe1f9917e94670f6c10643698c5a0da250dc04d2681281e0269270940b0fcca5f49f58b3a53824f9c5b90aa217724f7c59d080a4644a7049afa3d24ba4164496ba2ae083c05091c892d305cc108496587aa167c3c1916d03fe509c8bd494f8b2e05341ea81fe927f0f14182840092731664a5845eb8b3a17aa490c6e709f1240e1f0944691ff099414482870d42017c17c48db90d6182c3938313231121ce066948290d7099c34e91a48b0f19bc2c34859830e172242ac5ab0b26170a425c3ad07420b2a418c21b278a047a017c3df0419001604d802f000920be2d98189043120b629985c68fe7465c20647c588ca16542b547a58ada15dc37394488f370ecc1d1824505951d8e1ee940706951d7e1ee837f048a501ca1646c58b3e08021b5c6eb06d5198603482708bd702dc1004587819a0f84122837f231e0a3c1d9808301120d240af92468a1f091414744eb87320f94200835586aa0bb21b4c045058a096a1b3c36907260d9a1dac5b523b2085a1d7c5b109565304283434780ae4a52174c061026e07340d3426d8652090a0f5d2e104c5063e30884531089052602f894e80a301446cc8065127e13aa096c0910126077414440c194362922028c051194501f601c861f244901466d2807d0182014409686af242e07aa096c41f018217ac09680031b4a01f40378051242e05246f38d6908aa37cc38087191c060d746f1414980fa362c028841f018217ac09680bd000601bc0358da5075e0ee417a86a1242e143c32291650afa160c0a4818f0e061484221418f831e11547248cab1929063e6bb83591c61052605e8073074e0ebc3898719081a04ac0a48a46825b01f49be8da500fa1a840288da525d20ba460d8d9d08a2121c68f40519b4a01f43578d99025a362c060807d1b4a107c2f592ab00a2063c8d48103105a36540fc81f3005a01e43af87c310d60b5406c82a7060d063e20f80c10bd6063c02b80531a35063e20f80c10bd6362c0fc81f700a2008c119812d00fa369495586a1031d0146096807d1b4a4aac20f80c10bd6362c0f981f900a201ac350826d031f0d1c1da81f303f2375472488ff031d0ed60f981f911fe02fc6db818f1bcd04b60608d8b000602f40968051002e394c2f5806f00d6236a096c003002e02f46c580c11b4a01f403983b9075e0ed42f5806b05ea04b452486a122c90ed60018051017a362c03e8da519e2009c03c875b01fe1a840288e63253637ac03483b48a1f00ac01681f303f2485c4b4826d1b810d1e08b86c485d33694357807c818303046cc41eb9c6e114472941db8c3e4db2073c0e713ea053450340e782aa053c4f740c1800e1e8c03ec0731b4a0ee41d780c100fa4ba45028da108ae1e6c3d28e3701ce001c01280431272353c7248c9d05f6347c08581db192a4bdc6f341db835a06bc4d740e7883e36940f981f90bd6492c06c8de7024a0a9c162863d1a3e3704417802b22ea20aa03ecda1018201cc6d28d99083e01f4012802d005600a42f592e912c901f61a38d990182369403e81db03d6039c6d2841f0bd6011c3528e3a83d703046cc807d03b6107c0f585eb008e010c0228e090ec6040c08591a91a3d07ae0608d99068e01f40ed8da525d2379c28780571c12347c08580791c12459433041db9b4a02a40f581f303f2001c028807100d6036492582c50206485c6e080791bce0ba468f407d868e36640608da503e607e4212807d03b6001c028806b0b0e1a9492580d902060a9c1628079031e36ec3e286608b0f38443f98dee83b701f41a38da503b6039e3528def00ae161c31e80e712421fce693810b120620c22c3c9f31b49076e03e8611084a0d1c6cc841f018201cc1dc83af05ee161c6f08e1d00ae1fcc022828b193a076c5d147f383ee07cc0fc924b004603640818233054e063c6dd45878a1e45942c380530cc21eae08580788cc31d6c3b080ff109a4a5442c45879a36161c02b88448a1f01cc06e91a90b0e040c09286391bde015c287407d868e366420f80c100e217ac021807d0206362c08586612352343a330c7ab0206107c2f580450ca601c4308810b0b0e198431c8849109a4b4c8f38761099a1fcc03d91a91645)) (q (ReplayFast.packedGroup 6 0xfcc8ce52e18f164b829bcc3570fad4dde5d4830117394dd60c281c68233031c08c8022a6db12549b65373a32210129b6c0e302394d8e3418d689cff0fb473f534fa7a6072a9a0c59926814d2e2cc83c7268305340ff532f820a3bca6bfcd7f17814c961ee824f243d4a4e1ee824f25254c7e007802102f5103e1f9840e833f16ec0cf8228a63b15e406380a6a6330f542f552e3a5c61e42688cd11280231ea98bc3d5230d4c4e33187229bc312e437786e11bc14bee823835b20d54bd62a685229c870f547214f79830e3de2971c77d03914b8643d8734a5bf034c16452d7844a019c8b8505587ba05c40678208a06f023c969803d04110bae81b8f7f05d64152969c03b011d4b1e03081a0a583199430552b180760242957d28d00c2023a956c3d527c2461a19cc339077d4aae2a68268a53f050c0f2529580c2069a949c03b059109461288762a503002c0d3527187e6102a925c06300fd490e14782892477018c138523580c64bea910c53b039547061bf825d1c51337e3488cde9a23470414d8d11013a040c5f08245231e033c1bf866f244146ce8ba91b2a43f033c16445098a5e142290ac185045147e60c38364a3db061411251c1a382091468883dd013a040c1bf866f1c520a3c0318091019e00f48c783b3069135ce2d28d72a3bb166c23a873284d34b7c97b826900da148a8e0c3c9013a2b5c1f28d7f154a10043f3877123810d9e0c68366a3832ea45e580752313038c24c811e9a2302748c491c115ae0a6c0818d1123ba0ffc5f0917506fe19bc122918f1daa00ec91051dd87921a0c596873310f6476e3f591d587ca470e1b98404a38346241818c3ea367025c7695197833e088a8c9c0e10b6a20c2552c3731549219643286dca313347c8c0c37f17c1347e04e8d1ea2eb2b5c03a8c84a2cb0f243984d85875636127b1c54d0332078a0b7c6e702de0d3a74cc24505990936372824d069d3a3e0708e3a9c1338242f54e85a47217aa73fd2391aed39de125834e9cdb02a41004e57875a0b42716c3c70bd502761c0809c813f011c27b409d813e02747168e571cd939c634580b9093e109c23e4e6d87ca305c5c78d770f1e1fec6b58c8c9ccf19bc35e4e638fc2396e8b48d769caf059c1ef83f52906460458494bf0ada45c411280dd243a06140f48529190a32346488c93093e11941d74e5387d235da716c09d17c22cd47168c170f0e0c143378771016a321424c812100e60a341479299049a43847b1845725524362728c3f501b539363c183051a45377633786b69a471f8c2034ca78472377204ec09f013a0a6c1ee8ca707fe2f8412282cb135e348c6428c8d1c9a416a653c09f05360f745f0824505961a0c3478691135e014482589e913da32146468ca71c9b109c3738c909c93468c3624e43a2da1e0c2cf86c50e661e6e054868326b9027604f83dd013a07cc0b389e913da1e6c6888be10d1e1a4412288db07560d223cdc1670792342c3f1916d0f35027604f83c9166a167c04e8d110d061ccc64688790f1217aa04ec2d507ca0f2404e840693cf162c8c143098e520a7c1df409f87920c245f68c3f190a305c149809f191a2c2434580b919ea127c64887b7084e1f7c23e409f982e27ac4f3809f166938b660b8d1716690c261848c3f06061cdc93f82451c5a19bc147872303aa412482b835d1fc90c2661f83c9060647d43f1916d1c86059c3cd4299832e4bd204ec59f07ba0a9c3f183090f0645b436285eb22f61ccc04e86150531390e1e4830323ea1f8c3c18e430286461c59a4e43860647d43f1916d07921e6e3cd8be09c7f017c049479b87ba09143cd4e3ba3261e4a71bc193287938c624c848a8f370d241a7879b0da61a0c3974e2d8cde0914714941704e138a63378245051138960f481e300c2024a6f5c547096a4a0a42dc59f0e650a66339829910b61a32184c7e30fc207b44b283090fad1eee1f7821a8d1345b4399448583ee0c448c4430f8b3e0f5470e81fe861b03d46f542efa8ea0bb69ed8d6a82330a24031828e813f038c1f5829306020f4c0f6859f016a214468b87810f0e1eec3eb87710f6a0bb4177830d061e046415d82b70c7e097c34b84850d1200ac04f94609c47037c1f78d549c3f03f47bf4e1da34645ea70cd49d0f6a1e1a70bc24f249936168b880a11b0938460af8171004538362da92129b9b1e1c05b8dcc9c1346442034e03a2d6101a700d16b043535ae2cd868b1ad537fe1f383e916b937de8fa87e11be745a49084ad387660e941dc8dc4953b2b4c0c88a9c9bdf0ecc1d2834a9bd703cc0114de782b6008a6f1c18d1fcd378618986d0965b166c2cf8b2c9bbb0c440114dd988e2425a6eac30105260f4c2cd868b017233d43db87df1ad1374643b8dcd8ffe35a23abc7570fd1370617b8dc105f536ee8ab8dbb041d37260b383509b8b466c99283be97db0c0c1828bec9b8301a403f4dbb808603526dbc20f22ae010c92d4833860a20ca6d9c245051536860898f509b3b0c4c1df4d958b362712684cd0906a1362e3e092129b0b08948b8806701f536068b584009aff0c0c5d44d798d96182a6bbc0e10b6a086a19ac335077d218643086dc9ae705d41084d6f860647d26b6c0e3092a047a4b5c5a512d535ae05c8d69892a51a267ac68b19e9359e07e80e31efd35761f291949ab71fac2024d578da6) (q (ReplayFast.packedGroup 6 0x1012ad0c10b020e3a7a086d5a1021a569c7ab55a983220afaad3c1051db50436084810d1d3d5696032803f0125568e3c68218ab433e1c7a281131d554a067bf9281209d0afe2d782bf0431562605c80b515c50cd619d8334945f128c24e8a2e942b2854ac4559fab3e3d5c0888edaab3f045408b8e9e9b43413c6d08ed2ab3b011c166559b94960bfc51f5583893a483a613c301184d2e56ac18b94ab3347a41a084faab2f45a4909504385c20b74821558d902e1712ac4cb4716aa0c0450c4b95974256345ca5583ab12560a9cac06700be079259bc3c9272a4592508ca1116720c0c59b4a15942a2d0c1818a12942b0bfc1828a14ab2b16bc1f495938b8a1e3410d5591814200ec06a558f8f82086a748c3ef1d2132560888c94978b12845e2558d860228aaac5c56f02810e3e2d783e9071d560eac18a26ab130c141818b90ab0f14e4535558585fe435a282c5ab0a094cc60089330a9471a2c1e994a2ab070bfc51255818b4a2c8aabfd4d3247234baabec013000e0602171c3ef03de0b8aa3bc6df28ed55ee4fa919122e955e61f48b8eaa5f0b3c024943290b70f543c1916d0d8a216c054952e85c745a43e887d7042a0b8c1b053cd8616551293dd27b279a0822abbc6210c521c7265cc16904212e2e2d28cb881ef03dc9cf4a9d97162a72abacbb506de2f02126c37f0499487e123921eaae7033c0b28208aae33d4476981051efd500e0049402aadf074c112556d8012001c07c40f78032004c07b4d79a31635e42c4556b8d9a0c5aab4c30b28870fb4a2155678712079aab2c1ed03de2b9aab1c6290dd155861e4836f183621c68c28870a8371b9ca0d555f8336017c0f354e5830e5392a13c1c3284e08524b4c5a507c2033c4b4483181be20c294bc5bb252d4f4e9e98218aa030c2ca80555d87860cbaaadc049059155661b78c1caaaf0da4147555587921ccaa04d4092a85554e37784b90a39554637786f128bd553e4e492b0aa9b0b5c1b0554b8a8a1ba2915c64f2455552640d85068243127c0905547829e5292aa2c29307961d2a994c3db265147e6185837123f1550e1e78734aa8317bc31693b28a2317ec288553f86e20cbaa6ac30b27590d8e18583e51a6e53541b14e859d0a35daa6cc36f1b01461ea6c9186aa7b092416652c18cd64b02a9dc3892a7319bc1465537829605e47d35501879a5404a6955358036005407b55338032004c07d436586e20d92a98c0a9059154be34182cca36346c4655552d879a052ca558caaaa57010c0bc5529879a534c8d8948caa4f531c3f146cf8d9e12ec18b55258e6e50aaa91c4bd0da1548637e952085a71c8c1698724aa431c2436844f989ee13e4371843aaa3f1c9c18a83beaa3b006400580d2aa37006406955198db6165c0a79444aa2f0dc4195551587e253faa89c6952a05544636987349c130f1c704550fa9a6468c60d550d86ea4dcc655550b848e022c1475509a3464c62a83d4dd1ab5541611982350511540e2328495091954060aa947ca9ff0f6492854fb87e653e61ec8410a9ef0ab43eb54f582aa3d22a50c28929420a32a79c59d1ad153c6322860aa9cf1cdc2f154e587da1f448b48361042a097406e82f49a3f347c3c252ef80864bbaa6ec3d529b9528601f94a0808b0b2c02294e38c4e0962956c14b255953863758722a9bb1e0c8b69187064e45eaa46c15529195366194917aa9af1b8c39254d3879a16640aa81fea9a3167c0aa9472a9971f8c69b54c787aa167c3c1916d298d34be1f68d2ea98f1b148d08732a983190c3795345809a4d12a55c7850f960caaa21c1910b660d94a218218a9331f2c3c8548780be03eaa3ed1b1065d51de371860aa5c3167c1ea92e10d8951a600d800d01a55186211841d09e9516e022804306914cbe2869050a50304347694f959ec24cbc7ca518193924a0406a42bb878a0aea68ec00702f5344690c927280d30bec17b806924912726008800701a902768c089c91a2234744e4809ca89349cc01f8348a8331b9ca0c5447a32224fa68ecc1715ae31ec1828d1c954b2a945e049c993920f5c922409d813a31eaa1bc3e5080150be2128480971706340c38b8aa85b4f1410a54278efa1e42a05c06d05f14e5e11b823505ed49ce1a4939704ad0af693982bca80f017c92453e184ce0be29bbc26f00da0bd28d9c3ed1aed36763938d9c97db010c022834e84df0bec13782f4939334449bb93e113922fb41bf91b2a807001c07d51b3820646ca9f0c9c9013a0df45e0537786f627225f6d37706ee2fb290ac0dd24294f5625d8588a2eb0f142034e778f22347e3be81c693934f8468f873728060c049ea8c7b013a47d464291751ced27164e289c9004505d637385a502e94e8e9cb93a30691500e6888c16a7c3344468f873d17da30a404e8d1d15694f5639e8d1ea72f0d24318834c9a3f344404c8bed1a3e31ea8c4c7fb102211ec2b284d497db2fb48c48c2882eb05d49cb53d38f221df40e153c199620eaca4353b385120a3c03191d0a7630a4c8b153ad85761ec43db8569274b1f7c23f518986060c046004e778fce1dc48c4426182d639da12fc26104be51829cfc06703414e6614982b6a72f15148b75395a30a101a9c8c3f322e1458e1e98be924e633d23a3c3f322c501ee3a3807a9c3b387468b53818cde1afa1aac78f0f261d2c3de8354a33b) (ReplayFast.packedGroup 6 0x53c49d590110c92192c9508d251cd639541af81171ae24c6c0338057259601e4679802901424eec6a953ab80ae4a6cb18884d0ec24b2cb19913707760ea435293ab059e0dfc50356338c664aa468356318cbe53c2b17c64b1cb958b639483bb0762192c9d782f50d3d58ae9d59217059d53c689b82811b454e0e3948727083e53c289bd0bf2a7110c623b84308a27144c379512d88ae38e2892d1251c82113c737512588a6116471e50bfa17e09fc13a8d659b2235941ac8d86a237183c32c51078de2147287ece55089e38e2867ce5908a638e2863c93b1d2943063278352a17f42fc2258d9aa17f09d413f8d871b2241ae1ad8db0a043192c34f50118e521c9c119841d0c66182a216c615099611c42164fe18c7a37b27bac93b1cc13dce308860f1c9d33f60318279012533b667684a501ae33f474f4f6b856248927b4c7ad254107ae02d82dd03d533f697684a501ae3d5267dc063007e09d40494ced894a035c7a884a501ae1aa47b98f550c964bac2218011000e16dc9028ced19fe33f467c8f7508aa3f847b54cf98ba2142a676c45708be33e42e88543087233bc676850a99f316dc7b48cfb19f23f8621c843b09e23f7e317916e9ee7129406b848f1ee628f45348a0b08ca1a2c2ce847f10061e2c4fa4f7382163d549d78f449e871cf41bd93209e830f6c10446418c82193414541eb8c7a07aa171c3e907860c2c20082e30fc13cde2418d369e47053468f93409dfb0fa42d7920a9de3038424d95949ddf1f8c3f4878322da205c760c18322f532562dc83f304492ece0c3921306e239da27fc061007a13fa550c66f1541146628c940e9543190c808800700fe1bec380906b20222ecc02580411d821bdc381804d069e011c012800715421abc35482cd1de242fc64a8f431e823bf419282b11725325687290c71ee6325489b4aa19d820d3c791844b03ca2a8487e90cf08b63d0c1928eee9e473c8c896845b22493b067ef8f37037e3b027efc1c103763f7a5d9d011000e190c38086fb17664784767d125220e11348964bb3a0223b3c01d86af007e0b3437b8703007a0d3c38084fb000e41ac37d8ef1217e43945d98323064a3f825d9cbb317260ac488d4ef18c864782767c6432022001c38086fb1d9e478477850118df61c04b15930f20d63b3c77891b90896408486083592021408622a90209de3441c22a912c9d9f1bec79193830df63bc4835844b06b23b3ab15c6430df6111c845562992520dbc493562780be0242965c027259558960158078ac47015c03c506b8df61c0c83556218a562152b0fc78922a9433e896844b237240868108359219d45460a184faa29716dca1451438aee176288dd11b22a143f68159143064a43f268ec0131a39446e8a584cb223558767988f370e563ccab0cc5a12c31586e40485c0ac3313d42bb85dcac2f16342d594a525bb4b742e05615830e0fb415f56138b4608428b7c5a10a8645ba684c3dd048a3422b08d31724720862417ccab247220bab07c4830b8d57fe3228442a8c703948eb53c198361b6ca314e37879a07fa1bcc379278138a61bf8e289aab0fb46aa426186fa0982207c3db081d05760ae8e36965b164459649f38b4227ca136c03504d9533e1e694ceaa470c54a9143b98772014434183a7059d4836333920ca9b7022ca6d4e1187be38446538350aa3f0f1caff462383ee547a128c62304a1560e4cd9583129558365e6853d154d582e786844f1e5d58261e98730ac0f0f44100560598ce14c463c5603893a319a344c3c90d1105be1c0816eac03004400380d893a714c429b89d2abff4dcc1004b0182b62c02afec5af0b562e32afdc5af144557e68d19474abef0fa441749658f061b1405483dd059e0ecc4b2516792ca1b141d99166a4530fa491447bb81be1eeaafad319160957ce2798deeabe3004400380d0ab9f568c2e255b38ca6182aad0c5af0f021e0c8b488370436043c2e25571aae2568475581111e894a06557853d181527e6ae789f89f0f4a04ad98eab022e3e1a152c2a50d0157be1e4920aaa430c4ca9055edabda2f1c2958bc8abdb14dc2988bd6abd72f3429b8bdaabd3574478c55e780de088aaf2c3011805578e181830517dd5786633853718e9577e0b381e8abbb02e4a5155db8032002c06a413b827605eaae9c2332ba5385e1ee82cb1c2e0b3a5f6cbed249935ce1ef8d72ab0f01d40e4510988ae44224f7c3d113dd27e6ac389f8abb338448ab55d7815257561e38200aba3574489355d3846e0b2aae8c457220131a62c7858d18d1573e29e853713f94d6e539849d14d92f165f6925a960f1a0c0284b0189764d6a517ca2f16020c0c57e4a2f860a0c045834a2d945e2f1451655cda8ea284aae5d1e9086e4824317834eab3f567c21c55c98c4a10f2ae3cb2118de02dc53355c5a36e1cc2ae1ca4514a20bfc53355c18b26163c2c68b289d433a8477981151e0556fe29c8bdaab3f0f7c0b8804704113686acf8da0ab7b0f7c653834d069608cc70855bb879253f2adcc185057d0a1e1198286ab6f02dc56c47598b5e1d6410b55b588760034305545ba8b603629adc31126b553a62f794e8ab330cfcacc55b3a502042c0878edaab631284631491f92460bfc48f55afa0a2423481f90991f1232f48384de78086379a143c235050d56b600680d8ab5718ac21b55a786da))))) (q (q (q (ReplayFast.packedGroup 6 0x53c5d9564b8b822024a6756498f1a1702b23c7030d7d5916acb8780a3af484423280e50926475a418c3ef1061590e2d2854509e959060d085229a4f1b9c2a98d26ac7f03348cc543ba9a61366a1d84d8ac7b109c7d54d5ba88a21ec1c98d5aac771b6c7db56398aa64eaa938c42720dd133e2678fb09a770f5c1bd92709a5316d40f784ab1a7657da206c40d075634a21bbc377013158de2d284fc9cdb1e0c7365635870e07a23b9c3cf0ee6306a8eac3c923a958ce2d68493241d51ee1f9947aac630dfc122834eac5b20242e349c193820534462562b906e1feca2656238e6e5052afcc68b1981574641b95cfa2da306a141c28304b115f62be85dca7e3273ca3a8960a757274c4dd53a18dd21c9295fc5b70a3d0e0e1c1917c93a7274c95f873d282a005c00785e3012942f61f993a093a7274c4d54ecf875a0b226ccc3890121274e20e89d3083e41b24e9c9d30e6e3664229844d083e4eac84049d39b323b3cae790bd13a64fc295ec3ff209942f6ae890bc93a74afc00b92bd001e4d5c0498d99083e10743878703094a13ec29189d2aba3114c20f9080ab9f366495f841f27e20a1485e845321014fc69f8931aab6716e4a78c5a30bb94fc620f905d07fe107c8264ecf9b323b3c20f844d20f93b3e20f841d1d9e366495f94f12b664fc40078017257e366420f841d26ae4af438787030a4613ec2f089d2ab6753c420f841d050a4fc69f883ff21b153c620f841d2206116487f53f1883e107487553bb87ea52fa9d2c99b084e267a9c9c56d22ad2786ae8845f08aa440a4ebc3d92641274e4e989e10a5a275a9bdc4531e354afe6cc92bf083e1074961c45520d94afe20f8ed89b33107c83f45d38b5e0fb4ae745cf87ea45c22e6c9bb0843107c2e68d990841173620f8d9a88434c6c85e84210846173c95f85cd0ba6162295fc41f27264eac6ba45cf8842108c2e785d50b1142f620f841d20d924c620f841d20da26ec20f93a520fa4eac840908b08ae3b64229907f083e005c00786fd0e2e1c24844905d210e42f404a92bf0aa63eb42698930a17b1b0431d861103f6107c85e902904ea413481e92c3083e003c91183591fd14b0e308841f024e3da47c250bd883e00840078039064a4dec3cf885d25861b7485e8faca757107c83e86b321154e964dd841f083a4c6c9c2871320da4e4e226907ea70b107c20e906d089e420298dc41f21154b2e22b8f16a347468c98b4861abf227d2361d233263112ce36184b310c14b2611782310e953d0e1eb8f42a54f0fd41125233816e4fc2915c7851026135a90dc3d7082147ce2d685c288e711cc2388e48a347468c405430f8da6050c18751ab8d0602a4724ce491015465605492e0a26f1abc166467b8cee19ec17d512d829e052c57a50bf80c64af283bc287125140861ed93faa02316e42ee4f73a0a23b740858f88815f11cc05744318c2e10c20abc61d055e055c9b74d759aea41fa7b5cbc91d373fa42819088899f133c7d584cb1f6d133e26784cd20ed3a4e30c8f6a9c5f154c27d4d75a0fa357e22c90809a7316842ed4433807210ca696c3d5232a202a694c6e7069918ce31e81170c65334694c8dfc99431c5c72c483f86be36c2216c42d2376212441f497180c225c25e3c2df068d1d9e16a82df0ece32b25dcd2992c59149690d8524886300cc2184bafa4fe2f0a41ec73d17711b565e386db175d119e0058007034d00a6233802917991a1602493848ceb44b465d4655a4663952324c6630c15119e2338d9a8a27116472e44d19c7239642268e5488cf119c8f48d9688cf107c3948585077a15ec2b9823309a2115c23383412456144c0378065194232b41af8cd28a27134422b823308ce0d04229844f0a2632b4394841f0af615cc2c283bd2456334c661844506be3282289c2330e4e1ca420f860b0c960d0401483bb0b0a0edc2c0803f2b4a025412b82a70a264a3c95f81dd0282008ca2a80a7024e37c46ba83591c5d144e0818e6f1d0e049c6968e151bea02fe02d80be88cf1344229845726be01bc0388065194232b4661835f08ce334a268cda30466189c9c144678e4e193c2894029805210be94c8d9a86831ca4393841f2b650a0632886f2809b01249c940299b0e42fc652802901fe211c3d391bb29e244dc14091e9009a1c9c1a086310dd21304217861108ae4a9a217ce4108be20f2140d1e9226e1c4401480ff108e53c4026c63d1ee61962014c05729e244dc014845706fe013203cce1325424a6c03c404d850201347054281a536013471c962d1c9501360268a0680f339e472a93af1a51013602683bb075258aa014d4f1226e0a04014802d00f10a0601482811b5d00a602b94f10052363494d834705aa392c71c872920410a06a788029050221248dd8f730c7a08b420b92a70daa53c40148d8d050221343b0802d2c46045c42491bb00ae3dcc95384d1085e4b2c1a382d725361a1423393a50ce90a067b993a880f3184439383410c621ba4260843323564ea2014cd8d00ae53c431e913705024a6c9d586491cf2045c03c8341067e3a5c6af860f005218ce32d92c92c4501e602b929b0c6610743948585077a15ec2b9823300f23a6c9158e6480f3015c94d92a11a724044375835f0caa35f403580791a0e4c6c965407980ae0da40508e9323e6334409b884d1abe1d8401480788c93) (ReplayFast.packedGroup 6 0x11c44a8494b846a18ec31e894b1be211c44d649818e1636d24a5c44f224a1c1473e49458c2e00e41589348926f39d4746844f0e16003c74680290e521c9c31a8e95126e18dc31e860b046a37f249bc0291ba600e429287171d051c5638a8db492630acc670483f907e35f46bd82df05622e4248ec0392376479c21986db04852426317834091fb04a495848ef820e0902474c03d00c2073404848e38936456246ac3e9078e164c10087832b42348a462c37522d5230625a854309e922ee00782cf059602848e548b387660e941a44241855e0902303c00f019247ea301cfe71daa06bc7d445f580164a2a2e6cc130a722aba03bd07509a642a200bc30522e9003e00b89ed2d125a0c0078077123a26ec4e9854d13ca14a400b89ed0c060fa42a989df0b1a56a203bc0772c72003a12cc49b241501de03b801713da5a24b41967a80ef4eac294801713da5a24b41859123e620dc8b689bb26361c5c38487132ce2263c00b800f2306520c658856d075645c409284a6803b204c3fe4017a026003eb4485cd001e5a0c4f6400fa756003c03b85a10ba2168c4dd89c109224d3a007d3ab001e005c00e85cb0b7203e412c45cd8b9a24c42fa852913a623a42fa85290c0e518446285f48c0f1b4c2fa852913a6230430185912cbe599443d4603ad1226aa2fad689135623542c884fdacce47ca211d1d50942583a210c5912ce9107e07883f5238d10761e183750809096e1fa93e2804316ec2e7400f9376003c20f841d13be273c213906c801f00844f696892d064c6c4dd89d30a8a1084ac085a5161200844f69681083a108c38484fd0286003c4e985292d12560a007c02113da26ec4e985290e264e142e388390efa1c5c00785f504b622cc30181cb06ea251490789808c0701cc1478936884323f401089ed2d125a0c49840219376274c2a78021201210842e888ef0c064fc47d7460391aa05344ef44219376180c2dc84208043180c2dc81f51376274c2a78021001e168c42f918b076245fc09281231c71180e4dd89d30a9e1524b448021002e068ca3288bb1342267c48481890c064024b3788e28c075a24a3288bb1376274c2a489a11212062401080170346153c30185f5083a50e44a5899b0c0e1a4c345900ea8cb26ec4e985490a9e58f2210c4210e6e519271cc41f083a38e2b49c5730af6177a821c0dd20855a3e1f891a4a087410c17556898e7a5a224cac0cd0591231629489d3132922ce462920f11655a361c2946cad0f1cf420756818b56279298fc5910936171288ec73d2651384e014902b0562384a47ac3bb2d0123be9d585d10b4623d4477448788ba3c2212cc259083e41f47c28487210938e672a8cbb08a238e203bc41f1b3601dc8c55009a756008400785550a9e05ea33ac719013117f62a7817e84b3180c2fe825913da4c7c33a87412d0d19d698f825913da168c0f9900923164474b4687370bbe19d44dd568d84b217362e689eca0135a3412c89ed0b6e447401080170b72068c9d5841f083a153cb478909117606243039008ad1f09644f693ab0a9e16e42db911d2c795a3612c89ed0b6e2792b42c5970956053c9e0467584b227b420f8017001e107435484a5012219d247ad3ab083e10742a788e911ea109c24890feac7b273c4f289df11aa34a448e531f84b227b488e93ab083a153c98f89cf11fa277c4dd963d11a94fc64e784911375270698f841f11de27047d653a5a0a60ffc832511d84b227b4809c555275526d61ed873727f526564da85391181258639e902091530234a9d4607a74a265212cc607223a096439b968484b34474b4189cf09264474454825911fa1cdc4e78607083e008400b93f101762584a7d90131239096639b86030bea003c1ed91bf0d260eb404c80cd05920e141bd8258a7e3447439b800f003a23f49f880d929f624742d786c5282a1e04acb88d4a7e3181c7ab48a9a23a273c303800f003a22a425096832d1a07ec05b80d327e15a361fc8737083e008400b88fd2d2a4ca4809d415034223540c39012a7e3181c4e788a90942107c7b6511d8c0e44743539671137544764e78493212e181e2d6968d1356181c35285912d1e447441b884122da1fac9f883e513560f2439884050da60db43b18245126d447624785c4931f263c60d89de8c0f5a4cb4786ab0bea181c20e89cf131e58e44dd86e913be109c36d911cad2f20dc8ac5693ad262354b47848f0b220f24b3d898f06ea34dc3f187e922da205c8b28c1b0b8e1b4c4ef852928c15a564d588fd26522472b49d68f0d56180c2fe89ab0d3e4fec1ed967aad2358b4a67568fad065a363559688ad1716f425356898bc624dab43d0210d3d173e07885cead0b1afc3378936ad071ce44d5563d829a58f2b40c02905953cf679e8f148ceb19d472e567fa96a27d2b3ec3d105660802b3dc93111f959e601483bb07520b2ab3bce3b043551862d29460aceb0f242ae56738b26592a8b5d5f722d653f2b38d385269d59be0a68fa29dfb164c1e38efcacdb586ca69563f87c258fab35c3e510d14d3e20f907ca6574cac2e05341a68205349a756698ffe20eab33c8412ccb1fac8ea56638b22597ab30c0a91969597e39c9164acbb131c3ec565b89061012b2cc4930b89123634a848cacaf1704b2ac8352ca745a46975651ac924842428c59310a1593e03f82f8ac9b)) (q (ReplayFast.packedGroup 6 0x13443068dcb1bb6370c22a86d489a316042b984f51c6a134436a460d8c1a0ac47418e471d2a11549df460d972e2e4c1928e4f08aa3a22027c029196632a4306804f199d144e393872909fe0bcc01483bb07520ec43538513272e1ab439e82cb0c82247c83b4641ac52381a289c00f0e4e1ca432444ff801e0a1c96044d19c66389c22a8cb285e700a41d483b705e503066d180011b6a00a41d483b701820bce383834a818336d40008da30a261c4c988800f07521c9c17980290e520eec2b986ad0d6619a433786630596134427f860b0182455c00d95ac8a2736d400086410df6144a320c7131b690bce38982f28c2f00f40308137034e4a1c0bf42f386321c1c179803d0ae6160437d8617039a04dc0bf931109e9185e18c85128a4b00a47038dbd064a3882289c00f0b0215ec29092ff07620ea420580290e520eec39386a70d5a19a433786631b820b2c925860b2606383c41f96291bc90bce01482f31b7e376c1938d4889a32fcc4a0938309a10bce6b0832506523532060c029123a36f467482b51c3501e65938c4f2a1e3202000c0010e2a368a000c42f1b1a00046da870b0dfe1c5c179807908be14947458df5177218ec74387ad178d01e66da842f1b1a00a438a800100e60a2c03c86ab07760ec417b8ba3018220f2238c0572c4903061d482ff172e1ac447a4001885e363403c87151b6a000406041eb812200f41084001977200a438586ff05e611c432080011a1a38140f58dde80032ee417983bb07620bdc014863b0cb2212400091e70c2e36e2000c63b07760ea401482c900ca0bcc5dc8849108e479c07f835f0d62247428986552736489468380012535195611680291bae376c16f86710d8224f4421464180ca32741c488fc8a2700a46bd8dd303a64e6c47e8d0288e30bcc1dd83b105ee00a4656828b19a6332c667822d0c7a1d9c3608659124a212442186b10ce2331a060cd8d085e01e46da80c108e21c2c38b82f31976433c7f080290082371c6f686591092211c8f380ff27364a846798d250252496a238c4710a2503066c6842f00f236d438586ff05e639ac65d80290182212442391e701fe371c6f6939b25420d7c6798d251ae204a401d805f03a6024230bd39b19c9149622f8ca08a271c5c867442daa8a1f8a179c0290c26183c6ed40c1a752197431d8e0480f3363421680790082485c06041eba73604be31e933a818310b403c8041018204bc13c90bf012a0774292412f825e10b44a5847107760ec40f582f705ea4ebc3208c0a83d71c54216807912960304097804108e20bcc0f593591bda0b743208be685e70bcc48e8c051b4e367c23a8cdc83d734d41588c0a818304bc38a807912960eec2bd83b100c6018402f822905ea2f340418d1503d6043c06041eb9ce637c430981ea825f36d438a842d00f2252c23883bb0af60ec4289806300ca018402f8ded04520bd40978d2505ba185c320c2b11cc1185e51b80e1168504be4a5806500c637b41dd83b100be0bd423880830e2e04bc5c882dd1a49144e6da87150e2e4d646ba412f825e0ac42898e828a4b15cc2c0930685e715ec1d881230c2d01e62168715005201e41798dc71cba195432f884923ce20ac0158cba85e700a417992e91b8e0abc67942f39cc200a41588dc684ab0bcc34f4079885a1c546da80290a4a01e430682551b9e0ac4746460d805232a41588cc684ab36d438a842d0a4a01e4097802908ba09546e98613005618cc6684255825e1174014860d05624a646dc81eb0d724ebc68c412f9c2639d203cc02900f204bc8158cbf0c2600ac41591e71092196431d8950825f149409793af0d7104be03c84710a4a095494c8c9b00520eec1d8828b05ea04bc656425588ba045c51e86b9275e04c203cc0790a4a00a46e78e731d1a331430c8117005648943ce87c3060e003c0238471075210ec21c85f70bde0954698806b014225ac06c425585aa0b746fc807123a101e62928471123a01e47398e8d198a33fc23a8117147e095435c40798a4a247423880790c8224c464b464188ba045c3204931923a0454320845d08b224da48ec029123a24c46e9491d85620abc68146418d72095451e4079805240ac65f8cf702224e6c120879905aa03fc03c92f71be101e602b80788a4b11c4394862b0d2511c601483bb07520b2497488f4885b1c546d1842d1b6a00a4394891d205638f401c86a31cf218e432084710d2618a473d852512991906014902b1c7a00e41dd83a9054e0b24415879d23ce1f0c42492cd21fa449422b8cbf007601940ee8641012237c408182df060d254637f8e7c929b1c5c737491d885a36d46cb86a31b5624744a5c0291b05247631c844f0c221ca4999884923ce01f415386930c5224746d749378e2e330a320c00f00760edc2c0823504f242fc0318cfd26ae0504a2a4617812255bc92e442d8e2a36d4014842d0c2e1c2c31a46179c8a11c40078e450052370c72382b10c3238f41dd83a905961ca43938c05129a2e5c23a86b90c1619046779241243a37a40f58d2088e31c5c892442d8e2a36d401489370c2e260431a894b08e210b48158e13007253aa216c4710052113c4a28ddb085a1c5c6e54471801e00a41dd83a905961ca43938dcf1ce60ac423889510d7258bc305494b801e00a41dd83a905961ca439386370c16252c6e78e730562) (q (ReplayFast.packedGroup 6 0xfbc742488b80ee1cfc6e185ff0bee003400a801f04660f6444585a32872455c9fe817f0a9e4714048843b2d1a013c495488b80ee370c006801f02f2227445248839b86222c43f88a1110522961ec800d046e08cc00d92de913b01dc39f8dc30c0a17fc2fb800d002a18242f1941f094a240c04a854f0a9222f48e2892f124e22bc0a78d5880ef370c30285f7001a007c3048233113a168c03b88a50dd205fc8ab83e10d26262c4ed89bd0d1622c40a78954937b230c0a789bc93b740c419490a893173ed47db86db19fa1a2c4aa4077913a371c6e1888b287251744a086050bee003400f86090dd205fc4c1897d087a1a4c34580771f6922766e185f7001a007c3048179114a1ba46b8898b113a053c0a588f0913b3edc36d89da9103222c440889d029658ea452cdc728ba22926e5c73b2b65371e2fb800d1b86371c2a7843d003e05fc30486e90206005404888bd1362234603a88d0936308cc76b8eb724fa3b8c2698982917b003400f817f0bee182437488bd12f626c40a7963a9b8f040c0068015012218142ff85f70c12367c481804f125608d4119866f0515013e027907e9b8b08941fa80fa9acb35942674d719b8635c44634dc39b7a24ca6dfc36f1b6136f61c48d2493030e244c04db986da34926d8c85b299536be14388ae9b4f349449348a1914222042cf83ed105d367e2ff801523c1366ea3e931692330fa448c4d9181220a2a6c1cc1b230a10726bec5a10a9e17626bdd1691c1935c645b88ab117233be36d8cee9acb05340a788dc9ac316cc0c4899e9ab33ae47ea84511fa134c60f785b51a61353603a92209a933a6c83f4d359ff242e2698c4652715349633795049a470f34a864d219a420dc41b788b89a4322dc1b989769a33003400f823904660d2c1a486e702f53436006801b01a9341e8f08522837306e476e4d0399fe40c4157905299ff0ad41599024850f003400a8091050d33f64be86db137933de45580b511610d96185836499e70dbcab44cef86de5402674c0b9016e2c12673cce71d9240140dd8fa499cf339c75d81b51f95339e0d881af1e0533962498a1c99c30bec9cb830c99b3004400380d299ab347c98b47c18f820862669cd2723d205ba668c27524952e8e00880071745333e2ce80b72a3d332e9fa86e8998b165c3b24cc388f6159426b4cbf87ce0bfcabd4cbb87d20c0c70187ba996f0fd48bf4cb39be61e02657cd7709363a3a656c4a30b8d32a60c48533057d329e1fa80f10441328609b915697cf1a2c4e74bb987ea003a5d1c5b9053203b41114b978f1a238a5c9c5330b852b4e8b892d70e2928de2d5893093db12ec0ce852093cb062480049df8a6621524e9d2950016488a4e7c3c9289e101a4e0c3c7016a3934b0347518ea2306a4ddc38103c526ae3419160934345a42e4400f8b7245fc0078224933f0fa44cdce770431263e2d193fc930302340f444d9829a13624b5d46324210b0e2cc815528750b0616082c3077d25460508043001d25368b8894b8742083a3d5c05b2535014e02987aa927b01ac8f149378cee192c29249318b1a170a002d317000a1b12492c73b1ccd247e25585ab0a0d0ed60708465092a0ed243ed3ed0a9e21f248ec5af2b46170231cc6110c7211dc8d646798cf22426051846c801f003c8b94903801e56d247ac00f2bb1236e00795bc90cf003c7084843801e329a41fc00f1bcd20f600794768533003c14c479d801e554208cc00f02310c36007830c8eef003c6e24767801e2b4a38ac00f12d51c1e00788da8b0f003c2c346f5801e240a36ac00f28bd1a9e0078cd88ce3003c673465f801e53320b6c00f02d9195600791c88c93003c9524641801e515231bc00f19a91836007920c8c17003c9234525801e182a011c00f0045144e8f085f908d913fe3d18007261d13460938e3e885f18ec88d4283807e0a0a027d2c31db10006000842f009e36d46c38d9106b61bf46d8443389560d062cb93c08183010421c404f89a24a6401485850af615cc2c092fd0002013c1a0802907520edc06084f30692313c000804f018213cc71583231aa5030600080c100520edc1d4800106960d04627404f89a2144c1a0804f000236d4292894b1b2e38ac30993bf1cd2183401c86130e4e46ec8f3843300fa090c26083190dd218a427f8e608c1b2124a7786f51cd5149694c84d086831344027860d1b6a000402784d10682144e94c8e5886830d0436980290c1e117c22c92991b8e030465d8e55127639843558e650c721ddc42491e7047e13fe1588e0e868308d427f8e331c5638d422983410c5e389a27fc51309fe08d429284530c8218dc324865506823dd486746558c5e18a47234649a18e393a320c453046a19041a086490c5e2ee474b46499772392a320c00f0e521c9c8678e691cca18bc9204637805218e494c90cf1cd2371c2798d530eee47ac43345259d121494306d299219d149600780291b96184c11a87290e4e18bc279860b1ab218dc99e4513846a117c22b8e891cb2242472044ff846a330c66784531976242465b44d1800235946cd8d871b22112c83544cb8fd60bce1b78d36818339a41928e2a809f368c6da80c10e261c9c6da800105e61c1c014872907760ea42b9858109fe144c312862109ea0b2c0278e151c4214946578e0b09961154626404f8b0215cc27a8029009e) (ReplayFast.packedGroup 6 0x5bc50d8d268473596c2e140d19be620d203bc7412651007e4ae801f00ee0f64ae9823704660b2406880cd04710a1e25085d2847325cc11a85ff07e654d411c86a32086357211cd04705ba3e4a068c0d107b2508c1bd8d1881a308dc11983d9059202a4ae986831c9223741e788eb0b361ccc437916928461cf406888ab29f623dc48a88d680ef257411b82330472574c8b083e100ee08ccae983e111be08dc8b089970b3e03444d1885b106e0fea03bc07711f208cc3974239803e2574143823907420f8c11b8233059202a434182c70636259c1e4859b0e6621ec16d892286370c0c44b88850792166c399887b05b71fac4b142c7846e08cc4ca8e4911f108e63418237046608e44ca88f91c9202a416483dd0e5e01da11cc683047217fc1f082da847308e411b805112ce000416383bf07c2236216dc3e711f20f1c0f68683046a08cc4058d2d10de21e41b687890afa4c5c03b831b06461f5c16b82db216e1a8c85a42c7911202dc72442878d06257426780a9058e392446f8997019a0a1a2ffc68300a2466c11a8d871b6a0b7c351898a850f003400a88b9050e223a163c2c701521a0c72488df132e03342cd85ff111d133e341895d046e08cc16483e107ba237c4bb885b0b3e202c41b88790f1232ac45c8997099e223ca2b89a307f7264424e9158803f007c1fd89a68bff374411c82330e661cb41e786d31b9225da267c59b07820f84399950911bd0fee4ae82352d1e133c34496788697167c11b82330d8a32ac054918d12ed0a1e4948091046a08cc14586af0d5a264403a849f1e59007e4ae82370466370c4e2834b06da0fec2ff88f907c2574c16486830152007c43b87ff0d060db41438885125a166c6b445ff8696271400682370466006c0fd85ff07ba4b7a2ffc36d07f201dc1ba8dae86970d2c0fd89c5001a08dc119801b0bfe0e8496f45ff869607ec4e282d5046a08dc17b823328d20b3435086a30d4a429c81a8f5f212e0454120434b8bfe17dc11a82370c1208e447c81f307c2574c1a582f70eee1a263518db4869723e41f095d30d060fd434483c906951a26456890f23aa166c34487e2938b08dc119899511f227141e3823311a2216c3f18919080927161198237132a0fe4690836d07ba3462397c3c71b7d0d2ea7e87e3139645b42cd9554803f003400a801f047208cc00d872f2aaa1b4c2c8859b069603444e2499587c226526b2c37f01a10bae82182eb1abb3e3c16f8f7c9ab3237c4bb800d003e54dc45c4d0d80ba4a6c1af90ae9a070fa4a6c8d2e99ff0dbc185955c99fb1e0c41b88e299ef16b49054109878e0fa42d78efd080e042470044cf87e2133a428c30101c6214266ac3cd0bd5332e25f93d8960f138491e49db8d4a0be24dec7bb01be38ea4c3c52b057d01de03b89769307052c66a497d8e72269a4a0c783106e277a03bc07711f2261c4c18739128225f24d6c53110a925061e3823310c236c44a0498386da369a03bc9ad07f2260c03b48e58da623924c5c237047236a46d583be88e711cc83d457d87ba262a231c07508c515d62ba857c93630d443888348935b3494499498b847208cc1a5830f0691260e1bf893292f70f94a238d16916f0fa41b988b692db1644471495986de25561e48d5d0e6124c697d90b2925f1a0caaa48cd8d06574a463c73b0e49230e6de88ae9163340c4988f5a915f22bc1bf8d24915f22c445748b58b22222a458c8b1110601dc4c388cd06ea256446388bd06162344478896d07ca34dc6c4842c9163231c2c8892f12aa22c4461955510f61fac45a89639b72101245ac3e907ce22d445648c38d16230a4aac23504660dd4337950505160f94664895d0d0617dc11a800d04661a2c4988129024610ec4d686bf0a7a1c5cad7493199fe3d3c1588f50925f2504337950506da0f94664868b12f922d646888b492570f946c149278616546248ac5af2425242e17f840092070f1c9b9934a91e3256417f896c8bb316dc2a185d891cb050c8b748d1846a08dc1fa887e918f0f0c1e28940917b261c46683e5122a0f0c45bc1870b6a1f02457c235001a005411988a58cde3642450c539126122761ef96129127164459b488b8fd2205c47142b59f7a3d2c15a8fc4910724cc440c3851a491eee2d787ba90ff03c417a44cf846e08e41ec95d3160e0efa21fc4ab0585034603b8dc3001a007c068843f0b464c34a2e817e887f01dc39f85e31b86003400f8179099e10fc45744cf8bee00342d0854f27ea15dc21d84f6887f007c00681790bee1824374892f124e44b4b1d40d1911601dc6e185f7001a005400f860911260f6c0bc843f0a9e1ba404888bd087a26c4068807511010346006801b01a2007c0bc88b710fe22ac67b94f5118d10fe00f8dc3001a01dc44983db02f2222c39f86050bee182426785b919964fd42ee843f0d26220c45b88ab118e05544c548839aca260c478814b1315133e00a8dc300ee1cfc445800d0036224c1ed80d101320e1404784cf110603e4ab844cf80ee1cfc04c8385003e370c00681790bee18242db93fd1002332c21f892f124e22bc89684ce912701dc39f888b1b8617dc0068015003e18249fd80911126153c2a486e902fe10f445e81a71362343464a93cb11a2220a449c5f7001a005400d8d9f01f6035421d8aff2796013c4bd8893135a23944858963079e)))) (q (q (ReplayFast.packedGroup 6 0x6c440828509a2268c158826309d2228a158c2370466265446882b089a3184449942859266006c308828486971abc16542859102268c6de83e504c608dc11988af07c20b2c1428683139d0ac647889a2803f24cc00d8d25071222046b2826306fe0db44d38919115e22f466483e11199006e44188f90562006c49985e5078e08cc00f84070fc6216c461401f803e0a9c46142b192661844131401b9b8622e4499861111be08dc119801b054e0d2c3c5887b04c6007c40589ab1ab1006e30285f7001a006c4a380d905621a4c2688f5a8c2716e44f985510d6634e2308cd651a4917961f28883134d13a6182801e89a31a2c4cb44718786340a224c0bb1c3227d2218cf151e7a450422b8f2c868f4bcc10442b1928e237c05d8996850b16446ca426392fa27a20c7c5af197504b62c894131835042e185874a81ff164439c89ce815f092466d407d8d7a19dc35f405b8e764ff202bc28d007e0a22029c35b005500b609a80590e8500ae02b90a5005641e4844805b0c221eb402b90a5005641e401684571dca4224142903320ae4bb4229909f00a614547fa8d0d208a194c668405380ae42940159079005a115c7729301211100de9c98224805b01f482b884d0ec2211c07f9089005641e401b8ee5005a015c85280531f224ebc1a990af0ca62f1c822407d805641e402b90a50c221974844805b80ae429431e8262806f42241319089015e40cc82b803f00ae429431e802b20f2016c7c88037025a13447ae84e92129016e015907900ae4294308805b108a042a01bc065015e40cc0c790ab20ae00fc02b90a50c7a00ac83c8611275e42bc42292cd00ba21244238ff5237603fc3d58f5d09d24da484a909f024e00dc03e8090831f02bc819803f0466015c852863d005641e4308865b1092211c8dd80ff08623d74844812d04fe415c83492a106b23e447fa812312a2488c7dc87ed213d04b602b90a5005641e4ad28c9d0246425482b8cbd1f21043e0ea89d280af04b41a39069005641e40c79045021e0ac47dc81bd00ae1fbc22442b1868e41a40c79045270e0ac2087c10f068f42241a3937f1fe90d1e0c7834688931c3c858434786b24112183c04b261d0ac60579032850b063c0579044805700ac82b4263a5324112015d1e9206600ac822818fa5324222096cee5258a4222087c92d20d102be015905680fb07347dc402ba11200ac77292c5214a043c7c893af215e0b7c03e8103024609047ae407d80fa41e40158ee52112043c7c893af215e02bc84a92c5214a0104032823b04ba04b448f8459213d043e0158ee5211201f483c92c5214a02bc84a82dd254223bc08787a91eba1f0c9748307056242aa057c02b1dca422496290a50c7a184c0578f691f2102be0158ee5211201f483c92c50082019411d825d09a2049c6cc828880fb00ac772807d1f2202bc84a8127031d02be03e8f91211202bc9d790ae815f01f47c8802b1dca18fc13180af1eba00ec0919335050a4292131d08900563b94032844f068d063e03e8f91007200ac772908926fa4bb485290af031e20ac3cc91e701fe212468692cd1fea114c9b4909e831f0a9c15795911eb901f6844802b1dca019411d825d00b6098c7ae803b00fa040c97690af0f464294096818f213d01f60158ee52112019403e9095197a0d1e3d190a480fb00ac77282631eba016c16e80dd084a4224032825d25da23f409490af05f24a6c52487a723ce01f41538a4b01ae109c5268b8b2601098e02d802b1dca42249e1879901fe4a6c085d2ed215d00ae22490a504c641e4015908902164df47c8410b82160d1a224c26320f2187c01580570c7a115c4a288450c6642ac85786a52129098e02b908904c64294224929b254242bc9d78f90889300ac3d391e727363a4c7ae92e92155098e0158057089211c47c882dd00a61d743ad91e701fe3a4c13190ab0bca4ba49b78f5c88e34df484444498892427c22d892321291126844864508923fd41ac871920d10d1e16e89291d2642ac1a390a50d421abc857909508a211c21a3c63d08ae0d1c07f884e925b1c6484f492980ae1e643d080ff0ec24a6c9508053215e429422886a92129248e844937d1f224b149c695711eba0abc05f86a9215d213e309884e850b4b1449480612446024c048909f050a07344919068925324a41429289213e148c7b549299fea0d648344923a6a23ee248fc0650476097496290a50126024430988450512074c02e8ff488e311c491f8e5e8f5709d41629057208a48743d58f90921f19a4a6b48f78b3611942b548f5800e478a246c0dd091923ae38f8aa10e49237611182210ada252a3f7c02d08aa1fba46cc03f26e1235e5db8afb17c22f7c55388c59282533a460c1432c3e21e2456d16d22c90d8e1e1836290a3126c42848ab8a56247a160c0290581225e1e188c4911f0f5ca3d4889889e4b2a442c5af19ad17662d085d88eef00f44b846278b7627b218dc5a1118101360e7804c85070eb418d425f8c4e0a0a116c22d04bd0d561f583548233033c08c470799be1c1a275c38d09d50d8e1b783628ecf0f348c3472fa6624602344c3df11e9188631095408c130f54a4645ff8b6238c22bec3d319e900c601893b8899f2c24acf42518c42094219ac02906690fee1c0941a86470fb48fc431b87761d9a00bc3e9002d0b6e18089bc858f) (q (ReplayFast.packedGroup 6 0xf8436d895b128713549178be8920f104c20b84190152032406180cd0532256c653868b12de1204675949c903b251c2d5841b12a2520c10483e1128620742838185003e241c482895d8e72247a4a1c417083620448b684d50db625fc4bc89430e7251d24a8c0a9019a27344af841708321a2c24087ff10ee51d44a5c7391351251e7a080c90186246c4a2c2990bbd211e42387529253124c2e048478b6607bc49491830b16211a4a0c417083225244768998925316cc0f7884d284624a2426c41313aa21344c4493781da03a4011492983de1644494890d8e722432499c591082e24cc42686db1b2645dc6d64933882e106c4bc930d0286135c24d92dc925b396c41a4929933a21344bc492387ea0c34110491f8b2e227248cc30508e1213620b841b0832165c36d884c91e3105c20d84190b1a23c23a9c75311a5243620d841903de4cb23a9c18d0ea522fe2c883978792106c20c8239072e4cb23e1c5df12251d4e42287c311f622fc39b87532652246a479c73726511d4e422841b0b56141c3a98839117226a2476c68b090122fe422841b0b56141c3a988390b22170a45cc5910e72170a3e1c5ab03de16443e14845882627aa158c2b12569196e1ed83f30cb5177e1f9801b26191666408946a882721142cc88b90826177c47d85a327964c340548143139a213e20b841b0832213a422c5df11e623b22ccc84513c622fc48685b30322177c2cc81ed0f8524362ef88f38a5a26e245fc4130bbe246448688f30a5e508445f49198bbe14b448d88f39172104c2ef841915fe0ebc64a48c9a68653e245cc9b9092227321d7c18501ba0eba423c1910f8520860c685068bbf177c209c4131351177e41085df11f6211ca1088d2908f07b44dc884513c614d49fa85a90b72246c2cf81890f85177ea1088c9108a26cc2ef882111e6167c0f689d1031a16c43e1482191da277439f8a3307b6168c0fd84190a9e17742f088b911a626e42d4848f0a6a211c4108755091603949fd897491db21144f148e18b421b5639d86d4908b1524422484f8b2a007623d801d09ad21164228413133221142db94950b36104c4c985a311c2507c448849f11d9211620b884513721cfc850907b100247fc21c90a70082117c77348458b6e1cdca788845109e512c453484f939a213c47d88ed882e106436148e78b4652523e1c41b0f8523968b68783262e23948bd48d98a9e34e2209c4131399233600085889197110c8f185ef000e10ea45dc43b0635225603791e08bbf177c29d853513a1177e464852d11951186904939d2c25104e23084130e76178424784a50bbe229a3d5c36d25e1177e48d83e90bbd11862dc84610b42104ca4a44618826118445d873b283e1eac44a465d87c2457c0639157019e197245dc46108261ceca0f95b3114e246447d48a5887210dc003935e913b105c20d8c1b0db648c23fad2850a3e1bc41a947ab882656cc2f088e7091e22922efc0e10f5511864dc89dd1236118447d8919114e1fd445d85de8feb26e429d85dfa8ae234a230c9dd1372168c230852d00b6278a230c1ef13ba16544dc8417083610642da84910fb21fe4407847b09aa135c05486db028622744c644138a5215244f184611236104c46c44618a9e277446688fb0b4626e42a485290b72155439d88d30bbe118425288a688c3165420b841b0832127c23088ed0fea1fec40884790e561352466c54f1199246624f88a488c3105c03a846091f3201440748f58e7622ba478d36509ad23b620b908b11a241ea46fc0650121104e2d98847082657da46cc55511a5234647a8438919b277429485551176234a461c3c706ea4b6c65548bd8b460f848af800d22ad22ee20b841b0b320534915934a8f871f0c40e85069173246c03b88fa915f16e42d185de914b105c20c8e2d0b3a48ca3d5c4190b6a1eaa451c7fb08f1220e9c4847a910307bc20d84190ad61e5c10c48678b46176a432c3031c11213e2cf859b11d921369ff880c908f106c0c48506908b123c2f044df8b7650a226dc4db0ab6137a335c2490cd60a3a41fd1b72cc520f64048cd49057091492147ef9bc21b9c2f2875e8f87106420d8764868314e460d834110f2158440b88a08f5b11943d5d1d904351ea63aa848a8f4f01ac436479d8c0e4c8c053479982b2181a0bdc0432a3605ea128c667048a45841288763053e1b8411a418f8e72063a3b0c94f0a7258b23aec30324151d6e28190028e870124a71471587c2083a383c30b28e51bd607882f88dab155480846a78d4e1b54541815515911b560a5814f16491a9e5888abb029a3132121d1f104851a86194886504851a2609192d28cef09d446c400d801a2542338c00d1745197e00689368cbb00345dc400f801a003a32dc00d15a5195600688ba8c0f00343034641801a4e0a31fc00d0d1118f600688668c6700346bc4611801a20fa306c00d10790a6600682988c0b00343ce4119801a0462186c00d061917fe00687148bef003438345e5801a1b52292c00d0d4d13a6006867089a3003432f416d801a05b2158c00d0ca90a16006864084c7003437a4237801a183211ac00d0a49008e0068022846711942ff401f8412082c1d0801b8ada089200ac4a502610036499801b003e00344408237046626542de82631186269a006c933046a003400a82331b7a229200fc01f1266) (ReplayFast.packedGroup 6 0xc8e45f859106461d6453c88c99de22e3245fc32318f1063e39c88b51add045606f83031c3d04261e4818e820f23540848107022a5652455c305184d1d6639c8c788647324c5c68a7906462b544b0875911231cf4a1547598b5e305459996451a2d0d56a63883686472e342c88a7906460d545598b970f750d56191859114f2126c07081870eb10c8e56a8c3d14f21eec1aa87370b222f7c8b488350f221f542d783850cde322c25085c10a5222443918c5f0dd60c8a1aacad5187a29e43dd81a506aa29e445580df01fa3de21aac0df03de0e1460a83d306020a4c0c383551ff922ae1808b9a914f0fd465b822503260c3244fc68b28ea4f6c65a489da4861c8244cc78f0f221d2c3ea954c912319bc4158722911b1a2c224440d86f61032443c5a30da9069e122885a827b04f40d348718b2221c20d3c06d034d220629282fa90e351d48db965890cb27d44049658908b0bfc6fb441b8b3e1e04437967d101510662c79658863b1d048104207863a081c422859303da106c20c85ad0fb220d4b2c89cc909f1e0441a886f0d8a47742e2484d848a51ba423c73d29f50c76423831d070a24d218ec31d108f26a439c8844903b1bc43778234901b0f1c0c885b30f81201e1f388648bff0f840668210840b08140b98481001a17fc03584de845316ec2688228840f211410388fa8ffb59a44144599841a0e84a5f4207840e1664469853d13711f6e39c83c90b22356cb3145998b32081a3a9c62f086d16662cc89dd0a6e26e22ccca33135208341e081690b2214a420d84190e7216640f785af07d222043ec81850fc2569c0f14599841a0e842cc94bf123516664f1853113710576106949f07460e8406480c302b9157e0b38b012906181c0cd808103c1104e20994c302ca056449b4559892e1712240c5bb096a16940f9822322e2253426883b125a1105e1f0942488270664a5f94c3003e0eac1d080ed22ae562c3034397acce170a1bcc73d237d081e10388fb13c6273420989eb06f2229c2508591082e106c20c8397015211ec3fe87fb102620dc24089a907b615644ee84d709aa050c36986db131a0dec1a683ab0815120639c85c6872f0de4453841313d60e5c0a182091e820f844d4895f0e7220ca1cbc41313d60de445384a10b22105c20d8419072e11e43fe87ff102621dc26b89dd0ab226a439c9554872f104c4f58591082e106c341868b12be0f8438a91990b4a25d44ee84d7101e20648b487eb0f76246c88e89a90e7235ba1bcc41313d6164420b841b08320e5c4d48379123607bc2d787db101a1ffc4098481236a3d042d2814309ae2772240c41313d6164420b841901520334240868b12bd0de620989eb082e106c2dd83f3217a196c11292d701ba27740ce860709260de47a08599100d0e5e20989eb0b221ce41cb891b0ea6277444e898d0f86234c1b984130abe27aa3e1c1990a9a059c4dd4753804225d41e4841313d61ce40ba9581131a257c1b785dfa8ea0bfc438455f8e7216b445f45599466234c2ac891b0b76196a2acc41313d6164420d841903de16bc2b587972425141625d819d02be4c22207c81712d90e5e2d7859112190de620c85ad0915081e47d8753081e157c1038379108a16ac1cb889111321ce42498417083216fc90788370a0a221a1cbc5ab0abe105c20c8397133212844a585bf241e20dc4a485058ff60f84a48847a872f16ac20d873911720e5c41a881b0a0a0d74283437986f221121d7c49508f50de61038f411466157c2ac88a70abe0de424d85ab083610641d7881d12210ebe986856d0832177c1f983af22e10de62d58f410152105c20d8419094211ec3fc87fd0ff6206c3ec8813106e22ac0f784d50b7e061436986db0e6e177c1bc89048ab316ac05484170836106444f89bf094211ec3fc881b0fb2141c0f781850f85081e2af8417083610640a1816502d2059c42388a70ab202a4103884d0b56213c4df84a108f61fe43fd87d9106e07bc2df88f31225213e42685ab07f224ca426c41313aa271c24a884e908f104c4f5816902ce211c0b281430abe105c20d84190b5621344ce8739265a10e46c9484d8b56105c20d84d7102220dc4a5889d0b7e128444648478826271c4cc89bf12ba25fa2acc16702d2050c20988a70ab2271c4df897f0b56247c478873703de4ca4488455987b6059c0b481430abe104c20b841b0ab227544c484d7123e1b6c409873710ea2fa4aa1895b0d0623222acd1b50ada157c20d84190b5612842ac891b103b07bc995455987e608940e793a6881f1d4c2078a33239a0834a4f83a307420324061815d0ab2157e20985910b36271a2acc0a90826105c20d841912a2271c48b895b03de16cc34587d90ff212020aec15d126e0a64110440f8ea6211c207858b0ab2157c2c891831099103e40e815902ca050c20b841b0832277426b880f102a206440d87ff0f9e103c05480cd11ba2444476890091bb033406180a9082624dc14c930b12a2250448389c6881f059c0ac81650286104c46e89171312207c48f86db039e1cdc67f840f134923760ac81651156061448d881f926e237240ec413083620744ea8913137e16ac4a28f410412007c4ce83e1030a1ce44ab8507103e51d24a2c0c9018625144a8481d882620744e38917128e03240618907128a26924a3c413082e106ca4182091312))) (q (ReplayFast.packedGroup 6 0x8142de8ac518ea31bc25089271892133c63384a724e1272e048922300be088a4e3c3ad25ae182a4e2c5bb07ea45c4112819d061926fe18184a119ed224e1f0820d134e224c2c88b77171226ec5b549bdaba217124c9c6db1701224e4d383e1041a52fc4a5899107c6264c5db859111262e9c4ddc36f0db62552449c303112626e636d8bda832b065401149b3832a05640f149a7a0aa269a4d5c60b077d26a62d684930259269e0b38b012906031c011819b134b15344dd49a38db6050c185836f288908161f085a50a8a1c541029156933b031c05385710e29249e1b8892693331ce453340a18a9a25e4a61819925ea189c942806b0ade008c0508714932f01ac0114993978626462a68979298606642dd83891ec6079caaf81590046028438a856f0cab147c9ee852081f706642a6838903ce022ca61955f03c652fc1d683a101f600640508655231e181494b8180931b0f34742497d84ce0a2a4a4c013000e05fa464c539191d22d609e82f491570c1465747ada68e0be2365c14319fd11f62c78537084e1704b34847c897f033c011407b89de01ea09fc6cb027e12fa3abc5930b1e2caa361d2771f51132e42083c30995048645a812114f2232436194210eae1eb42aa873b0cde0e2414092370e4a1c8c37284e929d21bca3d6cb9b060a2efa140c66f071248dc39282810e451d5e455897c8d8723240909421129223240908a7918f21b0c3ab87ad16661d5c1e48b8d1d0a322a3d6c6c30aaa1cec2d182630bba17842d4848f13162cf43d68bd093170994042953a8d87155439d85b912960fd436a89f3196e1784112858b01e6123c14c896315ee2f5c5e486c317a1258e33783892a151eb607087ac8d87119421386c28ec71a0c3b148c992c623224bfc3c929ba53f2486c7fb1ad523266498a7912fe24342c88739119125fe4868a7918ee2dcc2c8875912e125462f286b6921b22d453c8951121a25fc4c583051829262e63b8bff163a1d64a5c497f92fe324c3ac8b3313120f244b6883710821fac1f2840529ba317a4c4c3dd11f525fe63b8b1d0b221d6447188370f064c64635497d97d60c0c5ff4951916a29e44a8830518ee1d641778c6a92a304844a48c1512970fd414d83e112f200dc491830d05324c748b840378326056401b4949916a29e4486c90d18f1251e1e682008d0b0a6c1ec8823059218b4342934509f5244e66c924892230c2ca6848b5916a0484a108121116a244463c855514f2254439b8c8b128e2ccc05b8e2d0f0245a448987571295244e2dc83f522e2178406e848f1225251e2aa95b30eae251a488c8b50242244453c873b0aaa17842478c3d12ae322a488cc79116a048459988871222252453c495d884e11ea45acc9312ba29e41f288b492f30f84ab948b58e720f2445a840692ef0e1cb43474d87b61d324bac3d90e9b0e1c92245ed8e9a17b24b9c59112e3238c3c6c78d236525be2c885c5236e51d24b3c78322cd258ea11812092bf19bca9d92d50e452576090895ba84631e24abc0b701c6244a18ec0dd196d04860908ad4840f02dc4894121840e0c7453c8c15060a322c60a80b91ad6200c3ba812092a31cec82c494b9aee2e32103c31d14f2081c3ab89499916251e4a38b8c8edf03843b7494781c216d43b7c4950f591d5e1f48b8c840f081c18e8a79064607d42dc83f50cba1d5c39b8c8b1666166c71680b7092a1e1c3c287710ffe1df46b4868302420ffc5ef866f0d6e1a6c2fb8c8318be01d40a5811b242a070a090c12119051d5e0fa83f50cba1cec59983e50b3e0a6c691875718a62f441ee8cdf0bee3674337868f09d11d5e1b98cce8cbb168c32e420786461d5c18e402d840e00b2002c207000901ee103807a845b081c1164749840e1d222f6c2070bd91d36103874c8e8b081c3a247578eae29e46458c3d1baa30523abc75714f2322c71680b70f0e1dc461e830326d91d5e53c83c90ede251c3ab8c3317060c0c4a447578ede0f2461e8a790606251c3ab89499c1a45a43f08d048eaf0c0c5be837300ea10043ab8d6c8edf322c53c8c3d16660c0c2dc873b0b460f844a493ed22ae1dbc6418c8f02861df41b98d4c9293457c054936c928f0fa41f38b5a863b2b5418e8c7919160c8c599894914f24c6405b8781128e45a48d993190f0e1ffc4a58d6b169d252e7a18b6726321e1c3ff80b70e82167c1ec89d705360db4185952d04764d8c1654949991629e498c80b70f0245a44a38b8d187a0fb46a849478e8216e41f9888f29f24fb406b817d1e92052c0a68c58928b165c36d954292830c04149857c82ef0f74695824502ee494a090c075024124d61f6818712670534b084913a2b61b1218ec32314f2244c63c831d01fa2e3407081a5123f061c7bb491ba78a046a48bd39d24124572489c32300ee31e2480c59f19550c8e6498ad506461ce44808a7892230f9c61e4323864631e2242c29b07c20fd40fa8cdf1b3a4c9429282fb19c203d407984850ae618fa486c3031879241e33791f6920b222c6b74901acce25b2191c323192523eea63883712d90c8e56a88fb0646447453c849b16663d0c62f85910b5a592c29e8c8291f70c8c47d83f329fe2f7a47dc73d265229e461e8b3310a23052478c73d24350a0614094a086470c8c64948ed9cc6107246ec3731b1523562d788d3ab2e20d245fd6670b89) (q (ReplayFast.packedGroup 6 0x41c07d810d1bc2337c292968b02c71af435d86630bc9041e08380490ec2041c3f795fb021a16440b1838104d2181435687210da6598c43c881726b61712134c10d070203ec66f8de10a4a0a6c024859107ba4d745cb82cb1c2e336417c807f268e1bc435c8721091e1b4c41f85c482c71fbc07d810d0536041c024882b0c0a1ab413491f70dce12d41ee89af2b3213ec99382c902c62bdc66c81a09057337c6f0852505360f749ae8b970596385c66c824f05f2034c03f91b900321bc4b2047ef8092043407d8cdf1bc2149414d810707ba16ec1fa89c522e2469412792931c2e0b2435886ad0bca011c329863920fa124c53440fb81f6012408387618a8a1534134c9ff141e29dc9ad876081f71fbc083810d01f642841c085bd19a6572c537907b04d2181485684a71bb109a61c087230cde09a449840fb821a1fbc1c0810701f61bec41540fb821a1fbc08385bd094e012451a838116020f741228e290cde03ec4b1941724a64bdc39080fd0c16008c3418d7525661b4c053919514151fbe083810d13121bc43f788fa9313041c08688fb146a241e1bf890691f7041c2de89f9094e4d6c84647ef8fde28d2415c82b1469069e34183dd1a8d041e4c4810d0092069c08383dd11f6164466988e310821fac77891d514f9041e0d38049020d069e4c48545021a0f7402485bb034e0a6c1fa89c522e2385c4d7934c834f0f942c88c69078e126c2d688e3241620dc18187831c5a069a4c4cceb197a26240864ceb997a164c47188370f0638b442087eb078e04341f284070606069a66bc6d30ebd069e0d38ba498d316446344cbd809257047788ae9021a378402495c111c620dc8b68cbd05360fd466f852505f624bc70b4cbdab8231a647188410fd635bc5864c598b5a1194249848a94130394aca49f787da2efa353c5930996238a086c0490b7a04342c886a714be294c50484970b5a171441b878329a6533c53189f70a8e1e0ca698a631c6e050c8b683cd0ece1cc436984fb094e47a481546a7821a4d6c3534c4d8fc60bca353c10d14ba164435349dd89f61f6e8f482cc8d4f16b426fc4cb0b890436024810d09be19864b688370f0633da26fc7db15d225b441b87831c5a2e1a086c49b0092198425a8545021a01246348661096a01242a286a7021b06643fa928509be1bc49ee91e10022001c2de84a701a60432353c4b50a8a16ec4ee83f522e2274c28e85bd094e425c37f86a693bb01244ee4661893619824fec6630d523702403d267059919862de84a7009233d402486610a9a201c38b86a79492417a330c0490d4e530c9dd804900f206644fe85370b8e406442087eb19d631343308c588d4f05f465e8faf19ae1a9a3fac1990b761fd268cc5fb0bde1bc4657c6e90e3527b66378c4919aa2c82403c17d212e32bc7dd4109906e21043f5897e820f16440848107170e201c5af4109961a042457449dd93ba27b45298a5f13ee2984504853d093a5a424f6c59107ca27fc5078d2314b927764f689dd18d3319c5628c49164214f4b4849ed87ca31a44f68a491a3234861e484049a331f8c3f48783102e171c29e8d0d959e2afc66a8a889a071e3c8b487e112fd33de6379319164133d663a8c492a1e2c82675c36d07122a0c2044ce197122dac4f18a9e99af14dc29e8ad0997b05f47d8908d195f128c3534639a0da420422b8ed8806700cc229863898ef07dc9ea4c6998ce30c463f8807164d27f66448b3118ea201c61d40e781ce28344fe814b14b13166864835921f1313680c852322760d7c94c90c897d70f8401184bf17d5309e1f084bf0c162fae0b2821097af0dbc5144bc981ca0e3a5e3c3e122ad2efe2d795929773061c4cf4ba78cfa2e6e052846c972f09148b0434186de08e2024c0491736299c5398a6d14ba0f2424e834112d22b244ff853d06ea3cdc2e3434194ba29dc1a08537172e57ec0964ba3897e0b3a5cdc04902ea299c5398a7714da14dc24e85c710821fac4d391d513fd29be537853714d12e5e4c88a3489074754241965893f7124c4fd4b7d87c207cc1df830905361a7a5b3ca232c2a27fa588c5ad04712b265648b8a95ef15bc9b04ad389265652564d4411bd50d064ff8a7714ba053c4ff8a7706822972559c69f0d6d2a8640e852695070c0c5d54a4d81c630aa19cc0290671292e890888921fd29261b9836f157d27b625184a118fd27ae29e8539190127a625c852093c7053c1a049dd894656c24eac571014d24b614d892c93a74a649d791a4939b006425d93d8937f033c12382cc925b0f8490f47fd818e065217ec37d048a021417e475d87861d72179c3c305e506560cd8194897f031c25f404980921ff43ed85af158a31bc25088938b1e234c2e2488b87c215bc25d871522ae033c0bf47fd80921f6c4d383e1041a01242d78c4918d231bc63a84a113791f6e2c88ef089fb16bc49685c4884702bc29240498846224c02483e1153e2e1c250858f09fa2e2425a85a51612151438a915716d602a40a183750fb61b4c27a84250ffa238a27ec5392cce171a211c89316ee01264e68205009213f482a8c5d18ae2afc29c842289fb27141f2859111160f2427e8539187626fc64449d186e608e2445cab70b5a126c18195ee809308141f0888b138a033c104804923dd222e2c883e513a2222c20e49d1956e2b441819560939b) (ReplayFast.packedGroup 6 0x1702024c049158a44645bb85911b325942172c36105ca1d2a449c9f5180510ae024842b1126164455b8b5f0b5e22fa449c42b009244646118ab111262d52215c5910856335c50445ed84ea0b32215c42b0b1e31ba215cd090092446406885c4885310ac21485ec9a1301245bb4a0980922b14504858f159d28265048a9e99af599c8ac40ff87ce03fa554cadf19562d8235dc3ef0d751a1e61b883317dd0ac64b794750d16158c9eb414598062c844308c6e80930ac439c82b1028a30dc56785ad00921a1c2c885c48d0f21043f58d93182101262d683e7009216442e2883710821fac20e8bd518ae1414122885b165d0516158814519ae1a1c2418aa88d0f0f9c3438d789553275455440ff85fe1a2c07f4cd78562051402483e50d0f14142c785ad2cb2292442087eb1a4105160a28687161a163c2d69659106e1e0c4fa8bee8d0f120c6ba4145828a2adc241c58f0b5a120a0a2cd0907ce163c2d684652cb220d441b884122da1fac20e814515f62c5caaa916509671a0c66b4145883a45b43c1858f0a0207b48aa934b028a55548b287d90d0e12ca6d5c3dd12cd34261f3858f0b5a5964544883710820f243c1916d0fd64554aea955522ca10140a180a90d061b4c1938aa71a122afa6d4c36d12cd35e62c785ad2cb221043f58d93148a0c0c6bc4d9387ce364a53fcaa913ea29fa6c9c2ff22e935d65578cbf15111f361e38d36856331bc6c985ad05621f344cc8c2b0fb7375460147cd9aea25bc51d42b19b261f6c2c88ac50a0a31246158c0305260fac18583710f9a31d42a282b11b3242323e6c3cf0a72053c36d87cc9b271f6c5628049019a560461585050b2231242dd8c750a72364a3edc7db18de2c84afc8c028fb72b146378d991b52151459085ad0b22170441b87fb0f06592c62486e70d8a4c5c054814309f61094a2686830fb536a62c885ad0b8220dc3c186ac999b0534622448189a20892158c5bb096a120466680ed024a0ac22efc3c90bbd369e142918e890316942dd8481019225326cfc03d0255366629e8c669b27364c63a85a5256a25340b98161126d364e1e7830b06e20fac36d814f1b2a0cbc14882930f96300c43a83e1281a1cd2282c5bb0a0a364c06480c3126e13441114d958db60dc4185814f0f99364e2dd85051b16207c268893708d5364663a89271891362e1ef81710411361e5f280b91845360eaf28c2a9af3454c55749d58b5a25ba235d171075a27544a642a588d60a926bacc2b1ae3300ca478c6e9acb1bfc38b85229abb0f2411c4d5b8dfe1c5c290489b80a2226c1dc46cf94a2039451140f780921b3c07b85e3146935664ff853d14d9354641b8967a2da259a695cd2b14a1351e01f8d4691b709142878d470512018c46d80c71499351e01e88b3252534ae9088a2292cf50c44b349abaad626aa4d7d1e9135e0b2a692c86b053609cc13291ef19b612fc31185e49a33500c9264d0787da247267bc529123933d6900958699d7014405e889b8d06226a65ecacf2c2a2e1a634d2672be5118e29e8462956712d441f86750121029e14e80a6907f010401e84f68ceb018403294288493092414544b9907e2ada07bc0490d9e50ac07b86cf009219d407b854d0a8a1b3c02485bd01320e1455985bd094e025c35e86bf0c9656ac5168a4b17990d2e8de8bb715f65a44adf91bc81ef012436780f7013103ee07080e316bd03de0248387070a0dec36783d90b7a025c07b86690cc61c0c25c841101f603f41d694e306963e1a25cc3d903ea16ec1f984b914fb29f429040f7870e0e1404b837b1566346425a84a70de21af432591070a4616ec07b8f869567129c4fc4045808a0b3a318c7230c621c9253ed37f0a3929be0da8eb68d9f1cf402441bf85360f64a1a8822835306a475b8ed5037e3b722c1c5830d9d29a63c791690f0645b441a8ec0949b09146f7918e84e34bdc13885229417336495849f98d7a01f434f49ed894e3e1a41fc5c7106a45a448a883f16b127162d796490f75269e91b93a08c6318c440e462d859e18b4164488b896a222a367c5810d9e0efa4cec023097e029a4c8c29d133920fe5a989e3151d12e625c86cf061208d207dc007251a341a024c0fb1332012226dc389175d05de2c985372cd903ee41f817701f61d8473f8b7688f311942c78829234211e207dc83f02ee31bc07d8969159220fc5628b77030e0ed207dc83f223203ec2c784a122d220d4af085c08987469caa141779322136c2c8883f18de1284ae38b210ec216b423281ed0f021e1c3c187d90ffe20dc4148d690b821a0c2618c750dce05dc5e1499189b6012441f8c490b2231bc4f695c716420f3c3c087870f0a20143ff87cb1ad21cac4c48ac518b203747288a4c93130c2c0a5953e89b720fc02484db1bc205d424289a70b22126c39b85bd18ea31bc5628a4d0b5a14e42e08835100a540c34a84a702c5136e102883f189226244c88591093631bc2d68c750db62b140a785390b8220dc40884db084e319a4c4c83f178524c634885f10bde02bc55948fb88be114c785483f8e720122415c53d12391fbe3be93748f5b12d42a293268ec32c84ae386c48cc3149408340fba3662dda024c0fb14ce03ec02486608d7703945df46ad98ea2c844a78ac484d314dc52f410d81c2038c5aa410785360f749ae82cb1c2e1adc66c87ac81f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e407b8e01042e0fa44554217817212842d7858f072203843b6878f106e085c08d81b70b8138062c78ddb29621e1c3ff8d6a9bb71ce45904ce581ee2d1e39c8c0295531a749f04a138eca1cdc02490210e6e0fc490d85af01320e1457d8cd7176d265617b8d750b1e061c1f68d5912391d9617b858f1bb626543b29158932b376c17b80f7106e23568b68b428ecb128467244c7940202ec50942f791aa0bda23cd16912290e4623285af03de45b43fd858f18061a2c5f48765289a1b4c2548425098e590c63a42f785ee370a1bcc29b13290bdeb3382f706f2380217bc3791bb62aa40249119106e45b42c79475168e0f8406691990d061ccc9138391079e2d840ba8b71092620dc3fd88350b1e1194b2e847885470a8c17b4e0b82e60584703c0eb01de008a702c4272899373ea3a8c0295532aa446ac37911aa366639c8b7691ab1ce42d788d50b1e124c6cc85c095532aa46ed8dc3106e1e0c6e74aa980920de42c78ddb1b8620dcb338aa89c03446420c4aa98f062b7c7218aa89bf30f2446e48938f062c8465594c707ba31221c9c89316410de602483f106f20e4a6f8c4931239377e2d78dde968b1e0c65589f51689213e1ea858f109d37b61ec94c71bd90e4e0248df90b1e0e4c574818707da20ac59343939c020e4cafc8b5087273d0c7008b6b299e1e143e587870ffe1cf42c783d90536275c6f8836d07260d14a96846509261cac11d953108fd380e65589f517f538062d78f430b1e234c24985c10a7a061c1f696110296313a66bc18707da335a6fcc0491bf2376c5744df990c236546ed8b509bdb20dc20c4ddb8b5e234c20c4d9587b2531c32dc8371b850d2e29b812c863f14f459342dbac662c12024c2db186e0b6c1a58ab70b1e1cdc024865b161a4ca48df8b5f07c60c7a32dc65b2bf22fba32dc58f0e6e53ec5af83ed063f061c4158c3085cb27d424e961a85b716446ca80f700920b945678d7505b62e1c18f865b165d0c7e6ca82e514e603dc4288c1085b729cc07b8c110602084c2d782db138a20c405481c100e62f5407e83851f290b960248d9505ca0c7c2e68dd501ee0124507865b1445173607b8b51160a0fcc1ed9251173d0c7e024834b1b2a0b9439b85cd10a20a4c0f68a2307e60fac18f921b14b917366ca80f71aea07ec6e486c50f0620dc2d692811b5d0b966ca80f705ca2abc44289fe85cb365407b8d750b5e376c6f683ef2426061c3c787930f2224743aa87d50a720b940ba8a77110a1732172c18707de16bc0f780f71bf2291406f82e49bf30fbc0f78885279a2972172ca4517f60f3c1b8830b05ca540a6f6cb05110a283a6edc1fb1b9232cc3624d959b2a0d2c0248b918e6e2e424a7d1bf075a50046ed440da99e253c98b8c571912050c206431f87a61a2c4fa80bb0f021e1c97087d70f6a0c7a6cac04906961cdc6f68d95153e53ec9948df5955e57e45444d959bda01241a587371bea50041f58df907a637f414995f91b2937f69948dd78bc62d026cacae9164e2c5c1f985bb0a7a365496b90bd0bc62cc4a4285451bad37e65a883f326524a04605921b160a12745fd85ad2ce537d61f594011be137ce4a7931728322e226f8c73729f60f645b58df11be62ba26f8c3cf06160dc40f694cf2a5a1e043c3878504761f5c3ff87cb05220d14164872b2cc137b6024834b0e6e37b46f84df3a37e0eb46ed4df18b5e084c6e38465092603948ec4ded87de16bc0f78ded2426061c3c7882b28024f346274ded87de37c4a008dec9be3061c4158c0a9bdb0fbc6f883ad1bb6061c4158ded164d376e2f18dda9be30f648df925115f637b62d792130f1e1e0c1f781871056533c6274de98926586a6f3c4932ce537962d791d69bbf14e4b26482b893a20aa6edc3db019a2654a978f409bb312844fd4dd78a7a0b7c975907e869701241a5873d1723178c5ea434b89260d2a158c58f0561196e1ed83f30b764e4432d940324b634ec112926504112d5ea3a8a4496a702e4adb4b43a8ea2d42547c5ad0b8f202420c44b986d21ae21a5c0490696163cb4b85c70e7a45b425c947514fe53ec2f18b9094ff2a3c29e8b5689731cf453f9329097129fe5a183f329f6486c2f18a7f15d92d0e3c18adb151e27d45a98b4319c30f5c1bd89668b8f163c2d785c5106a45a49098ab6897342842a2940109710d2e024834b0e7a178cb06434b8092171ca00873d06964ca4850854519c10d2e39e85e3214202642a2834a97c7375c54f45c781a2171a53fc5c7106e1e0c4fa8a7f2d222f8a16fd051207e0b7c84e4b5395b65a445a94dd795d25a445b54dd39596109c5684dd1a4222ba26e7cb5113ea2ba26e4cce9141e02ec5224dc7956e484454f4dc38b5a10624ced61516bd1b3e07d86ce88c7128c23149898c162672406c3ed101909461bf8250868b0f344c44339868a0ce26e0c5a328cd36fe1ee9458946f14ac51b4dbd8a5e5a126dcc0f702411a2602f868899d7040c67542e386de0b8a3e0c3e90f81185e0e686169b6b0f547774db18a66585a08cc2c5023121f62d0887c9b5f164c2e04dad87ce0fa45af442b878a08e2024c42b0092125c63f476386fe09143b14d798b2235726bac49b26b534862c983c704711f361b987cc9a13124c24b8c6299af052cb08442b892601262158739185610ac39c804894130dfc38e48bf8b5a) (ReplayFast.packedGroup 6 0x170441a9169100a484c695823316fd0c8e63c894f06450ddeafe8377083110ae1b8898286ef14cc2c783770ebe10ac6cc475f8a663d0c35d8ae91bce2daa35dc5330b1e10ae0c484931a0d0dde299858f06ee3664615818907de37c21bbc5330b1e24a41ec8835106e45a43c1921315d20ddc478837b075637ca20cc58f171a0fb40c3882b19050e5e2d58b92871b16ac299875e869b124c35d427384e650ca068c5af01a210620e2c0e51d21069e0d381c500920e320e2c34d034e163c02481c5072e29e460a8373078a10ac1f284050fc21fa48b4881710b22e342e785a908311fbe29982388edb0f141e18bfa838b163c3b683e50fde04842d581c48fdf1fbc1cbc5ab0a660e5a455d05516460824419c56d105b057c49b88328fdf03346b983e1191e23241b9853920aa08248ea814302be1f943f7881e8edb0f941b9858f0eda16ac2998d5c8edb29e462f95811256323a3b2cb511b262d7a396c5ad10e110ae07f8c3c869b069c024834d071b040c25081212cce20b21a6c1a70b1e01241a6838d16662c142d5853306e60f94215438d878e0e343b289de871b0f943b68c14869b163c1a6872d0b5614cc2e18835108245a43e887eb2bee0e344558a0f15d22c3414d83f501e20dcc1f2818d05ea34dc12e947891570f1c3afc3e513a10e362d585330b8620d43e883e70ebe0e341e38afb06e606348e083608ebf170c42087eb07ce470a396c58f069a2ccc1b983c71a6e1f8c8b6858f12aa1ccc36986830ebe2f7a1a6c373069a16ac29983e50b8621043f5841d04720f1c58b434d87ca0d321bbcae919562daa1a6cc5f1a462cca16dc3b3074a0d320e2c533079227420d3c58f00920b6c1bb81210a66531453384a10b8220e43be883722da1e0c3b0920f180622ac0c68bc306fe19bc28788db00e61b4c0e2872d0286069a455d4c50a6612842c785c110721df4624818d06e2561c633437785b6012445581210a6616ac46e84a106ee0f6c46b83f324a2234a46bc04902420ddc46e84a10b1e14cc2d585c1106e45b4299858f2c2a2d0a469d20f173d0dde02488ab0b1e048439e911d034a235c7a1837711a5235e39e853311ae53fc1c283e319522dac0c68371200d23762c7804911560484299911d16cd235eb0a8b4091a72eac0a28b40915722ac06b8dc90e7a3d7a455c3d9009216f445583f311e2494446b48ab91a636e429985ab094250044558be291a7163c0248a79141e277c41b8783195629742998d3b16cd22ae2c7853311b920ce111865b85d204aa20dc0f126ee329a16dc2db0b1e012420d94c518f214cc2e1883722da373cac08d910b0e2f0a20dc0490e7a4ca40d28ff7031a1cf4994858f11561cf4994853d26290b6e024841b0cb62c84024889105b5196e41994c50cb6234c5ff89158b8e27d2469c9df106e1e0c1c9483387e21cf441980f1194e178c9fd83a526ed20ce6ca95fd1e86163c6e1883711a62d1223ccd9d0a49106e024847908362c8439e94fb05b72ccc29982da8837163c20d8b3288f30124419858f08f2277c41b8783195624341c98c4910b609145e1490d8e7a223ca7d8e0288f331e442384789193232445548338b1e20cc4ef8533106e26743c1916d028a32ac5a18b7719c22daa419d5fd10662e3246ec8d30b8522aeb0a8b8c9067484c8b4884e88f3218460a441b961a2ba40a2c3ef195101260a28049159d085e3f0841b22e901260248739042d012610b83e5028a085c1b98049079210143f4881712da29ca024c049028a085c01083c908f22e1c2d788dc88f30fa45c34217842e05146374217828a11e410b8497158d11e623c8961009111e610b8049106601240a28b2f0b223d0c62b8cab0f0245a448a8b86842f051456782170e6e01241f88145237e3d0c62b85bd165e11e45c3802101ee035c5398c11016a0dc45ea8385094e3d9223cd4cf08f21e0210bc04907e21cf48df8049028a2b3c2c88f43042e008407b8a73165e52e46084217970e2cbc62b85af296a533a0a2c049042e0514419c5bb0b9e35d2158c51b0a2a1c6a0a2c14505621a141588833028a085c39b932901ee37d2158c145056220cc4cc80f7168e120c2c785ad0b82224e29e85cd8e72319a241c90d106d0ac64198217028a0124158873701ee4ca46e48f432bf22c5c23294a30da61b6c57d8b310cde0e142a287248563085c0a2873700924ca441980f70b1e29145828dc92bea3d0c3c3878517f61ffc3e58d690e560d120a2c145106637644ea883301ee2abc0a2c483092620cc10b8145223a0ac488e80f71805092e125828e8563299c05c82b0828b20cc07b858f028a1734b4b916d28e91736024821710663d0c07b82130b1e17345228cfd1c050a8e5d382a308d920ce10b85bb0b9e01223b6c37313dd1d968ed88408cb7163c449865a872316b417bc4cb0831085e10b8a9f05ee085c1c886858e722b121c8c0490e6e0fc48df8a892a4a2abc05d89f50f0e1ffc557868b196906fe1bd838507b20fc41dc91ef104606fc34282c100161b7c18b42f7842e0bdc1c880f7158a27fc4198aae87230bdc10b8049158a124c2d7858f0b8a25bc41b8841155e45b43f595552b761a0c1b6963f151225fc4b28abe85ef085c02483f10e7a46fc2d78a8910c237b45574217842e1d946cc82170eca1cdc6eb421785ee284c4ca876519ca)) (q (ReplayFast.packedGroup 6 0x12ac698482b8b46016a3dcc4650b361a2c18280b91ad64e2c401839d0f7215f2365c68b28ea352c43b46a18b62526a325c59508ca12444ae40458cc6179402244818b621194248848888f716ec240411d95ae04743a085e3154d047656b811d0d422b14567864b13fe166c232849510562a7c32e83f5151202dc71687870f0a1e0c3ff87cb0fc635a423d8aa7084a1a0c39d829b1bba21ac5cb869b157e374c179854f0c1a1cac36584fa905727fc414c49508ca16d407091d91ca51476302851c8c97192c5534775aa4e56ea325d3eb153e50e4544873b094a1d7c337892500fa1a74292864b157e2924185952915a2153c30685d90e362b5437594428c970a6c1ee918f0c9638a2224c44923562e5a350c6a1159d1d7e33486910d7d1a863508ac485871b6c16146a195ae04743508aa7156e27fc181877510521d7c247895715111d7e2cd873b27022494341875f1512373468648298b7219bc39d85a307c224c438a93ed2552374c82547759ace27fa350cad7023a1a8455346bb8f2e23da350c4a5124a1ceca1c86a10ebe2a2455f8a49153e0c2c2dc952927da2b42350c4a5124a1a843af8ab714921aea3afc66f06fe38a491a850e8d770fa41e481ef04261cec55f830b2a522b442ec8dc715aa064444c84708d4350e454444499d320c3c341836d1a590c3e122918f149a0c3c459411d95ae1124567811d15890c761d282a11b75047655786a1023a0c144ff411d8d4227fc05c84951ad61fe440191690eea394c08e831d153d1ab6ab696268d432b3c3508aae8c7718ec22146a18d16129439d85e10a9e2b2c6e9849120de56ac848465b87be338c0af8607041d11262248acf156e2abc6ea89fe88932b3c56b8ab7155e196c252873b115e2b1434584491511196e557868b0b36507c6e3854f1596374c232878f0922228a241c505115510b62cd8482834f0f9c1b7830b085a069a168d26705a1192e14d826505e2188c142463fa21644e422a8f268c7724f4283456793c23c22284ca811582055455c45078c964a6417c44d9879e042a002c1350009120e17f83e717cd10ae25f915e84870dc41218caa881b16b445c43978c3a1a821c6c5912aa9068eaed89c903450dde1bb8b13029e2ca21bbc14b029a31420a2c59102c2051439c8b9118dd05160b0804906ee058463781450e7a4ca40248161191614cc65e41458b22051439c814502c201241bbc3c9071a322a0a2c591072e05140b0837718de1cdc447437789060584597853306ee315a1cbc14502c20e5c69d8c6e872f120c1cb88370f0605845978cab18ad0f5e1508022828b05845c3842b028a1cdc02495fd02c231bc1eb92130f1e1e0c2068b2e885705845c3848302c22cbc0c485330856315a0a2c48302c216441cb8b2f106e1e0c6558c57170e05146378f43186d120e024816119150cb61b98bb886470dd41e18400834f0f141f3890a82c3069c39c81608487052c68f4211831a04820b9c4932ca105860d3858f009208441918243065a53145a387590a6605cc02481a704220c8c121832d02c21d642998b4707be53142c785bd161231d4255868b090603c42e78ca70ada4cc4232849319c6083c31f82e9015201b4098938b13b6155c74044838646090c1968c2b0092069c108832304860cb40b08759031a2d1c3458b0918ea14cca6284650926120c2b685070152528c36984d88a0f0f7c6c5882d041113660c687370b7a32d43fc881b0a122ebc375866f1411120e24984650d160f4c5848c7509560f7c2c7820f01524e2c1cd850682c30124108832304860cb4a6281a702c20484299858f168e05ce241899882c308441918243065a069c0248b470eb2312434581610bce31d20b0c493298a2d1c3ac830b031a1a2c1e585330c760e841d2846502e603c417d81610d2a02a465a85670ff105cea628b470eb20c2c0c6868b079614cc61583eb0526058405484d882c34ad40b98161126e196c40f463b8b4a1a2c3ac94c524aa083c30380a90a0e30ac653806d08ca32d437a87f90d2a159e40284888a0f1a2c1f5829309b332d43fc881b08331f5c2b38506865b23cc0d3424384220c8c1218049034e1d7c3ac4243a80201240d3832d2bfa069429983db0e6e163c8df85e301320f8c93d836d083206244158fed13363f8c38287190e2200d40158fef1fe618ec30783290485106639b8dfc865b1cdc2f18bde864708440d3804906461064a62832c8907128424185c08833069c39b80490bc62f7c2d5853315f6163c6f4890c86470844191432d8b1e2d1c590875913ea14cc6f4432380920c8c35d8b512bf22ba2191cc152bf22cca108c323034e01242de8419298a1d6426c8211189222ac5d7866f06fe38a428780631a8e0242108c3e10a660a9c2c783cf0d5a266425085c1106e20e43e487fb10221df442c8c750b4a06341b8830b2b0e071c0a18211015232d4414872b193e0cb242cc6db2a8d1ab61f080cd2b02082463a81430db6580c6d844d98092069c19184190eb2531459088591892163c26c853309262c842de85c1106e1e0c98b81432c622eba26ccb210a661b4c3738c750d5a12ac26c48ab87c2033445548598a66379a20cc73729f50dde0c6842a864701240d387370b7a0ddc19184190ebf1aec6cc441987c2069c39b93fb034e1cdc024894f2bfa35d436785330b1e) (q (ReplayFast.packedGroup 6 0x286c42692ab1bca119490886950f1e1e0c66282df098a4c5a442c0f7133222145a34a09830603445bb418398de1ce46378b87009229246698a13030621345e78b2f0b5e2822524c5af079232ec07b8a48942716bc024876114260f2465d8a49ab3637da50dd21124720e4a509c8731b71260e690836d1305282690889ef87aa29a20c1c591079216bc9088df70f1e45a417f878322da20d458281831825277e2c88bc893ab2d3429b8b4893a32e243f091690b5a36d46e8499d8cd21c6a4cdcd410b9126560728ad28307060c398448d90de21e48b487890432123498b496783361b5a210c5ad08410c3e60f8287861e508c143455f8a6e128c2e04287861e1fbc2af8967050e21345d542878b2236e40c88a51050e30da4c1c3dd1aa222e22afc30f12ce157c0b785531a4e286c48388a11305157e4b3830f185626542af8c3b187a21461f4859110a1157e2a6855f17de2c344308c36932b259c4c1cc2b0b223bc45284967809e2d7a459c907114322a404692d529bd214629595a888fb127423e47618a9a157a02cc21b000b016400281fe861f307ca00830f0ec11fbe39c8c2a861f1ce41874761956e013c3f7876116aa2b6c53f83e506e616b469047618ec21fbe2d787ef07d237e23f7c5912c2a14f4610476196aa1fbc8ea8b5b0fd2205c0ba85ad11422d6218bc80929790c3e55881611845013e187804f1a76307a027c30f009e30aa160c3170581015e146805724450c4ea019626861f013c1878c4906260e145db4313861e013c9308c48861f013c4598313233a10b4a62876103da164c63c830f0e6e334c6378c7509261194255852b0b7e331441b430f885a31e43b0859303da53141878c75095614ac637849308ca331497347618c222c82189cd3b009e22cc4b3885101ee0f746dc89830e6e0c4c63a852b14ce164c0fd88bf106e1e0c3b0498387ba299c1c085931aa2238a428c96714ce214460149679a76259c5908381131e26646378dd5168d259e5908381131e35c4533490b828a2b12459c04f028a34ec562484fa4a228d240fc53307f714ac568424f8a66063e2988aca809f1ce41fd824f031e013c40f85ad162e315c62f868709262fec9078531189d207e2098b168d0f105c591897902b215c440f404f831e093c1fd859303da16b43438c5718be2edc232808d28de22a442786a125b231742a991e9009e313a343c18f049e0664a6180ed0a9a09c44548bb689734edc25c4449892e313a1fdc24f028a2afa127c24f031e0fec2248611161a1ce46698381187a30dc61d88612c422fbc6d588368893051455b43fb885a0122187c68707ba0c4a128c3c505fe4e62127c73907f6063c2248611049e213457d424f849e0f741c08967106e09441878dc317a909461c080a911663924294868310aa09445ef424f87ba242ca5f80cb049e3b3a459c0c501960a640f181e701021b5a224c3fb031e11240a28483151111261fd83e7031e07ec0a28aa706fe09143378449061e143c1d68def1166032c09182210dce4862482c4bb126d0fee39c83fa8d0f0e04693816f0aa645e40468a1a885b153421643fb831e0fec3438611a306520c06480c30c211a1e1fd83c90b221a1c2d68b05182207b46e18465109e20dc3ec878322da4554b3184c919a6304a343c5911b261fa440b86871b862cba343cd930fd2205c3f1878305fe0f9c65f8b370b5a060c6698c88885b242c0b5890b0332021c0f043fb828a2abc0a2842d159d063e0c78905183e1ce41fd8381131e36e41ee8381161a259c41b89ad18610fee39c868714a1063e0c78db907f6297418183e710d2128c62743fb930624140c78381131e0f746dc83f91332283c1fd8a771aa228da1fdc16f048a28d2189c3810aa61b9c1fd871f0e4a0c4ca604983831e260c6dc498f82ce520c67180cf018e15b414c8223290e077a4c1c3e70606126c434418f831e1ce41fc95c307ce16441e485ad26b6482a45fc49b117d1fbe2d583e507921ce42c883730fdd24164828ab70e7216448ea87e9102e238c5284905828a1ce42c8890513fd25fe29e8cac85b307bc0c38899042a0b7416c93e6857b49dc0218d9e81b3036409542038b3e0f2c05d82bd28ea21bc43c87d70f12080a461c59f118525b61f7941092cb167c10b8d2d29ee547a20dc3f30e7a10441d2841a857b1a2c05d82bd28e924c6226893092bb544438d48fb8016001c0d5444d889a23ec31f444d889a116422d8f0e92af426c77081bd1f6925567d88fa3036e3ada498d60b1e4924ae025843a9253001c0bc42d1ab560b42486c7fb0c95242ea618b01126d184614c856f0ada089411183ab01da24dc308814082db4824838409fac0203640b6809e81d703aca6442a987961f24154874a91e70bfc5d448f186162ed22adc7790ab6552246ec52f1e45236e3fa94c28fbf1f7ca1748d788ca1a82469c16d03c11d3e3d9874e91570a6c455481f819a24dc40f819713110a5e1be8296841705941054297852e056c6df48c982b6077a128c381011a0942455cca707ea03c40c9819708360a143a2425184a2143a14bc29b052d1d16046812a8db31d1462546d782b605ac011448d830a4a7a17ec48d05e90a5e17e8da6845b0f5418581470dae0c9c36c874b06c20a5c116423186de3182117c22f04621f5a451c741131d223e9348d6a905b) (ReplayFast.packedGroup 6 0x10c453341538b220d5c090831107d256a477881528567064415982be862312cca11859106210d5e5cf82ab0b223784259854d02ce508c18883e90b5e19bc126852506ae0374aca821b091e1e3c35c916d125d0d5e25982ab02ce09341c0859107be2aa41a4828303ca22040c283ab0b9232c43c786d311590d261268aa90506149444082f9075633441a4431192e228ea159cc130a56305210cc3e909660e042d78835106e45a43c1821925e24552156c5af0b8620d4b298b328557006c1558b5105562c141558c13063212cc0d6859105560ab4016853718150ab62599481180507fe3368d1a82a7290429b8a3c805b0fa41ea85af03de170c1c782bf106e1e0c8b692c903fe080400287310e66054c04d8615099200b4662885308d2119434642ab80360aac57483110b220ab420683d1106e21043c1916d0fd6581c39982b31a150ab625994810556006c5bb42ab8622164425981ef0b5e170c41a883722d245b415683d30e6652041558b20855b0c442c884b329020e041e885af0b8620dc3c1916d0e6659f493c9607055a20d48b481ef07da34bc15f87d718f20d5c2a690d685570fa493c8d7905561722188c31100362e2429b8b7e86230c4459883110a6e2c9a188c3110b5e07bc2c8848d09fa0fa410b91690b92086c10b83d1063212cc0d689d9000a1e0c3c587e310f645d4262840489fb3d0c63a448d89660e041e885af03de14a429b89ef1b6a1b5c3df83e9042e17248ba840509fa123404695ea8f7f3d0c63346d78b5e36d44f78f4309660e041e881ef14be0fa410b85c922ea10140c284fd1182078a27ec3d1098b202c155c2ab26f110c62d7878d0b850c464b9831088433bc45904339860a0f948ba431186720c4400d94b915ca14dc570433980362754188c01b06222b647a18adf060a0f942104311862216b4a5d431180362d42130cb532b122d2a12dc49b09f905ae0c887c082b71b4cae240f391f649cc1d5831101e5019e033940a81e723ec0d59273272a01b43df401b896607d41fa801b194e065c07a838101e6056c0f486d705420ce4a37415b89660fd46538197297e0e0407a8667238a0744126825b119e422a079c4b3003603d41c08ca7032e064c1fa80f101e607a40b5826e81e712cc00d80f50702329c1fa80f103a24ddc1d280f281eb329c0cb819301e20fd4043808d04dd03ce9bb84c50255006e1fa84b301e6520c0b39183297e15b400d9171243a0e045e281e90e124f1c84540f387ea12cc1c0826101e6056c0f1819301ea022c14c830d0542095e12682f5110209d4370834e81eb12cc130815b01e60fd4a5f838101ea095a0adc15b02d6073449140f589660fd4a5f812104c203cc16386d3260241fc29889d081e7098425983f50b5a14a40ec81d50b22088411285c301e603d42bb89950116270c491426189660fd41c081f513be09840f481e702d60a64150833928d909864ef84b3070210c413088c9088a422c0e8824d119d23264648922919f09841c083f50326074418682db13c245c2218c4b3119e0e042d6843093bf12cc1fa83810b5a16444ef81e903ce056c0b58197061a09ba4efc529132a170a4e8c52b13a110c637386d30b2216f429487090e1a170c25395cb106e10c44ef49e1910215dca904257869e00fc12b935503061c824efd16d22f6598c58c4995906e1e0c51a8995173d27465358b251c3a301a4e1c84302810e4e1c98c6e932b52f457d48cfa90212ce46781450966063c0248ad4896705142c88049096657f42e18a9f2caa2b524b6c73918e9242e5748a2329622d4246ac3e5162105860b08acc862f0c5c6d744b38966233e18c80591e86221245ac3191e860162442c1450d0921162c9858f1509159eaf4856713c24dea259c31900b212cc1eb85ad0eae05143b1c493159d1d5e0a287628bef1bfcb2344b3863201641fa81f50eae12cc14d8b970d1e17da259c049024216ac0a284b30ec72abc0a2896f159d199e133866705191d5e0a28aa684b71b9437082830a4a096a35dc70d069d15761fa93770441092e044824a88f306c453743d787ea07d414d8cdf07ba11e420f426f87ae09ba262c3b3274512ce24d89fa811f018c04743fb876622d21a6c29b07ba53b20b0c161150d0b7e35d896c830717cc6784059a802242c39c80d1061e0514485818305be16ac02c8b0907ba0f24697819115121e3c6d487c080b30c3c06881451216060c16f8b090b22233c557805915110b7e1fd89de83070514027890b01a216ac187818315321b9c16f853115290b7e1e4859107ce22e42ae883705fe45b45458a8d0ec655520c1c3c90b220f9c2d58a370a5620dc2ae916d05fe55548b28a8b09662a320b0c86115590346a0080d081ff19bc39240d1861e013c0c1812101a20b7c07f858f0e720d3207fc16101fe2d3c4268b3c82c3058454d42df809e0c3c0c180d102422e0c4e182df035a13143ab8b2b00b2303c4268bd080b31ce41e385af07ce364c10b87e31b6a45a43c180590b91131616f8873181e1ce442240d196e631ac3ac80d088fb0484439948317fe02a4345847d18c90b7e0a28acc83070c3c02782df0e720b7c0c1858f132a012426280f70ecb21345a044c58092131466989d10ec913163b080f7142a47d446a87e285bf060c024854d223228246cc81ef110a1d846698b2118ea)))) (q (q (ReplayFast.packedGroup 6 0x2a404f8a4514e62d5c43b868b0ffe09620e2c1c50556126c04f8493147d096e52284a11821071612d81c50b56027c159c593000a29146088bfb055f20f42e242ada96e164cb3f8a72838b508c0e2425ba846096a155d4230555056e2c885ab0a6223ac0ad85be85570aac24d81c5855616aca5b81c51641096e00285ab0b22171442087eb04b50aaea11809f000a283c52e820b841626b453642879b9229ca137cb0505de2cba105c8410fd60bcc53342038aee45c204fc16f01d6082c04f804f02ba2ccc0f68c151916080c61e425188ca528a105c09f009e082c0b7815d04a2508c0f68c0318de080c6154251a8462c82105c5ab02de057404f804f06de0c2c1f283c90b22082c0f682f312ca547c69687e9182211d4ac6420b960a2cbc2ef8b0c81d7151c128409f82de0fd42e78ca701e2082c07a85770ada065c0c98553026204ac04f800901d609bc34e869b0d561aa41c4860d0e49094625a88da838b0c14b35416f82de071453b8c1305de32220e2c16f038a094450293bb18de299c601948f185509460b782510241096665a8a7284a314ac2d58d75025a00145fd963318ad07160b780050eda071409094bf27760f8c02782512bc6101cae787e284a30fe412841c582de0712128ca512b8655820e2c4ab0a5616ac6ba812d1aea001452e8bfb0f72315a0b7c1c5055607140b7820b08260964128942317fd09660e2816f0826256c0e2852b2c66508c63741c582de0714609820b009e30ec1b785df191107160b78413038a30541058251809e14ac4d48c10838b05bc105804f04a207142c6820b07ca013c1e1841318661194249830b06de1b6c3b9868b29460abc26142518416013c0e2820b009e16b4295812d1352125c616420b8b9e329c078856d0af2065c0c986070f3a082c0114219860609620b7c251043205bca5c8c1282df08640b78a7684a32cc410cc16f04320a1c00282510f0620dc51b950f1892281462f4287843205bc00282510f061f8c1798271800a2974a5c8bfa84a3534c52e893917f508661388251009e16340b785ad1642281410c875084e30944138804f07860fe42c6816f0b5a283c517825884e30f9c58642698936283a12dcb1705e62c82128c58d277616b40b782190b8620dc8b6800518362c5a0b7c16f04a2096ca11804f18ea07b461d81a71825096e0b78b3084a305bc00280f501e216b4598859318ba04c4095848f01521714404894682df09440b7950f009d05bea11825b16662c84a5f83e3298603b40cc8251009e16342a6827111520a1c57e816f04d10a1e128804f0b1a2c3417f82698db62cda12dc251009e095eae88a3684a3163407a80f10b5a094412d828704ae04c4a69848f2969096e12893bb0b5a03c407a8269055a096c15985c729a50ace002891517f10ab6645825b8b1a28dc41b87832bae04aa128c00504a2096c58b4251a77616b407880f5000a2c5c1288b1d05ee2caa101c29307d6080a155d42318e9095e50283f303ea00140278c5317f203d42e78ca701e215ec0cb81930256192412b9632850f0a1c0aa8216850f14ac2d6804f01ea03c4098848f000a2fec9078c5684d300146378c0327de312212dc5ad07e607d407a85cf194e03c42bd8197032604c4095848f0c9204b412bc5292c6909462d695c10a5604c4095848f015216fc41b87fb165e192c59342198a56048210bc52b0865071617f956082df0bfc5754153884a4c9a079c2db04ad00be14186808037051454f4017921a20da002c591003607140178005063212cc00b80d1009e0a1c0798529042e14ac10c40f38b56054c2e1401b8632005c0278005038a00bc25980d10b560a1c07981530b8628dc298821902de35cc11d80a900362db210cc53116f5054e42087eb1b262dda079c319002e013c00280d101e614c45bf40f38b56170c41b8783121500be0028319002e013c5a84005896600144f3802f038a0c642598005002e0344280828701e614c410c94830152054c3658c7e843305bc6b9823b0152006c633402f800a0c64259801701a203cc298852b005e301a002c5910009085e45982c6800b0c6400b828701a2085c0e284b3035a334c10c852b04d22cc41e482691b264644002421987de56a210bc319002e03442d582870966071460183c91976085c2a982c7120e086429888a11479086618c801701a216ac28085c304320ab210bc3ef0a020aca0e2d423096503ce18c8017038a0a1a00dcd930c360942002c59107d216bc10b89a122d207bc10d822f0009005e2598cd3003612cc15583df02ce005c1c0859104b61d845a895fd0622170c29495df03c602340794311906e45b4a3a8b8684b7006c00b825b06220ce42c888e314450ce641b884122da1fac19c95cd14390c4600d801716a1096e00d801709660206a118b76802f12cc155816707be005ca4094832306030c064858b07021d840a983e904b6023404088432891096e0f481df0a5256e20a9c5af04d212cc635847d18e1005e15584b313ce096c00b81210622054a12dc4b32846096a188c3e91a5e06448b482bf0fc214ac19c8a7684d30fb40c8898718e9005e00b81530b5e29cc6ba896e802f0aac0a982690966059c00b87e122d217240c289a484d312cc155942313ce096e188826907da096a134c26914c5096e25982ab13ce096a188c4b32846) (q (ReplayFast.packedGroup 6 0xb400e85af06ae164c68485c5106a20dc8b48783010e484417b4087803a16bc1ab8593005a34242e2883722da1e0c04f855307aa45ec39993170d8a1b4c341814301522772016c08704b6007404f8357005a123c1a58109069a213466f826f1bc22c042928e0705f2058c94c8dab0f1e17240c292f50c0a1bec35c426f87d216bcaf6898282130d5c01681fb092e01e2016c3570b5e164c2e288410fd648a41b688370f0645540a1883522d217240c283c1035a078c29483e90b2610540164087803a021c1ab85af0b26171441a9169021209ba12dc01d04b60d5c669840f06de1122207c3c729fa103c3f1434b87d20d5c1e385af0b260db4ac794ad2a3d096e2a985af06ae164c2e28835106e21048b487830fd617248aa87ab2451021e24b849318fd007604f80871156096c5b7849308ca16b41ab859303da2db42628b710696123400e879b16c1131604f80871156096c5b783570b26334c5b08dc3106e1e0c8b6885b1c6e45ec8f481430da638ba12dc25b010d0ce61f2841484b70d5c04f88ab0b5a164c19c85c5106e1314a6383dd04b62daa262c357081f1e0c8aa814322da027c2a9885b22f647a46ab41c58aa61322075c3e70829021e043809f06320afc3b24087898a2ddc04f82bf06ae03ac04381c50a9a137a0e2cd09079a12040e240eb8002027c15f848106ae07ec075840e89030fac615440f9a120f340e2c5ad0b2607b40e296050b7d0b9e631853118d5071641a8841100a0b9c63740eb8a9a236ca5f94c30b7603ac207856f0afe12ec1d083ad01da0714142955a85cf30ac6338c790616316424082e70fb913161ab84cb0b5a13145b544cb87ca0d5c04f82bf082a16b41ab85930996171226fc8db120a530a265c4971b8631fa264c131026603a407680cb0532234a262c593067236b420a85c48673124c19c4415879a20dca838840881f06640f0409b81361b621c7cb6b071e16ac068438f96ee2dac6d6898286af027c20a8637019a2c8c099812b0b16123c06e89f7013e105431b80cd0266123c8e688730d0e0d5c5bd838f16c50d5e262809f082a47344398687081e2d841ab8b70898b027c20a91cd019a18dc099812b01ba123c591858b10e61a1caca8b7f16d616b41a58b88882b027c57d808d1152258c1c4866b0cde4a6421d8639164d007624e8537082a109c00e883723121324441448d893a1054213962a85b714c416d43578b5a0d5a23ec873131d11d62c6855e85a34e7416844698b2e1c1a226c5b512d510ceaf18d82886314a4226440f8e7a253a206c59710b10c461f48310869b032c1a643d1828a21121c6c73907190f161878c1c87830a9c04f405986320162068c31901a105160d6814480f70fac44c4027804e01ea1cbc3e11a490e4e0fb89cc806b00d41cb42bf9156013a159c4a1296a4c6211cccc114e508ce25094b4813f508c04f416d81c208ca04fc09f18061cb4637809f87260e441c982390792163c2a6809f07d216bc15f82b3000a10245f9816d17ed0e4e11c8005057e2fd404f85af0566102460283c5181908e615f809f04720e4c2c785af0782302424e84de87830afc04f823907260f242d7816a872700145fc8bf30b1e0fa429895a8847300141e4809f0b5e0afc5fa816b181d027e15f809f16a105b629b842702da08e215fc72d057d00762c7849d084e14dc1c988370b7e158c2b0801c87271fec4088cc2857f0afc1598409057e001404f82b307260f0464485af18fe0f1660d8537078a21e21e0c00518ad0e4e2c88b6507a228741c983c1081e21e21e8c3d1081305a45c592b5008e2b221e8cb650b222e0459d854d071202344d181e8878b205c45c42bf87a2027cafe82bf10e2322a15fc409013e0acc1f281692bfa00142a983c528ea1a2c4378cc922d20db44cd4239857e08e40c29336878b0f140b58c5688130acc04f840887a3027cafe800507a21644206887118a626ec643440d90e2214464443d1813e00141e8840d1b862e0a206ca37171110260b492b50152227c5c343d1906e45b41e0d4752cc6264c5b243939bd61b4c4ac438f8b1a16b44de4357892e0d2a192cc752a1e3122188c3ef18550bde18794d318490b1e0469566856f14c4b1942af89420aba159c2b307262a3c63742b385660b1c17b8311056e04246e142b78b2616bc15b8c048623164c2d78865062231fa17bc00517f6164c2d7800510ca315a163c2f70567027c15982c716a216b4192849710c22de2192c5c5064a20da19cc49716f10c963c189f5170d0c462c985af056d0ab62c882ac85ef2c9c2c885af000a2c5c265855885b7125c88f42c7813e001456e85ad15c2125c2c884de856f04242ac42b38b26163c57142ad87de039424b8bbe82d70dbc0b542aba2d21f84179426fa4220c3a12dd50f171107160c081f724dd05be2a384b507ea1fd406d409f813e0714090816f1aea166412d85ad05662c1212dc09f038a04840b7859904b652e4137427184e22c5a12dc1c5013e05bc5228a790b32283c6ba85ad055909662a981690b4a4a0c27b86e3255107160b781c5146616ac04f80050b2209645fd825b09be300a12cc1c502de096404f949f041a02a41e08a330b5600142c88d7505560b1c18285c5241620dc42083950f6645b43f582b708120c94b0442c785de31ba155c2ef18ad09660e2816f293e) (ReplayFast.packedGroup 6 0x8e409084b50a8a09642dd8ab31db9096634285cd0a7a02c44cc80751b32038476e8f89107e589a11cc269025a1a142e6853d0162266403a85ab06e2063411c855b039104b6134816f0b4a090c14083e10836031c12c812d096e262c5f5428182de090c18c80b10e6e0a040908b8b1bd6281c31786df0a4a0a743378389051e24ec6ee42818aa60c6439b850105020a760968269848626d40b742398a6633d420f416f8e7205bc11c8ddb0b2202c44cc84cb1b7108e6a92824282df02c411c89991bb616445a394bd0f0620dc0b78685112622fa0b7c239048602c413481211bb626645a394bd0f0245a40b791b31b3109a611c8ddb016226645a394bd0f0620dc2c884c8847302c41348121009202c40908a050472283c57485af07da1dbc5974239816204845028239069a2d4414e8c10869b52f43c0878722d21ffc6b591b3170d08e65398a450d1608e2134d42304860d342078a89164e14cc2d58591016209a42e0883b0fee20dc8b6883510361f44402873708c6195c1b38695091215944104367960a0f2c35b86830e6a1b4c57d83850fe61c7412e86eb06e20d9a207c593089212742078aca869b02c4507834d13fd12066b58c7e8487125c442873909ae125c05884811b7216ac121859118de12848e6896d0db614ac25585c1106e204426a84270b99135e24b80b1090236e41218ddb0b22132e6378cd50f0620dc264c41f0b99120624b84810fdd08b61b7822c8903125c5a387390526090c18083cb092e164463784a101721a2c24094d4898b1ce46374497a9ce125a24ec809083d125e0a28737282a2a9a246d24327661c8c38e85fb0bde552a224c5932962533c557441f8a6222fa11cca450472283a121c0b1133211241f9824307b6213a121c449092e11c420f80b113320fcc5078591069a04842dd91ed048511262249169106a125c238841f091a16b42c885c0883f14f420f44978162588c4cc4493816229da246c497083d11c605889fe889302c4695441f816229b201bc1f507c24b5c4bc80371355106e2d28cb8881f126c207441581c62d62207c5330b5659ca14ec3ed1319034e16582cd0c6a0a7402380d287a30f3418c823b268a45440a842e587da06442c8891c845b0f0ca1b418f95122b2c1168ad0816302c40c79423009102c60c794230162051456a422d892e05da0c7c0b10eb2063c02441bf80fa18c20c7c0b10eb2153409688a928de19bc04685cd253205ce8f4856682a352ac71b412d8b7a2eba058c173284622d40b99423025a1cdc17294fb028a16445678a89157e2a7c1e683ed032255fc6978ad10f1e1e0c10080a902a202c4247818f12390546a11873729f62a7c1f689d7037e124c67b40b1959e2afc1e68a9f1a5e1e3c3c18201016238dc0a887910faa45b40c883ed03da1cdc55393810d062adc116873485cb05cca11812d0b5605145678a89155e2b2c29882e4869b164c299835685cf14241e08ccc85cb164c17241c5a3c64f1c035822082e705cc25981c5042f1ce462441c58b5604b46ed81730d0a14cc10b967282e71ce40968ddb038a36642c985ab18de05cc669896d0a56173424e965682e70afc0968ddb038a366462482db12da154c2d581730a0218ec83f417382e630aa16dc52b05850afe29885cc838b04b46ed8c6f038a0c6415f82e6838b31bc0968ddb18920f3c16d81c505cf2d1c4fa8783106e0b9a0e2c553025a376c2c985ab0a02071424785cd0a62170483f88371cda0d3216dc96d0a560f420e2c5530a02071498082db0b990f460968ddb12da05542558c6f0b2607b42d5846505ed0f060a5814f16350e46697819103de0f0c238836f061601ea1abc18d04850b0e25582c285cf16442d585011a12170429882e7163257e45fe434da602478c035812a869733fca4c8d2e85ef1b6c9b3412d828a04b43429263154d04b639c812c842f125c2e6412da84617340968319161218444b68d9903de085a096d4230b7a04b42a9816913022eba096d4230b9a14c42c88c6f12da12ac213812d0c6e03341f0812b041203740a184d711f23162096d4230b9a25b462482f71b3207bc0968b4685ef14c42c88c6f02ba1a1c4b68b4709560ade21386db128505ce2c7817284df119435087f91c09096e12c949e842f31bc2328591092e16ac25584271892520c0548882825b31bc23285910b5612ac34587af12890426931841a810f14c455d402d805a051439e91bd013100b600e8145158a00740a2802d0b5e012456a84b3157e0f0c0b5402d803a006c00e85ad005a021c3ab402d908e00b400e8145152e12cc5488391152500b6016812d0b9e15b45918108825b00740a28acf003a05140248ad5025a124c2d5801d0ead04b60169581025900b60168145003a2a7a0b0c4151b8500b60168217003a01240a281610b561d8c3ab4217803a107c34a83d1028a1d8c0a285ad0b8a20d4567880501d71194244402d803a0514016801d028a03ac6e18ace81d72adc56280eb151104b600e814500922b5400e8145005a085c00e8145159e00740a285ad04b6124c096425b803a207a096c12d241e2aaa10bc01d028a105c0a1821715a1042600e8145159e00740a28049155e2b5415b8aca810f051400e8762805b01640278a90803b508c084809f010e00b400e85af06ae164c68485c5106e531c1ee83248213))) (q (ReplayFast.packedGroup 6 0xf848ab8143005902065238a5f14c2298c296842701ca3e6a02cc0fd14322db45b78b71021a006a016c0fd03de0204086802d184a308402c8c22805b31d40168c63010f14b47c4402d895607bc016878f1c45020652f8a6114c6016629684650b36013e25582f680931f6c637401da84600145ba801d14c900b62cb86db102245b466284dd08de251200ec00518520fbc06f81ef079e0074600829302161e3c6aa401d800a00740028c29095631b42d98166803b4734639401b884e14b47cd401787420892002c059005a012400d8017000a0a6c259801d07ea07d41ee8d9d19be149417d8e170b221a0c02785ab1aea171441b916d071a00b4259804f0b56005c02c801b003a1644a408b2114ce0acc63740498092164400b802d000a12cc00d801d009e16ac1ee94c7106e35d42e240498b2200b42598017003a006ca408059141e1084574402d81a201240168059002e09c2024c0b1013e00b46dc8081020e0124043409f8036005c04f8975016302042c98017005a297462488e3106e1e0c7168c56810301640168b16809336e42998106805b0344024802d002e0204058824f1b7252e494040b1805a01246ac408180b20c7c54440498092013c2d58017013e016400d8081016225d40ad40b18b26013c2d5801709360ce42e24081809e012400b809f003625d400b820a809300b4027853100b22c9a016c017005a02040b080f7028a041c0588048828b058402c8145151103de040816101ee05bc024c049024105be00b88c510aa0ce456240f780b20f3c5448b2106ea164407b416182c2164c00b804f10aa20dc3c18e3722da53743b3917b0da60c842a99061205a0e241e84161809e16ac00b809f00b2006c2c885c310821fac17989751641041e00d801702de36e2058c0170b5623144ff94bb155d02060b0808102c2005c027817701620c92040c0810b5a041a0bbc1610036005c04f804f02df0f641aa885482c3016400b8b3113c6095c0278a88820f36e40278059002e164c2e188370f06533c71b94d301ce52ec55540f7802e2352058c3c300b2570400b85ab07ca0d02040c017118a0b6c5684059828a02040588a9f02ee0204567858f002e016408180f702de12842e288410fd612cc1798abe810302c400d8017013e252c5c380b1009e16ac00d8017013e252c14d80590b1e12842e28837108245b43f5808116ee0e34341810716d62e5c5a04107802e0bca058c21700b1020600b8975013d016600b802d13fe006c00b809f009e252c5118591032235d42e9401b828a016400d8ab7009f005c04f801d1b71006e02c801b28462ada00dc081002e006c0168059009e30ac58686a714a1020602c8081020e2ada040c0590036013c00b8257187501660a2801b009e0f3c2c88081002e00b407b8219024216ac058815b00b2006c0278081002e00b407b81210b560864058815b07ce29cc0b08a0e8163006c39e80b082b7005c016815b14cd086610c8017005a03dc5448acf13fe05bc15742198b26163c597415b802e00b459095c718de164c11989468103006c0ad81070b22013c00b802d01ee2b3c4ff816f094202040bbd11d1589056e2c8801b009e005c01680f7024216ac12b8ad1191229dc250808112ee31d2040c01707ce1d7202cc5ad07ce005c10c401b81a2006c0bb8b5e803705dc00d808100b22ba400b8a23153e2daca678783106e25fc5bf4081802e027c6dc801b02ee288c57483d501022e242a9821b16ee0e1c39e815b16fd086e6d6830310d2128c5bf4081802e027c6dc8177146e14ac12b8837071e2dac1c38daa803705dc00d821b02ee005c04f8db901022e245198b8716ee12846d6830310d1020600b809f1b72086c0bb8a3710821fac6b78080843705dc5114107802e041a0adc4a302b505de0bb8a51042f005c4b941778b5e05dc3dd9169106a005c98f4177802e0ab453641678322090a096c415143d041e8e6809e81ef005c02480f7013d034600b802c8163005ca7d809e802f125c262812d042e02c40688d99009e0fd40fa89990e6e005c1ee8db90536337c24282691b3a376c29280b702ce041a00bc4970b5a04b410b80b10966334c4b68999098a2d1c05c80170b99059e341817681a3034424d825881a3125c09682170966334c4b6829d092e04b410b85bd01a202c412c84b3050204841f684c51b722d1c2a68de10b1e0e042d783170b8224746ed8835030a0f7c0b3916903ca086c06e8349175d034624b84c50b1e04b410b8259061e034413489c4853b14dc2e6428185ca09a624b82be84b3125c0588998848707bc16f423986ea1fac3e794710645080e1c4820d0aa605a4a4f83a103d24874101825a802f005c23a41778b1e32d4b3488be82df16ac56a412d825a05bc4b681770d0a14e42c680b1133222fc41c877d0d0a053c05889990b9a0dc46a64177825a05bc4b682430b9a05dc2e685370b1a02c44cc88bf106e1fec11c8d9912962d1c73884c4847302c44cc85cd0a6e16343c688be82ef02c44cc84a31bb616b40bb416f8e6e178c0b7418f81c2246c8d9416f848604b439b942302de0f6c9949321031e0db45538591093616b44f58bdb029e17045e688390efa35320c7c0b108e2124c6ef8a2282df508c0968afb0b5a02c40c789eb145a59ca096c0b102de16941348999025a1a142e680750a7a) (q (ReplayFast.packedGroup 6 0x59e002808d28de22a4337926725b218e46424161800a2e120a2c00528ae2f840028553028a32120adc00518c1051604682c728de19bc9e38172822b119435087c70c11044e0028a7b0143006c090854d01420014089806b003604846008c4718da04542048c72822b1a2c1768944803b006c09094c3003a52fa089c01b02421534050806b0036048408994bf0742530c2a68db70ade1fd2089c06b000a55e40858059127e1f84086d1690139042e002823081cb24c421880e50c7e114488840e588ba442204ec0050139034677990d502263d8204ed1b3171d01aea11804880af12fc1644049803604842a680a100360484024894b053625e41f0820d0a9a015c378802d0c0a466416580a9018e499c03584a70bed01ae002801b024206544d981e70046129c2238cfb00e6021471f825f167e2f2cad78d5f031d015e00d812107c2153402b809d02b2073c0eb802d15ee083c25f806b13d902764bc83e122ae08243fe8af680af006c090804912f20a6c1f0820d0a9a26cc02b80c70e2a082457b81cd005a46643168da10d621abc4d340578a9a065401192f503ce11042234049800a0f84106809d110e015c1c4802d1afe02045d7804880af006c0908057013a1814a5f83ad298654cc1f0854d2abe2e8a024c005187e0124630409d803604842a6809d014316dc473409d8036048402b83f70c0a1bc44bc83e10a9a03f44c8819501420e2437f870301ca034404e9157041207842b6851f193a17da072c3e103e6004cab583090d3e129c35a40a1800a006c09081951366079c01180852aea00b46bf80e480af006c09080a101fa006c09089790a9a26440ca8af700b6006c09089791322065497a854d15ee52cc1f0915700ae01940f38389013d039607b800501c9041e0028c8480d7066c03592f481ef00145e040e59bfe2e3c72991690792353a068c3e103e605940ac80570b0a26aa04ec3e10ade12ec613858280af05940ac8988809f34f411a401b800a006ca4b809d000a006ca4b8a7a8037006c02b948900ae155402785a301a2041c36a873b1b8217842bb85a9091e096c07b8b6b07d2039207bca571472285c52a80f714b1041e02b804f0036197439d8dc10b520f9452e80e516d5034602b804f0b46006c5298c4301a22fc436a8b6102163102068cc430aaa14041f0829b239a31141688c410c760342072c76f18ad013e02b801b2912015c2aa85a30daa1cec6e085e10aee16a4247825b122e013c0728107021a04540a28b88822b12ac29681150a5a41c421389191821043664084ab0219041e5368a77095614b4522810714e505161f4876f191104565a88107170d043660587b918fd039602780570e7637042bb85550bc2096c24785a30daa0392085c88f02d9041e2cb82b681ef1a2c2cd81ef04dd03966378a6718062ddc63a868b0b3602e4416404f80ae1cec6e0857704b616a42d186d500360f8413191571316050c0278b4113720d2a068c4270a5a4402027cc6f16ee319c63a859b08ca07bc296804e816316e44534057800a318400d874d00ad027e0028be080b3001460b4057800a0f3c0408059005a015c04f83e5171e305c1858305191a166c34580b91ad6119424a93ad0ff20e743508baf0406324204fc0051232305a02bc00500b21cdc040801b12960f945c7823103220c2ca218d2f0dd61e445d787d5071219bc1b0872304ba015c7f340598102006c016800500b2323400282ef182d021e0028b8e80b300144a58b8f079e16cc0b54027871203fa00dc027292e006c60f9423004e168ca4b801b18921b54013801b292e297408a8b6a804f001400d8027078a293c01bc0050139009ea11802700b20e04a41847d230615b40168081006e1b4c6c28cb08103001463d4059800a006c6304027800a006c0d68027013a006c0d68027000a28840c885b307be29c41068a750956090a013c00514b626145b48c4707d606440f785b301be0c0c10e879322d21e543cb87710f7a1d543f084eb07920e7c14a8c5511ee4db40b68d6d0962009a00fd305044a00761d08db68037006c4438005187e0074016801f00b20c0c1f38005079e32346488c17061605a40404059803a00b400f86db006f0c0c0028c8d2762305a00fc005003a00b400d831903e60f848e6897900b21cdc6468c9101c6119424a86db010e15b42b88573003e065c0c9860b131212fc10f8209077e073c0e886c9006e1c7a043c5b1013d007e002801b239a00740168c910db6323424a846501c615bc2b685710ae6088ca99801f07122f8200fc2230b620c640588087003d02c68e684bf277a017c0ef409f87c2455c043c14319fe1f1c402848a80b300141818049aac2324200ec005003625dc63d401b803a01642aa873b1b8203f42bb825b122e01245c48b7f01f6006c5c340499b8215dc12d804881030a4c2cd868b0172458c4a087b10da61edc2b487df1c5d01660028b8f003b01640408005187e0e4400e40818e7637042bb825a80b3007402c80810aaa045407e8c3b186203ec0434081800a007402c8081187212ac2d981ef1ca61e5c3e28c348103007408a8059805a01262aa8a7701fa1b3c5398917003629b2016c00514f5007600e9421003a1cec2aa8dc10bc203f42bb85a904b6245c02c8081005a31d424786db00922f946118d8704a100b648b80590b46) (ReplayFast.packedGroup 6 0x1ffc2548153075d11ce536859f1596121c62783e51382302c3e687e31b560dfc5e6434b87aa138c5658c8309d6302c1a5847316fe57dc8b588970f1e0db46d58c4e88e7041c2dc84a50e761d7c46c909718fe10dc239434b9906138c565859f03da041c39b84a506962dfc2dc8d7d09be31fc640931711ae1e02275c10709d61cdc252834b16fe4fac618888d18fd0d2e2cf810707d216cc0c4834b105e58446408c4f028616842a784db124113ae4308c7e89c7320c27184eb18ce041c1e494570daa006c53685a118fe2c9c64085eb03da12ac3c585b111ed13ae2718c671906041ca2b801b14da2c9c5bf83c707d23a1463f44e3a842041a26fc5b9094a1cec45788d9164e053464044dd927e302a1dac3f928720124090811d03120ed453644db8ade450a263c4430bf617e423c426184c2131c50e40b599d22ca405a8c0c88f3478c0088013199510fe0d9811c817b180c23c80bc8463098c118843f0465135e2bc85dc89ab03dc1ba8262898b131426583e911d9132e01b815a89930c0c10644c5a4fe19bc72980e10e6e16d408187930eaa129c10b95130d790126a1c9497009111d6232844c88c710ec7ef843887a711943d78be8808b19bc0224399805a00dc127828128460204085897b00b20e6410684db005a1cdc1fa8037010205ac5d785530cde009c43592370dc617942744399805a0204181822d0fc61e0c23a42bb879a366a15cc54b03c10a46235848304de04741488373010109be1e483d304dd0a4610b846b0a0a0b2c1ef8081052208246c58833041d0a4624180590d1602a406180c907321f4c3d9916d05720aeca4e8be904760a4410686d30c7a0fd4653806d10fd0e66054811d031a0f9424180590d161d3c262429385220e641498462898b0aeca4e82910732118e106836107ea118a201c59b07ca100c345805888d700dc016424388d60a0c1e3824288d70f0c1e68250876703f47c0830f81c2038c18740339ea6418c830906720ca00cc82d42a18c2222ac07a80f10aba04ac1d983a50542516a1c8c16d05e9058e3af852502c507f607685bb04460674303846b025602242684157878e0dcc1f2814b06160d843e987d50f061f243f281fd19fe0e440ab840081db16ec0769196896f46c41a244b3835a07ec0a586c289630fb40f787d705225392251c607025511c60a580b51f4e4bbc7a843af88ca0eba22dc03708e111262838446835306a408e44418882116c2248f188943477c8f0449d9fd206bc7d6449b82fa138c9f441a982fa06a2143c01b0f860482021c2a700860a1a1e0c49b11750b9e17383c1161d126e18d804b22dd125e05d8a408927168c45e8dba89174b942ee448981020f9c106439d8cde025a17bc6630cd205da16fc2f7073a0b7a243c3e5074d12161e2830305050c06180825886cf13341b3447d816e0aba23ac24f1c5a085a238c28304a2543c172446384ba21fa22dc4410892116478d444988ba116c89344419e2e447c22f912088631d6c87b44218742395a205c40b14962224243441f9fe2107c77042b5985e0ad220fc1af1f690d4693383510c564a8a20dc18d030e2e0a20ac3731775103e0e08fec836725540d981af037a3fb20d9cedd03663b0a0c0c7a326fe004c00381e703c20e040c0440b9496440c2288f1a881324dc98243d1896a12ec0bf414985b205221e5c6e722dd0e9e2cf8d2286f70dfc39142ef9dee437c22a90d885c73bdc86f845f21c109c62e7856d1645059633885b90b461e640b289371299094ead5880681df14bc0774149830e0b8a077c375029e358205ec6031d8606ec7d140439b9202d4597400380a2000c02180bd077203bc3a082ef0d1609c2077c3a727f5010e021800312a607dc0f981f900465454af84003879607dc0fa800280870f2c0fb81f504a6000e70380ef0292000c021811d273e0ad66a18ca3035e358a129c3a707e2102c44d80510d060f2c0fb81f306f646a400395f104a605e405e8a03144a27c4514814b1a020ad21e5c387074e49121cfc37106161b6ca04439d924e0f121c8c30b0296545a1c7c6250c561afa1c6c21919664c5a047c279011d0d9e22985410fd90d560c88256869b050c0a2407780ee073a1a5c5b3031224ca002c00511e10d2600288f2823b001408e4347800a2a721a0c0052ae90ce60029578864b0014ab24321800a556218fc00515490c5e0028d7e861f00145ae42f7800a2ad2177c00514e10bb6002853e85cb001463942df800a30e216dc00519210b2e0028c92858f001457342bf800a2da215bc00516e90ace0028ac2855f001463642ad800a315214ec00515790a560028c5a850700146234281800a2b5a138c005148509be0028c0084d300145ee4263800a2ed212fc005175109660028b9c84af001459f4251800a2c7a127c0051669090e0028b14846700145ec4231800a2be210ec00517a5086e0028b0a843300146144217800a3232106c005187d082e1bf850e8407001c00983470e29077e348953c83a333643b441cf8b46460c050418f8a4a0a0c17d41778e4e1ca411a4173878e4b6c9a5416f82de2bac05c8af282df02d405b8b9882db0e849a1416b800a2cd46308cef192105a603291c482cf4b1482e41458b46338a08ac115000a515c6464115800a166ca2b814502ce55d40ad8b351926324418581ed0229))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c26140a5814a0a8a0bbc1770c650f5e8f28aa287a7168c8ae803d10bd0bbe009892885c700c417791ff05c5064e15b82830566064c12843c385060b94488825081eb0dcc07a43b5892200c21a4c34904b10ebe9338322873714ec01843958dde27a21becfff21be140c871436fa02e449c281913286cb16dc245407580ea00c21a6c49900610d2e25583d2822f0f8416740d181a2045c7504043808630421a2c323275e1af2199cb9905cf0c145dd42a18112020c011429d9c0e0be2149c33f276907860f0843e821319e423680a502550406084803080330064009810081cb039401842718afe12ec053802284df19dc1a741f18c5648b20cfd2d9259e0bd20cbc15b0327052c1f681870b6a58420c7c3f523be128431d8353033d055e0d682e6822f045c0888f64821343c488790ea81eb0dbc14e40f182fa050204ac4410061019e1c7843c80430424653802101e2019c9e3803101ea04ac0c78157054202549ce866f0c7102560788067031e0fd43d2917080cf063c1eb802101e2329c9988467012a0fd40788ca70042063c1fd815722e215ec2b681f507be338c584865b077e0ba4634806f00ce04c435480d98c7200c204ac0d905d202520c7c19327d6063c14041938042329c07880f50326065c2518114831f4fac0408021194e06b423393eb02ae03c41fa8373031e056c259824f04e2085c02c8737054e1a2c9d2867b0d26060cabb418fa7d60dcc1e481ad069a09c402c80f127d60f9465381850042040c109815b0596085c18584030d1651d443787d106ca0a4c1b086ed0fae09740f886f50ed634fc3518d3282af03c49f583330042329c0c2834b068a055c08e808107ca09c4137836d07ea45c42d4818f00b204c4095815b0596085c018848f01520c2c345859b08ca14d423f87f90fa2206c149841882af0d2c0108ca727d60ccc1a2846726620fd4078818502060b540c7824f01b20a6c08e82f504ba02040ab815a869b093c140859f01020f94691815a86970dfc19943458666008465380f10326065c1be87450c0e0452199d3eb06660fd407891710ada0084653838b068a338c584865b05d201bc03381310d5200c426785570acd063e1b693eb07ea03c48b8856d194e061401080f500e60dfc13c82e910fe0e948ab80f3849e056c9568280812b03c41fa809506fe2aa4126818f0dc203ca04acca700c203d404a434581e20ccc233933107ae4d5c06c433381e20fd4a5f80f5194e04ac0c981970c0e04541c082a08647102c01842978ace00c211cc4270061052618583e906ea0f0c0a44207814a265a018c0310695062e53e872282e702dca794107aa3a54aa056c3ed1d0901e67bf84931fc900c60b98079020e0fe40188c3114da15241f383030e7631fc2cd818b091e375407184651816081c59383e1009256cc56580fd16fe07bc72985b5089a45a43cb856b106259dc34c86970fc213bc05480ad0646313c6b98c7f136e041c6408461095e12b42148f968317041c018854924d505ce0838173006216dc25288d882e7062c03c8107006230c464085b70a920f9c252945710ce2b2c593837302e5062e11c8079020e1ceca2b803118622b2c2db85490bb20bfc1e488671902302c5e6818b164e4d2c9c0866f0f161a0c302887b12b908e6252810680f301e411c8b2718fe27d43c387ff052e1204536429780f208e459389f50f0e1ffc43087370d1602ec970878b052e167c08380310b6e07bc2528d7d190216d423294af11ed08e611c8030852f041c018829710562c9a14bc10700622dfc1fa94bf159601e49f58a6d06e6345c3c187e30f0e1ed418282a709ba0e542be8c7e80f30ccc5bf8c7f10520ccc5368c0b16fe0d140839439164e00c414b8079189e23946264297820e50e459383dd0eea0dcc565829717990d1608380310b6e1cdc2a484a502c6136c2fd86ef2aa622542904333820e4fac536833318160fd401894bf15960d145938c7f1c5a1e0c3f187cc868b2c9c1fa810727d61cdc01894bf1596167c63f8e2d016e1e1c3c287ff0f9635a4341872b069a0d14627434d99be37843304333820e197460542399056041a0e3c38b1da9062e2cb859b18f9054ea018e3e81df1524657403182a62c9c01880ef1612313a077c10702a62c9c018854f01de372c5bf40ef89c62b2c0778c6706ea138c5658c832bee45a43f083e9020e054c59380310a9e507c5368c7f076a1372077c4e31596320c0c48213034a0dc47f38385179900c60a98b2709c62b2c6418107190214bc2cb847318ce0f241a68c4f029e36f436d840d0bce0dd40778737101e205440c8b7f115e1ffc3bf87cf047212940e381cb0666557463f8a6d03161864018839b075e11bc350434d9906138c5658153164e32042398c6707be0f242cb852f020e168c0c68373069a2dfc9e491570152050c0e3877b0efa1fec40887e5294a34dc3958737115e129463f8d6914d90d361b9818d020e16cc1a6899e88e7320c2718acb02a62c9c29781070b4644749868b7f028616cc5d99405189d054e0a9834b98ce2f349f2810682a7167c1ea84e31596320c1a58a6d08e6054c627814b06ea24043c387850ffe1f2c409840d18fe120405b83af29e61cac64f833282a70f540a98c81031a0dcc46e41538b3e07b408385a10a9e16c463f9319016e11943c087870fb2) (ReplayFast.packedGroup 6 0x132c48087870ffe05cc10b41d181020c1402c40d39f423dec2818f9c81a301dc0ec81d5023a01d476a80d10832034a068c1d100ee047403a81d5177603441e48af307364d02069c07703b2034c08e80751db503460688bda83a301dc1c5809f03b2034c7c3811d02ea168c03a8da11db60514a538419001a106c7614175a49e1c5c45740d180ee040c068825108d60e2a068c1d900ee047403a81d5038e153c0ec80d31f0e01dc08e807503aa040c37381d101a23c145f6840302ea04820e8c6e70632153c2d084c101a6040cacc81d1294e04820e8c0d300ee047403a81d908063c9420c82e70461034e10c873b03b201dc128821903a2153c1c580d30dce04740818121080601d410d818d2c3a485c2338eca81a7153cacc86e70b42040c1e584b502ea1eb41e08307067a4f4406983330e761adc6748cec84633ccc775861d047e1e7c8f3885d10921b742f486c10cb23cd43818f2e83a301dc128838b0432047403a81d503b2097c5ed8bc3060a1cec77383fd268208c45ea81d12b5610dc372961c84630c6438c87050e2217440158ee31dbe183c217884923ce08fc768833b23d20cfc118915715e5097e03b811d07362f6a128c1d500ee047403a81d91da9086608184a683ab01dc10381d506da076412882190dce086c8f4834f060e231a10dc11d00ea040c18d812108063b7210cc25100ee047403a84150432081c1b681d92b96086a128c077023a105403a8219040e07541b681d90a9e572c5de823184723b5a10dcbbd03a30e6c0e8421980ee2a9c1ff81d503b201d439d8ee6840f0f5c0eec37307ae0dc45d641d9820601dc04b41d5810a0c7a0e8c2391e19073e2138ed68217276c14d839080ef021408581cf00ee02b457d83e517aa0f1c7428b40815b2bc459c8bbb07aa02b20cccf9d1f32109c7cf41519ee23dbc2138f668217508404240df8602097a042d42300f7042c18b8389020611ac0858485033201dc042831702a2050c05082510616086415b80df07de0c9412181e3030a085403d878f0f2253743a587d50cde1cdc16b836b0e45066603b810b062e0c0c081846b06420e241d9415182160c5c081846b090a0284042807703320c0c10d83210616167c15d81510da608ec337838911390666081846b01420adc1c68250821702040818199024201dc23580a1010a0744085824f101a021a0e8c737010e49fc0ad866f071253846794199810a0204182819903a21cdc93f8059004e19bc1c486e30dbe11bc27441d1820611ac05080770996074415582c683a301dc26580871a0646ca0ccc10308d60646050816a810b508c042401b803604820a9d2e906890416847842920dd02c6146828f25b2499c06c409ba5b20eba042c0b1010a0e24a9d854d0aa64b6404d8ed881631554081846b014214a42a68553024202c411986db04c502c6081846b046102162aa8085020607740ea80770162153409040b1820611ac1a083551fcd02162a6808523c61554081846b014207740ea81d900ee3eb47f4905d0a9a154c090810520da02c484583ff04a20b940aa8282820b4a44843832703220afa058c46b03ba07642a987091f5a4174843832709a60a5203bc1050aaa081c08280b1020601dc57f838302a501de103807701160664082866f2602115c470843880ef040c0828199040e01dc05884a306062bb45d280b724d607449808f54894702c45d0810500ee2bc45dd80b70206066410380b101c6128c0e8930102a63d1a251d26b02090666082820703321cec22a44a18712074a103c207020a01dc05881030aaa0e2439d86d513e615bc5ed88db02420fec0888d191ee5081e08280b10aaa1cec0f3895f016204142aa873b13e6079c10393c722fa040c0908a83177a0fec83f42078a9646ba088cedd02223d620e2c5a1096a50a41038588820b508c08283030101041610680b1894204141fa94bf00ee02c40e2810301ae05bc7aa40b18e7615542f083f5297e02c414d819f094605944fe8456894716e42a8861313e634e422b86b123d25672250c10507ea52fc058808b0aaa1cec33783890cce0b4a24fc3e5049e085c0858cce81b70fd40cc80db0a9a536c3fa84bb061904d621e8456820b040c9dd83f5038a0d34253907c813701cc337828f24ce4204214906c80ab04d402a8105013512662f78446892715344684491a60224f4098448b80ea0d3408f4431886243ca243ced520c206dc7f344818b46006ca0e812088e706b404b80751d3d11be30293130bc9118602c8861042d02ee05d868b08fd117634d869d0a4a18344ce41d78bba1aac2ed41d3813e074c0ee81d7283e117222fcaf72839115e22b908088bb1cec22a93010242352437c870310fa116684080c108af41fc213906c88ab5074229c56f15ee4f7495f44518b6e147c6b2856f0bb9113e17c8b94889b010421c84418b4213e221fc57109ad0b1e72982c680631154018442988ae00c2213c4530061106624f8030881b1144018440b889e00c2201c53500610fee296803087d7117c01843e988ba00c21f3c459006105461e6815080873724021419fa3be067a101c3e104050f761f49610863b0a6c18e415782ae1422143c37f03fd094e308828682cb4e74129415982b20592089c3f9022501de0818076839f040c0e740a18206028209fc517027d0b661f582d88547)) (q (ReplayFast.packedGroup 6 0x10ea026c4a524c6036c3378081009a1c5c1f286b707921a0c2028d2d0fc6093c8b687330b162c8a026c0db0cde006402690eb01923c02058c66f28de0e248f482970aa6153405840db8cde00641b680d9009b19ac8f492a9226e0a3a00fd1e901b1006694c804d2a72013400f9299070a19bca9d8e290516092412386b70d060144014868f094a047494c80190042469417c863b053a0eac0848353218217ec06d9581049e065c04340db8dd20ac438d948b0a52142c0a1858b02b6036c1728b890b6a0cb200cc68300a20da4014868f094a04740958353127a430408485fb003224dc07485bb0c4e067423d8c770a8a0eac2c5948b02860b6c0ad80db879e0e7a00cc3f700320b02026c4a5024e112494c82eb041900ce14486312a961c7200fd299094a1cdc35886b3003e0234093812901124c04224811d03be3a64166843b04fe05b48cf804d03aa00ca026c54505d60b7a00fc6b30d624a64252828b1b660a348f4838501b604941a9893d218205b4435870b048e1cdca9d8717023a007c1f09581164608240268af6803f12241b6824f01ba49dc27d801f0785036e095929905f21cdc3598db3051a0a2c123838506da47a425280cd018a093c06d953b0e2e1bfc3858489023a037415e84d109f6007c0c940dd95ee06cc0be829309e9036e9e391e3022a0bbc08e871703650326153842900620324039842501b6037494c80d881bb01cc081828d0e2e439c8658dfb228d036e081914d21d244d46fd929921a1032635586a9229244d42228b032532408c8a7835f21a1031e16d8239042d01aea4b806a8187093c46184ca81474ac40f5407982964c5c3c08783100a1f8c20e87370d6e1a5416582170b6203aa024c557087a0a5a00fc2db12060a0200ec46b02b6007400f808105b60f3c2cb8cef0db6093c4ac800f0e6e19bc08e814f073e1a0c25386be803f11ac00e802d0142093c03c815b00920b9418595290682007c06d812080f311ac0ad846b005a0284121824f00920b9422d94d302aa1b6c18587370f0a54a43e5836d06820cc4337801f04761234090404988d60644016401f87f60b0a00ec46b003a05ac040401d810200b40508087005a131408e4017802e0ffc8454017a1a64af48724015a80a00b2007d11d001e005402485b90b4600740ac915d22ae03240618299002d0056007911d0722086c00a80f700590056007911d043600b40ae861108263624131821d0466096413485b10b2a1b6c1a5400f802a003c235838d01ee0a4200ac00f028a057c0b88015001e05140af83df2792047488e83af02ea007c25f80c701464c1406e81dd20923b4c0da807883bb03440e38fe7031a0dd2051c65d223a003403680a301a2071c7c0903905ba289a0e3c3731455028e1d78ed300ea087a00fc175075e003c0a2817107be4f242d1811d223a07cc0e3801f01aa1cbc8248d8d1da6028c0e0932e82eb003c0ba83af07be4f240ee801f10561cba0eec145067e0cdc1a1817102be2c241ef93c90b72031c4e3916107660d442d181f310561abc34780d908f217ec22140158a0a24dc20492950029003e08e800f03ba01d408183af223a034476941dda23a003c06882510239003e08e800f03b9094626a825083bb44741c581dd2091087e1c1802c838f2e5492d8cb6801f28d41e580cd01ee003c1e08226801f0f2c06681c700e6032407b80c3001e0f04982400f8b46455c007821f002903de01080f6838f0f2c08e83d7019a00840e380f7869203da0e3d11d0b460f1c0e343d7823a447401683af038f07740e343cb879628d41eb83cb075e047488e80d100ea3b4a1ebd11d079600b406884a7069a413a1e5c11d223a00841e5838d09aa03dc1a48250879716e42d193c922ba25341d080e9001e00f4a2943c78d1204a411393050c2e455a1e0c12511e90ece2d183b10752003c8ab401f8b4616e400f43af875e01843bb92d322b90ebe2dc9305044a017c1d090368523447414840f7a23a03da1c8c38d04a601aa1c6d11d2b02105c3438143023a120c26a826304662ebc2344383a87228d21bac82b14f10dae976908286ab3b64018906c868b418476a803120b500e601c8434867b1cdc2ea88cc867708e41da906e866b24ac27882b38bde0acc00891e08667426c77083eb0062428c83a84ff21050c9e76b840b1dbd0c967d78fb307d23ada190c325064210342058f06864b43b4781842921f50c7e76a831f20bd0c8677f83e921dd0c7e206905a863710348394317a0361034806430d8e321aea173c297242e0b9a184d13d081a3ce2180c40b08523ca2173d12f1e3a0fac89442d78e3621f40c1892a858f0b1c7988f11084e3ce2163c2c722260fac88a42c7885200c48a242b38be211b2082c1051db5073e76f81cf1db90abe9ce80c102650a8683e9081081641b20c5c56d0ade062a0e4c40300ea0722139c8a902734a6404a40bb8b3a27d49ef80ba81eb03d40ea82b280d3180409c830880070fc414d83d924b25a3c03480032ada4664164833504e503c68c780f105410aae87090d9084e437a14ac495055d0a0e24a821684bf498c04b41079f5e041c7ab42518716412211fc3ed030e50b2118c3c900b2085c0ad8d6b06ea200c3f59436843700dc050404f8bca013a10cc29b07ea0c34435862312a2179421141d581ea0dc41414173849e) (q (ReplayFast.packedGroup 6 0x76007911d003a0c3c08180fd2846498c08e805d00de3e1c957891e80bb003c931911d04ad00764b0800f8102007401b83e501a20d041e484010fc245a400782130139003e265801d01a20f94081805d010e003c061839880bb007401b8087001e127a00ec08101421cdc058824f07ca007408e83a70995007605087370162093c04083e50b3e27040f68037048619bc081801d00f6154c1c484071c12273c59b87e10fc6185436987d1045e1e0c39086c50dd602cc055815b0f064c5c0f6814709b20d8c413867300ba1a3442b87488163020401b81030226047426280870996040c0408037022601a2050c0a1016200dc03484ca8163040c050846b023a00740ea80b10a8a04841a381c9021a1de2058c1030142047433784a701b602c49c086bd01ba0d1c0d282831fd503763418103003a18140b9871b12d20f8436f92570cbe115a058c0a10161036e05080db0163040c23580b1023902863378103003a154c1c480270e46243c36986e70142093c12180dd0d06167c39a88790f124c5c0a181e901164f7421d845681bb040c253938081b7040c253875e80d301a4127800f0cde447407a8103003a047406e87e1094e038407183e5083a02c439b84c912d20f840b182190d7a0fd406d829b0bf61c9c17a8b7d0242067c1cb813d031a400a071c069049e447404040e1a23a040c253822d052a413a06ec30b00d2093c88e811d100a1f4404080dd041a0c0c071822d0fce1dc424540dda23a02041f280f5023a040c1fa80db024216c40c6836104ba0a0c10b846501620a6c17e91a4816302c404040db823a44740408103003a0814058c1d1046101a608e84cb02962404185837105761e143be8069016201644bd808081631b4c08e84cb06e2052c39e8075039614a4058809e80d3047426589010f0a1df41b8814b03f607d408184a701ba0fcc39e83d90bc61d7c04b8075069a036c75d81c3039604840be8069030a14a440e929681bb040c253811d099624043c187e306160dc40a582bb03f605cc395834d05e611f408340db80ea100c0e540cb9d8606e424340c780e6121c0da840e818b55f48f040b1870a03fa00ac01514ee00b439f854f0162178200ac015005a508408e8a5d0db629cc2ce84b6817f011c09940799a3a4ada026c54b08a9000e05880e10005010e9fc82f9074a09e4990400380f204740588075091e000c11f811a8007013405f80190152000c021404d817e01e408e80b100ea123c1f68187042a1e3c3c987830ee2047c08d9401018a2c340268b16818b02dc4808c56809b0f3c02640bf80de01e408e80b100ea1d041ed93f722fa10440a1836d07c603840c394268177100c1cd8a790b6e2004a788a0c816300649318a3480070f6403787410426006499091990d4a000a053c2d72c3101e6a10806f8032129a026c30b06e20b6200cc4a5009a0064247824f00b201bc10b404d80f201342528080809b029c2528019091e016410b820d0b361a2c010808703de013406382db0162513416587f90ffe45a443b8e0d128a04743b0815a809b1294053820d0042021c2da81ef0032016410b868b08ca166c02687f922d21f6470684a904b60472058c21708ca031c9f982da814f129400c80a7094a006402c815b05fe36240d340a79612133c063805905fe412a03cc4a524c6027a037c465017501362d2859b091e119423f80a9256a083c70583a1074a04ac17d86a506d501262da818725c6484a019c29b13a60bd200cc4a50032027a00fc3ed06720ada00cc0190d56178c00c86a90d4a007c046946f115221348f492990c9a0a5c2a680330256095408a829f022d00ce42680cd0229007e00c86a90d561a9401992990c9a012400f80d902ca47a416692a90be218bc0c1869f0e36008413280af09da069414283a32879007e00c86a90d4a00cc0249299003e0064354820b023a1a9425282cd109602a409280cd01960314127824304522cb410087811af6021a024c1290bd900ce00c86a52cf21aa435584a51c52012402681270252020c04492ed021609c41dc81df059a10ec288827f00660a7c33e82cf014e0e8c1f084570a8a169c28680f080672074019404d809238a400c86a90d4a0a2c12491e9048e01340f980cd07c2560459182090406222c0b680690ada49949758aa0809b129408e86a901b24bac03782ef01da06cc0c9854502d5012671480190d521aac35284a525f20124026801f05150136252824f0032047435486a50d2a123c0938129021605b4244804d010201e415682bf08ea0f12026c12700e60474252822101ea0614956815a80930334ac089bf03be0b342ab804904fe269a00cc0190cde013409482a7024e040c82690811eaa42147c282e1017e090481e827520510136337820b094a036c02687370d6e1a0c058815b079e0c2c064958105b503262cb86db128a0a8c43a823b0f9651bc197814f023902c600c80b10cde0362058c4a5049e19bc0268737041600640b291e928de047459680b10a5215140ad8357059502c635b9217023a4f3c9748165001604ac0d98467273e16ec25a851c809b19bc10592630032129424780b1023a013414b842523d20a2c064824f04862cb4075868301b903ae166884b024a4aa48e385ef23a20bbc03681b281bb1ccc8d1887702961ffca2682ac81930594066896903be) (ReplayFast.packedGroup 6 0x4b648e98430805b0014a1c806b023a0014a1c806b00b22524448801f008a0e2c031806d0a9e00b2024c00507c2168c8ab8005008a50e40358049000e01c4036894907a2150c95f4049800a10ac00f8045002612ec09b807f000a16dc32886530a4d007e1f0801f0092001439d866f0c0a1bbc05784e88093001400f804504ca24b4a1c806b07c219742d1804922ae00142db91cf00bd01260028549003f00148af8005008a012432e943900d6069408e826704ca24b41f0829b097e015c02e802d04f626bc00f405d84ce023c13e805c80af099414d806f097a0c5402b92b7028101be13385e519b609dc05780050a4a13a42eb86b880af12f418a86d10c461c241788ddd0cde1c44aab4049800a099c132892d287201ac1f0829b0b4607cc37981830e7619bc30087270d9a4b641df82f11bba2494341809105ce172c107890902ed0116002882b000a1974a1c806b034a048402b8045009204740378005287201ac108811c80df031c2018eca80af0014a1c806b11220e2c022804900ad017e1e8852080af0f8414d89af000a20ac337863b052d01160028049112250e403583e10b4601142eb820f22ae033c2a7926502fe015c1c587050e221c64124828b2a460b142744057800a1524090811d1bc654e41034045800a0a6c02c80370a9e50e403589490a9201241f0863b06461c04386866f008a1d0ca918056806f0f8401b4049800a50e40358097000a24b4024943900d60f842d1809122ae0014009892d287201ac2fe4049800a1974a1c83e10b46083ca0382f900de017c66d827f0091017e00289db0d461782024c00500de0f842d1820f019e50e403580490122017c3378aa900b901be002943900d6025a02ec0050e760b4a024c005009250e403585b700b200f41e8865480b300141f0943e80930014a1c806b07c219742d18ca1258d00de002854f05a100b606380ca80431cec002401fa38a0a5a007c00f21b100761aa907e801f437c0188ef6800b027c00f83f9000a00b400e800e803f498c040401d811a007c2a6801c803f0064046866f1152007ca37401d803219bc139400f800a00b400c800f00ba1cdc9c0809e801f0174007801d049e00140168019006e0ffc0438021050216d40c383dd0f1e24d466b81430f060b6c0ad86c50dce02a40998073009214a427d8005005a00640349216803b1a0c002802d00320f2401b801d001e01bc02e873707fe021c0108059050207bc2da81870f1e1e5c04f866f00fa085c34988f7071e18a4254807b02b60934143814300e64f4a03dc005005a0c2c06482a905b6050cb1b406f8d0604740378005001e00b4043820d0292027c2c3815a80df0474002802d019a00641e4803706f208ec010878f0f9245b4037873707fe058c10b807b02b60c2c4a2832b05b6050c2d285fe80f7003c0438de11ae60b2c69482da80df0f24a3f800f116e058201bc081006e0dcc140405d801e02041e48087116e0a0201bc3c9003a3604010c00f010e3834140401f8272154c04d401d803e003e00e8037001e008201bc05d0aa600da007cd3b001d008602e84c1006e003c18c8005005a0064373806f00f61bf401580212126423c3078862804301bc002802d0042020c04292f72101021601b807b0e2e418c37e802b06b64102041c09f006e01bc03d8717001e01743738545000a00b400c802107d2020c1469301006e01bc03d87170dfa00ac82e835b2079020e97b82a11db213b4137407b800a00b400c86bf214e425c1f4840b1dce24ec83d406f80ba1cdc5d78005005a006435e800f0dce00dc2a2802106fe4a7438e405d806e003c002802d003a0174127850504a6155a02ec05d000a00b4007842d0032124415782a080bb003ca00805d006e001401683d5001e14a400c828105b64d040a6809f00e60c941bf831f03fe4ae2034c041017d00de01b809f06fe003a01bc00f000a00b400c8021003a027c125803725ee0254041923b23a217bc4838134806f027c00e8005005a003c3a3828d011a00dc02ec08106e6047201bc09f000a00b400e800f0512091400c805d0a0a00dc230824e80bb0b2c002802d001e1d1c04f801d05120914146808d00420204106811d00b2100cac240378e6e06fa00ec66f013d003e04f8005005a19bc00c801d001e04c4099828d09720a3a007c01d000a00b400780ed013e498c3378019011a022407a906320be0f9c205906120b641742a2945126a50076002802d001e16ec04f836d071200740398037044607f40c280f2806f0014016809f001e0074044827f0b7619bc00c802101d2048c49b847b09a212ec1d083ad1ab60b249c094e913f100763378019026204cc00e81532701007609886ff0e2e189c072801d126d003e0078005005a027c337801909220a8421d801d811202fa007c005005a027c3378019004217bc2f8800f0c42497a007c09f0bde0014016866f00320084007871713f1003e002802d013e17c42f7866f00320084007862b24bd003e22b816901c900160078005108e00dc00e8085099601a4002401d801e01bca11805c800b003ca11806f04ae007408e84cb049e003c00289010f0245a41ec873d08220f8c6bb400580de00741278037023a132c1e6800f00ba037c1f889010f020dc412b8005096101be931800e80bb007408e80370996093c081847104b1)))) (q (q (ReplayFast.packedGroup 6 0x3341d5842108ce34445ca820721a505a602089ca82cf0164933828e80cf01ac041806700fe059c0b4816b88ce088c11283f5280505a602c843882cf01641574163808e012c04d406782920164933926100d6019c95d830d0cde081c82e406782ce01ac0a480670082012c0b1811c80cf008402c806682cf020c03585f500b257240af40458642049c1ae8044806b134c01a416594621b6c5144145828a0d6c861826b12c22f0a096c1251dbd0396294805700fa03a4072800308060e6c09681370241058e0b18165035e06ec801416582c63c040d88ec682c7058c7ec414f829e3b6a09fc6c7027e1c720b1ceb907d23f520afc08302be0164035816188ce10e20afc4450541049e093831708520fa4805415d820a0fa418d415b810207cc95a8bc70b12011c9014159a0da103476c415580ca006497f8153a4ea1af20a7cfaf0376417a00ac0151401021e0439082829b01bc046858902822c1c2f98436810f36940438425029a0b1c0a7808d00e201bc0a98cc70106027c26341538852428a0a7c14d010e0c04184414d866603d604195fe810f021c07a8da520ea052e0a688ca81eb3a3472386250c81021e6d280871e22331c0a58f3f0c5e1d4c21d8009000e232c28980f48297331c6d2814f21561464327940f0296478400380e0829f1b046638da523d23bb445284c1006a3afc465808f029505260418148810f41d40a788cb010e14549c7841e829f41d41f580871196023c7418da512ae052e19a9208810f0fac043814f25b243349e3940f0295053e1f580871d0636940a6c08f114a020425a8589056610ec00480070a25052e855835f203d052602c88d0810f04740438492825704ac90b41479e420fac8994145a2463c8420691048287100c80a4141810202342708114827b4a64223828a80674a640194139838206f40db83eb21ea3f6460c9016826f023c04084b50229017e0e7805f08520fac8384115822a162403d8029875200a209ac2b5023904ae00494a8824f3b24762840b1d99017e09381ce8063017c86e90e700623bea094c5f503c1049e84c803120e5049676c83eb20fd04261a683b514e5022e04780811565014e97f87a70261013627981e88073014c01c808b010a10ec21c84990099014e01c80530712021401081090e46146c22b41239f063e242138f8a81ef420c049d08b0e56421a029c66f007100be11a8525005d00e601c8125010a023c030806501ee15bc03d812308ad00e609281d3010a06b4049803d0072014c7e48fc71f9a4b142138fce80a71404029905b06ce4182029c16720c500e604281d3012600f40f1803f024a14040d680392372146c9628127025204ac02981db0f3e209484c84cd05d9014e1b38053207d04ae029903a82533ecc7d884271f55049e0938fbf1f86109c7e04127a04e40bc1b3902c807300fc814803d1f5a02140248125024e00ec01e906d0c3e026c83f8f55099a076c57a8a310f4202dc3f88038812702140248092824f023c0428049010212d433a883f012504960938085009204940e9905c824f0214024804103a638940428049024a073499c80631fd20d6481e412580824cfa091c6fb0a45046600480110125045e0428103804201f207ac08f09c9013608184b5039a03d2002c04d000902ee05d8004822b0cf400240a7814e0012089c2b9000904360eb80048217114c002410988aa0012083c4510009040e8a5800481ff117c00240f7a57e001207ac441000903ce226800481e3071400240ef91460012076c3d3000903ae077800481d310fc00240e58aea0012071c36500090386231800481bf126c00240dd922e001206dcdc10009016e02d8004819f184c00240cd996e0012065d5b30009032667680048187325400240bf99f20012059caff000902c64f98004815f4f2400240aba7fa0012050c8010009027e9f68004813b4c14002409ba2ba001204ac2270009023e2db8004811b172c00240898a860012043c551000902162a580048107152400240818b42001203fc5b9000901f62f0800480f7177400240718bae0012037c5d1000901b62d1800480d71554002405f80be436c2148ef880bf0fac2138ef480bb191494c835305f101662a7800480af1cfc0024049a83e0012022c04500923cac2058f3a809310a4206913e808b445c78983e9221900de002857b0ae600a42ee8585077a160419e4029806e011402b8029000a15542a7817d0a92129498080e71aa500a60028057008a00dc2aa854f02fa00a41dd8103023a282c1648d4500920dda02bc00500ae155408e80751949015e0028045006e15542a7817d094a039c6a2404999d23372022c005006e00a41db89b1094a00142aa854f1a3a001495b854905ee4e3c02b4037800a0eec2b9820f22ae00dca4b8b0902be15249ce82f7094a012402289c92a9e015e8f180d880930014a4b80971b2e32942148da2808b0dfc08c8b96806f00142a780050ae6455c2eb8019090225242a491e3000a15cc107939d0762455c2eb80190902252495b841101b21ca41db85810e3208dc1038e2a805b001400087372d25007e00285a307c2455c0029439003e01ac448838b000a50e4035801f1122081c0029439003e0f84035802d206e0124022829b00ae00dc96c807f0c8e036202bc0050cba0124a1c806b005a49b400f8121008a) (q (ReplayFast.packedGroup 6 0x843378039127626bc21d86b70cfe17bc34f403b803200440228031142200b4002811d007601d401381f301fa326c006866f1d663ad42138eb102963aba018c02d000a047401d8075004e006407e800d01de498c09080970061004601d801901fa001408e8011008e03940069263012e3dca023c011000a047401d8075003203f412f8eac802301145bb802d0076001408e8075091e047c3b887e7000a04741e48010808b001408e803b00ea123c0018311008a10cc8c94045804e0f8401d80fb00060c44002811d00ea123c6bb87930ee2046c05480ae80770064511802d003229cc2478d2b0f2616d423287a8807300343378198805b0064367402780321b3c00c80fd000a0474016802700ea34546898eab0296237c9808065258a00240918513017d009e016801901fa001468a8d1302963e0c01c8f4519b2282c3d1802708523e2a01ccd131a2a052c7c1801914e611dc7c686af001a048a01ac0c10112022a018c4031d6500b600c80fd1f09009e64c8c9b029647848f187a31d5e17e475a8909084e02fc75940258bf622541ca401b8d5e00c2008c3e51a0900160068011003200140908011003600949878009003247fc067800701f21abc8f4938d059a002c9888307000a57fc01381ab03ca1c0c1be40278cde1aa400c9423004e593c5ca4025803619bc012802d03b2001400d95ff209900b6008801914690096002801b2bfe007200dc005004200d400d87230e4a503c0268296803700d400280110032008400d838707020e240128297281e110c38d85fb0bde1ba4058802d1469009601a80050022006409080210036232c0128039014e10e201cc71b23d20e241c08007008e012c8e9803b00720fac89590b91fae4314307812f04d900e67748eb91d4a00e478f403b9fb242ec7b8913100730ca45d88a29016e2bba012c8cb23d200640d686f909e618bc3a992a9087602c4012956d11f6034c69a822b06de00e478c8fd71ede015480a4039828e0fac2818ec6806b12840108725006a0104a204035800a4c0422b40278c8e19942274005811e008404f803b0042021402480050ea6009c51a40058072008404280ab000a00d40f34005810a001401c82970042066c0294005822e00ec01080850092023c33786630cd21abc354942300c64b140e9811901d200140719553032a23a437b802f009e00fc5ca834f008a434a031c08f0042036c04280630e0606040714063810a0d1408b94230d521abc33486630cde00ec0428049008a378411a82a503ce259c0f4404597ae28aa01ec0210cde1c8c225829723d20a3a01dc03900760084042808f013e02ac01e80270cde0e243a9818b08960a5a01ec077004202ac047809f007200ec0cd8085007a0114029d1e1089617ec2f7818b070203aa022c039011e0214010809f05c500f60428021011e027c06d818105c500ee0108005010a079c0108034805b02b41f2802c806b0e0404780db010a027c08380ff02261bc4062402d976e2d0457d898d17a900ae0b7823c804709840644017801a01f2008c103001b020c0158011001a1c6438b8017004601940a94017801a1c6400b802b8022003438b871900b200b401581491db20fa4840402b80d600ac08e402d83e21afa015c011001a1c5c38c86bf0022003438c815f00b25144008808300d208447f54023820a0574193401785420046041806b00b20234037802900224c048f18007098e07e40f981f7026a347401140118032003438c801700224e3c06c4017801a1c1401580190e2201ac02c8017012e09fc06090871f5a1b04814803520d9005e00b806b1db2127408e40178032003438c808300d6016400b816101b1005e041810e802709f435682f8801b019c041806b023a003401e8013002e01bc01d9301064206d41938eda802f00340419301002e0234016803d00260034035811d010601642638d8f036a328a00bc021002e00f40098083001a01ac08e8067281e08440aa8044805b00a4016403d888a003201dc083001a21b497f806b023a498402c806d00de34740298603012a339a009c083002657fc006401781ea0032009c00d00ce020c02c8013024e023403780291ac6131a009c00d01064c02006c00d1fd2004c035811d06e64172009c01300ce49840418059002e31ac19d8c70802f01ac0c6811c80270034035811d00ce005c06c905d00263eb40d88fe880270064008c06b012e016495b8079007a00440098063129200ec0764017803201c4035870d0d5e19bc04b8093010d0036033800d00e2005c06c870d0d5e03da01dce2901a9005e0388019010601ac9118097001217d40fa801700764814a548ddc807700a4037808d00e2020c02c813f0229005e035801907390036006808305d24174006806724c201ac02c82a1209a1c4c9b5801721160c3404d83ff02ae3eb200bc03b0cde4a3a006c06b023a019c00b8133026200340ac814e802f498403383230e021c4c080806b023a01643378017021205140a7817b2b8e3db204ac66f082a10640e34067810601ac02c938f00ce025408e80c1017902562fa843880cf019c0468019010601ac02c809502d6572204ac06b00ce00640468169271e01649ce809b2b56052493392610106059c04a80cd0012001c2338dc4819b019c038808300b210f48bb81830e3902568b8809d012a) (ReplayFast.packedGroup 5 0x1408e807b01d2020406f80e704be3af474e839b092e02ea001c00107e6015c20883a5003202cc0618099000a000c354937f23fa524c1899403261e003400e400380020fcc02b841107520e9490d8019108e02cc061809903ea0014001806f088a002406c8097062609e408780a50a19002600083f300ae10441d480b3018607d40a6812b174e1ada001c0d700fe07d408e807b01d215bc04080df0006002c05a839b02223be2001c31301e6063c22b4001800a047400c80110002015c4b0800300120034009807519d6005404b86ad1416010c3528823004500561f8801505360f6401989af052d005606b82610015004e00880010006258400c801480173aa47538c97084e3a940a58ea280130004001801112c2006435786a900160054002811d00ea017400980088017244c92c80d68013208c1308ea480030034000802700220024354805d00390026006805e800f023c00686a900ba19a43319553005d000600081f3004e0044002801902c60374267843b003e17c4003800909ce002c04781370052480c057402987520e8400c806d063a07cc086858917360bea005c02700020064002811d000e058c98780348013058c070809b03460782003c0dd003200a4046938f09c2056a000c02700021a0c90b95ab00a2002400394a90281000600c800523d2009c008811d005a00c400584390876020402c85f1006a023c07080a10e6e00041c981791a1e035c01588b108e6289201ac1211196100c09290988017009c00680078096001c005800503420782018c0050d6647fc183930f00b20284094402d8cde0044013800523d204744be828b027a0034092909902723b7a009c0050032025c00886a90025009e008800500321ab404b8449001a19bc0138031007200b401d809100c200d201dc011000a00643568097001a19bc0138031089200e4016928d006b042c02d402d8022001400c86ad089200b416a811d0242100c0c48035012223f401f85f51e9a3fec477901c806b01840a14031800a006404b8021001a24ec0608041006a10ec6ee85f303061172016c005023a00641558041006a0244090806108062792013c0050032025c337800d00221ab4224811d005a009c15580350242100c86f402d800a006404b866f0042003400886ad0892282c22b91e9127637741668022804f0064008802716a200645118019000a553c04b866f0042003400886ad08922aa4247830516de119405c95dd02a21b4c020803508761c6c2f986f2804f01b400280970536007c1f0837f048a2e5c47f80a28023001400c80fd004e01b40228011005a00c450a8a1107c200ec051800700ca))) (q (ReplayFast.packedGroup 3 0x2e08e840308b23c62001c007001a000c000807f0042027c005845900060034003812d00170084000807f013e001400c800903ea0094005800f02960ac435b844b2ac60dec04b801b01a228d2007c009000201fc0fa800500320274953920721820c4ca0180f10a4204ec0f0400b800201fc9d795e725d500261d48036800f0034000807f00061acc03d80e9010247fc004800f01c6190c35780190d52000403f86690cde001c005400f80024dfc9be809c8017001404b9553001e013c5ca4009801a001408e8019024257fc201866f012e3c62001c0010032000c0068a7307e6015c20883a92436211c06b807f03ea) (q (ReplayFast.packedGroup 2 0x1408e800300ea01cc0fa80190042027c07480df0352039c0f0800f00161c3c3a98fdb08523f4a007c07507360fac518866f1f65002e0108fdd02ca19bc38d844b1fad000e0018007801a000401080ca80070034003800300164c04465805e8017001400c80030242001c006800100fe002c040802100f5) (ReplayFast.packedGroup 1 0x108017001a00640018001000a047403a8073000e031c01e8a34800f01d41bf8a348003000403f8009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35873 : (runProg 6 (evenMask 217) (s35873,get4 s35873 0) p35873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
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
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h35 h39 h62 h63 h80 h88 h91 h100 h102 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35873 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R Z7336 u88 88),(R u1 Z3 1)⟩,⟨(R Z695 u16 16),Z4751,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1627 u16 16),Z5459,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2515 113),Z6438,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z172,Z3978,(R (R (R Z7455 u16 16) u35 35) u80 80),Z172⟩,⟨Z1030,Z4910,Z1030,Z1030⟩,⟨Z1949,(R (R (R Z5773 u63 63) u100 100) u127 127),Z1949,Z1949⟩,⟨Z2731,Z6633,Z2731,Z2731⟩⟩,⟨⟨(R Z352 u103 103),Z4195,(R Z7734 u35 35),(R Z352 u103 103)⟩,⟨Z1204,Z5091,Z1204,Z1204⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨(R u124 Z3086 124),(R Z6830 u35 35),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z510,(R Z4436 u102 102),Z510,Z510⟩,⟨(R u124 Z1455 124),(R Z5278 u102 102),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2323 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,(R (R Z7071 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,Z7382,(R u65 Z32 65)⟩,⟨(R Z771 u80 80),Z4779,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5532 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6484 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4026,(R (R Z7473 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R Z4939 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2045,Z5968,Z2045,Z2045⟩,⟨(R u120 Z2867 120),Z6720,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4256 u20 20),(R Z7770 u35 35),(R Z379 u16 16)⟩,⟨Z1317,(R (R Z5147 u63 63) u127 127),Z1317,Z1317⟩,⟨Z2238,Z6132,Z2238,Z2238⟩,⟨(R u124 Z3102 124),(R Z6854 u35 35),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4532,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1484 93),(R Z5329 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,(R Z7143 u35 35),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R (R Z7417 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z906 u20 20),Z4806,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1811,(R Z5598 u100 100),Z1811,Z1811⟩,⟨(R u113 Z2602 113),Z6544,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z273,(R Z4084 u100 100),Z7596,Z273⟩,⟨Z1128,Z5005,Z1128,Z1128⟩,⟨Z2136,Z6002,Z2136,Z2136⟩,⟨(R u49 Z2895 49),Z6763,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z455,Z4318,Z7807,Z455⟩,⟨Z1348,(R (R (R Z5207 u20 20) u63 63) u127 127),Z1348,Z1348⟩,⟨(R Z2266 u60 60),Z6170,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u120 Z3310 120),Z6877,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z585,(R Z4596 u102 102),Z585,Z585⟩,⟨Z1500,(R Z5368 u20 20),Z1500,Z1500⟩,⟨(R Z2457 u16 16),Z6362,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3546,Z7208,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R (R Z7437 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u27 Z954 27),(R Z4850 u102 102),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1840 u35 35),(R (R Z5646 u63 63) u127 127),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6584 u35 35),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z309 39),Z4147,(R (R Z7654 u35 35) u88 88),(R u39 Z309 39)⟩,⟨Z1158,(R Z5063 u100 100),Z1158,Z1158⟩,⟨Z2164,Z6048,Z2164,Z2164⟩,⟨(R u124 Z2976 124),(R (R Z6788 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z492,(R (R Z4368 u63 63) u127 127),Z492,Z492⟩,⟨(R u27 Z1381 27),Z5236,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2302 45),Z6224,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3357,(R Z6971 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z613 u80 80),Z4676,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z5411 u20 20) u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2486 u80 80),(R Z6402 u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3614,Z7291,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R Z7353 u35 35),(R u65 Z20 65)⟩,⟨(R Z718 u80 80),Z4757,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1631 u16 16),(R Z5467 u100 100),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2519 113),(R Z6454 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z179,Z3994,(R (R (R Z7459 u16 16) u35 35) u80 80),Z179⟩,⟨(R Z1037 u88 88),(R (R Z4920 u63 63) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u39 (R Z1998 u35 35) 39),(R (R (R Z5801 u63 63) u102 102) u127 127),(R u39 (R Z1998 u35 35) 39),(R u39 (R Z1998 u35 35) 39)⟩,⟨(R u62 Z2752 62),Z6644,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z357,Z4212,Z7741,Z357⟩,⟨Z1254,(R Z5105 u100 100),Z1254,Z1254⟩,⟨Z2212,Z6090,Z2212,Z2212⟩,⟨(R u124 Z3090 124),(R Z6839 u35 35),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z519,Z4451,Z519,Z519⟩,⟨(R u124 Z1459 124),(R (R Z5297 u63 63) u127 127),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2328 109),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3456,(R (R Z7075 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R (R (R Z7402 u16 16) u35 35) u80 80),(R u1 Z37 1)⟩,⟨Z776,(R Z4786 u20 20),Z776,Z776⟩,⟨Z1729,Z5537,Z1729,Z1729⟩,⟨(R u113 Z2553 113),(R Z6498 u35 35),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,(R (R Z4048 u63 63) u127 127),(R (R Z7480 u16 16) u80 80),Z247⟩,⟨Z1096,Z4952,Z1096,Z1096⟩,⟨Z2083,Z5976,Z2083,Z2083⟩,⟨(R u120 Z2872 120),Z6725,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z392,(R Z4270 u20 20),(R Z7777 u35 35),Z392⟩,⟨Z1327,(R Z5158 u102 102),Z1327,Z1327⟩,⟨Z2242,Z6140,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6858,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4551 u63 63) u127 127),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1488 93),(R Z5335 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,(R (R Z6334 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3501,(R (R Z7191 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z69 65)⟩,⟨Z922,(R Z4816 u100 100),Z922,Z922⟩,⟨(R Z1815 u100 100),(R (R Z5607 u63 63) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2612 113),Z6554,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z284,Z4095,Z7605,Z284⟩,⟨(R Z1142 u88 88),(R Z5014 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2146,Z6014,Z2146,Z2146⟩,⟨(R u113 Z2928 113),Z6771,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z466,Z4327,Z7822,Z466⟩,⟨Z1354,(R Z5212 u100 100),Z1354,Z1354⟩,⟨(R u124 Z2274 124),Z6180,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3321,(R (R Z6902 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z590 u16 16),(R Z4604 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5376 u20 20) u100 100),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2461 u16 16),Z6374,(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3564,(R Z7239 u35 35),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R (R Z7442 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z983 u91 91),(R (R Z4859 u100 100) u102 102),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5718 u102 102),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6592 u35 35),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z328,(R Z4152 u100 100),(R Z7677 u88 88),Z328⟩,⟨Z1165,(R (R Z5072 u63 63) u127 127),Z1165,Z1165⟩,⟨Z2175,(R Z6056 u88 88),Z2175,Z2175⟩,⟨(R Z2997 u126 126),(R Z6797 u35 35),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z498,(R Z4387 u102 102),Z498,Z498⟩,⟨(R u27 Z1385 27),Z5242,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2310 45),Z6242,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3382,Z6994,Z3382,Z3382⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4706 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5422 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2496 49),Z6412,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3618,(R (R (R Z7298 u16 16) u35 35) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,Z7361,(R u65 Z24 65)⟩,⟨Z722,(R Z4768 u20 20),Z722,Z722⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5480 u63 63) u102 102) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R Z6462 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z189 u100 100),Z4007,(R (R Z7463 u16 16) u80 80),(R Z189 u100 100)⟩,⟨Z1042,Z4924,Z1042,Z1042⟩,⟨(R u39 Z2031 39),(R (R Z5846 u63 63) u127 127),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2773 120),Z6674,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z365,(R Z4219 u102 102),Z7748,Z365⟩,⟨(R u93 Z1286 93),(R Z5117 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2222,Z6106,Z2222,Z2222⟩,⟨(R u124 Z3094 124),Z6843,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4514 u100 100),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u29 Z1471 29),(R Z5313 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6308 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3463,(R (R Z7080 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R (R Z7406 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4792 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z6506,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z256,Z4062,(R (R Z7486 u16 16) u80 80),Z256⟩,⟨Z1108,Z4968,Z1108,Z1108⟩,⟨(R u45 Z2096 45),Z5986,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2880 120),(R Z6739 u35 35),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4288 u20 20),(R Z7784 u35 35),(R (R Z404 u80 80) u88 88)⟩,⟨Z1332,(R (R Z5177 u63 63) u127 127),Z1332,Z1332⟩,⟨Z2247,Z6148,Z2247,Z2247⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6864,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z568,(R Z4562 u100 100),Z568,Z568⟩,⟨(R u93 Z1492 93),(R (R Z5343 u20 20) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6344 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3527,(R (R Z7195 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3808,(R (R (R Z7427 u16 16) u80 80) u88 88),Z88⟩,⟨Z927,(R (R Z4825 u63 63) u127 127),Z927,Z927⟩,⟨Z1831,(R Z5618 u102 102),Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z6562,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z294,(R (R Z4118 u63 63) u127 127),Z7622,Z294⟩,⟨Z1146,(R (R Z5041 u63 63) u127 127),Z1146,Z1146⟩,⟨Z2153,Z6022,Z2153,Z2153⟩,⟨Z2942,(R (R Z6779 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z476,(R Z4334 u102 102),Z7847,Z476⟩,⟨Z1358,(R (R Z5221 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2281,(R Z6198 u35 35),Z2281,Z2281⟩,⟨Z3331,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3331,Z3331⟩⟩,⟨⟨Z595,Z4651,Z595,Z595⟩,⟨(R u29 Z1508 29),(R (R Z5384 u20 20) u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2472,Z6382,Z2472,Z2472⟩,⟨Z3572,(R Z7248 u35 35),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R (R Z7446 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z988 u91 91),(R Z4871 u102 102),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1936,Z5732,Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z6606,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z334,Z4162,(R Z7697 u35 35),Z334⟩,⟨Z1192,(R Z5077 u20 20),Z1192,Z1192⟩,⟨Z2180,(R Z6066 u35 35),Z2180,Z2180⟩,⟨(R u124 Z3033 124),Z6817,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z502,(R (R Z4417 u63 63) u127 127),Z502,Z502⟩,⟨(R u27 Z1416 27),Z5261,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2315 109),(R Z6260 u35 35),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,(R Z7003 u35 35),Z3395,Z3395⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4735 u20 20),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1581 93),Z5432,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z6420,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3639,(R (R Z7302 u16 16) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,Z7370,(R u65 Z28 65)⟩,⟨(R Z747 u16 16),Z4773,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5511 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6474 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z193 u100 100),(R Z4015 u102 102),(R (R Z7468 u16 16) u80 80),(R Z193 u100 100)⟩,⟨Z1065,Z4930,Z1065,Z1065⟩,⟨(R u39 Z2037 39),Z5958,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u39 Z2806 39),Z6694,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4250 u63 63) u127 127),Z7758,(R Z374 u16 16)⟩,⟨Z1307,(R Z5138 u100 100),Z1307,Z1307⟩,⟨Z2232,Z6116,Z2232,Z2232⟩,⟨(R u124 Z3098 124),(R Z6849 u35 35),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z545,(R Z4519 u102 102),Z545,Z545⟩,⟨(R u29 Z1477 29),(R (R Z5318 u20 20) u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),(R (R (R Z6314 u16 16) u35 35) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3488,(R Z7128 u35 35),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R (R Z7412 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4800,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5567,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2576 49),(R Z6536 u35 35),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z263,Z4078,(R Z7532 u35 35),Z263⟩,⟨Z1118,Z4980,Z1118,Z1118⟩,⟨(R u109 Z2121 109),(R Z5994 u35 35),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6755 u35 35),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4313,Z7797,(R u65 Z440 65)⟩,⟨Z1341,(R Z5197 u20 20),Z1341,Z1341⟩,⟨Z2255,Z6156,Z2255,Z2255⟩,⟨(R u62 Z3280 62),Z6869,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z575,(R (R (R Z4587 u63 63) u100 100) u127 127),Z575,Z575⟩,⟨(R u93 Z1496 93),(R (R Z5363 u20 20) u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z6352,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3534,(R (R Z7200 u16 16) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R (R (R Z7433 u16 16) u80 80) u88 88),(R u1 Z99 1)⟩,⟨Z933,Z4831,Z933,Z933⟩,⟨Z1835,Z5632,Z1835,Z1835⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6576 u35 35),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z298 u102 102),Z4134,(R (R Z7643 u35 35) u88 88),(R Z298 u102 102)⟩,⟨Z1151,Z5058,Z1151,Z1151⟩,⟨Z2159,Z6038,Z2159,Z2159⟩,⟨(R u62 Z2964 62),(R (R (R Z6784 u16 16) u35 35) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z486,Z4350,Z486,Z486⟩,⟨(R u27 Z1368 27),Z5228,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u45 Z2297 45),Z6208,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,(R (R Z6939 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z606,(R (R Z4669 u63 63) u127 127),Z606,Z606⟩,⟨(R u93 Z1528 93),(R Z5398 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2482,Z6390,Z2482,Z2482⟩,⟨Z3591,(R Z7259 u35 35),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3878,(R (R Z7451 u16 16) u80 80),(R Z164 u20 20)⟩,⟨Z1023,(R (R Z4893 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1945,(R (R Z5742 u63 63) u127 127),Z1945,Z1945⟩,⟨(R u113 Z2713 113),Z6616,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4186 u63 63) u127 127),Z7705,(R Z348 u103 103)⟩,⟨(R Z1197 u88 88),(R Z5083 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2185,Z6074,Z2185,Z2185⟩,⟨(R u124 Z3082 124),(R Z6822 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z506,Z4427,Z506,Z506⟩,⟨Z1451,(R (R Z5268 u100 100) u102 102),Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z6270,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3432,(R Z7056 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4741 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,Z5437,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6428,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3671,(R Z7311 u35 35),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3679,(R Z7344 u35 35),(R u1 Z8 1)⟩,⟨Z696,(R Z4752 u20 20),Z696,Z696⟩,⟨Z1628,(R (R Z5463 u63 63) u127 127),Z1628,Z1628⟩,⟨(R u113 Z2516 113),Z6442,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z173,Z3982,(R (R (R Z7456 u16 16) u35 35) u80 80),Z173⟩,⟨Z1031,(R Z4911 u100 100),Z1031,Z1031⟩,⟨Z1950,(R (R (R Z5778 u63 63) u100 100) u127 127),Z1950,Z1950⟩,⟨Z2734,Z6636,Z2734,Z2734⟩⟩,⟨⟨Z353,Z4196,(R Z7735 u35 35),Z353⟩,⟨Z1209,(R Z5093 u102 102),Z1209,Z1209⟩,⟨Z2199,Z6084,Z2199,Z2199⟩,⟨(R u124 Z3087 124),Z6831,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z511,Z4442,Z511,Z511⟩,⟨Z1456,(R Z5279 u102 102),Z1456,Z1456⟩,⟨(R u109 Z2324 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,(R (R Z7072 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,Z7387,(R u65 Z34 65)⟩,⟨(R Z772 u80 80),(R (R Z4783 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5533 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6486 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4030,(R (R Z7474 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),(R Z4941 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2048,(R (R Z5970 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u120 Z2868 120),Z6721,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z380,(R Z4258 u20 20),(R Z7774 u35 35),Z380⟩,⟨Z1321,(R (R Z5148 u100 100) u102 102),Z1321,Z1321⟩,⟨Z2239,(R Z6134 u35 35),Z2239,Z2239⟩,⟨(R u124 Z3103 124),(R Z6855 u35 35),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z560,Z4534,Z560,Z560⟩,⟨(R u93 Z1485 93),(R (R Z5330 u20 20) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3496,(R (R Z7173 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R (R Z7419 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z907 u20 20),Z4808,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5599 u102 102),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2603 113),Z6546,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z275,(R Z4086 u102 102),(R Z7597 u35 35),Z275⟩,⟨Z1139,Z5007,Z1139,Z1139⟩,⟨Z2138,Z6004,Z2138,Z2138⟩,⟨(R u49 Z2901 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z459,Z4319,Z7816,Z459⟩,⟨Z1349,Z5208,Z1349,Z1349⟩,⟨Z2269,(R (R Z6174 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3317,Z6882,Z3317,Z3317⟩⟩,⟨⟨(R Z586 u16 16),(R Z4597 u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z5372 u20 20) u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2458 u16 16),Z6364,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3547,Z7209,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3843,(R (R Z7438 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z959 u20 20),Z4852,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1843 u35 35),(R (R Z5708 u100 100) u102 102),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6586 u35 35),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u39 Z310 39),Z4148,(R (R Z7658 u35 35) u88 88),(R u39 Z310 39)⟩,⟨Z1160,(R Z5064 u102 102),Z1160,Z1160⟩,⟨Z2166,Z6050,Z2166,Z2166⟩,⟨(R u124 Z2986 124),(R (R Z6790 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z495,(R Z4382 u100 100),Z495,Z495⟩,⟨(R u27 Z1382 27),(R Z5237 u100 100),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2303 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3359,(R (R Z6973 u35 35) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4691 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1553,Z5418,Z1553,Z1553⟩,⟨(R Z2487 u80 80),Z6406,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3615,(R (R Z7293 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,Z7354,(R u65 Z21 65)⟩,⟨(R Z719 u80 80),(R Z4758 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5472 u63 63) u100 100) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z6456 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z181,Z3998,(R (R (R Z7460 u16 16) u35 35) u80 80),Z181⟩,⟨(R Z1038 u88 88),(R Z4921 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u39 (R Z1999 u35 35) 39),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u39 (R Z1999 u35 35) 39),(R u39 (R Z1999 u35 35) 39)⟩,⟨(R u62 Z2754 62),Z6648,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z359,(R Z4214 u100 100),Z7742,Z359⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5110,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2217,Z6094,Z2217,Z2217⟩,⟨(R u124 Z3091 124),Z6840,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z521,(R (R Z4466 u63 63) u127 127),Z521,Z521⟩,⟨(R Z1460 u91 91),Z5298,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨Z2329,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2329,Z2329⟩,⟨Z3458,(R (R Z7076 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R (R Z7403 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4788 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,(R (R Z5541 u63 63) u127 127),Z1730,Z1730⟩,⟨(R u113 Z2554 113),(R Z6500 u35 35),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z249,Z4050,(R (R Z7481 u16 16) u80 80),Z249⟩,⟨Z1099,Z4959,Z1099,Z1099⟩,⟨(R u45 Z2084 45),Z5978,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2874 120),(R (R Z6733 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4274 u20 20) u100 100),(R Z7779 u35 35),(R (R Z400 u80 80) u88 88)⟩,⟨Z1328,(R Z5159 u102 102),Z1328,Z1328⟩,⟨Z2243,Z6142,Z2243,Z2243⟩,⟨(R u62 Z3169 62),Z6861,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4552 u63 63) u127 127),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1489 93),(R (R (R Z5339 u20 20) u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,(R (R Z7192 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z70 65)⟩,⟨Z923,(R Z4817 u102 102),Z923,Z923⟩,⟨(R Z1817 u103 103),(R (R Z5608 u100 100) u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),Z6556,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,Z4099,Z7612,Z285⟩,⟨(R Z1143 u88 88),(R (R (R Z5020 u63 63) u100 100) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2150,Z6016,Z2150,Z2150⟩,⟨(R u113 Z2933 113),Z6772,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z471,Z4328,Z7826,Z471⟩,⟨Z1355,(R Z5213 u102 102),Z1355,Z1355⟩,⟨Z2275,Z6182,Z2275,Z2275⟩,⟨Z3323,(R Z6905 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4618 u63 63) u102 102) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5377 u20 20) u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2466,Z6376,Z2466,Z2466⟩,⟨Z3566,Z7240,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R (R Z7443 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z984 u91 91),(R Z4861 u100 100),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u109 Z1917 109),(R Z5719 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2667 120),(R Z6596 u35 35),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z329,(R Z4154 u102 102),(R Z7688 u35 35),Z329⟩,⟨Z1167,(R Z5073 u20 20),Z1167,Z1167⟩,⟨Z2176,Z6058,Z2176,Z2176⟩,⟨Z2999,Z6799,Z2999,Z2999⟩⟩,⟨⟨Z499,(R Z4388 u102 102),Z499,Z499⟩,⟨(R u27 Z1386 27),(R (R Z5246 u63 63) u127 127),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6246 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3385,Z6995,Z3385,Z3385⟩⟩,⟨⟨Z618,(R (R Z4707 u63 63) u127 127),Z618,Z618⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5425,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u49 Z2497 49),(R Z6414 u35 35),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3619,(R (R Z7299 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7362 u35 35),(R u65 Z25 65)⟩,⟨Z724,Z4769,Z724,Z724⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5493 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R Z6464 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4010 u100 100),(R (R Z7465 u16 16) u80 80),(R Z190 u100 100)⟩,⟨(R u29 Z1044 29),Z4926,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2032 39),(R (R Z5856 u63 63) u127 127),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6676,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z366,Z4227,Z7749,Z366⟩,⟨(R u93 Z1287 93),(R Z5118 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,(R (R Z6110 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u124 Z3095 124),Z6846,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z539,(R Z4515 u100 100),Z539,Z539⟩,⟨(R u29 Z1473 29),(R Z5314 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3464,(R (R Z7081 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R (R Z7409 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4794 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,(R Z5553 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2558 113),Z6508,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z258,Z4064,(R (R Z7488 u16 16) u80 80),Z258⟩,⟨Z1111,Z4973,Z1111,Z1111⟩,⟨Z2107,Z5988,Z2107,Z2107⟩,⟨(R u120 Z2883 120),Z6741,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z4310 u20 20) u63 63) u127 127),(R Z7785 u35 35),(R (R Z405 u80 80) u88 88)⟩,⟨Z1333,(R (R Z5182 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2249,Z6149,Z2249,Z2249⟩,⟨(R u62 (R Z3182 u61 61) 62),Z6866,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z569,(R Z4563 u100 100),Z569,Z569⟩,⟨(R u93 Z1493 93),(R Z5345 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R (R Z6346 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3528,(R (R Z7196 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z89 1)⟩,⟨Z930,Z4827,Z930,Z930⟩,⟨Z1832,(R Z5619 u102 102),Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R Z6570 u35 35),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4119 u63 63) u127 127),(R (R Z7634 u35 35) u88 88),(R Z295 u102 102)⟩,⟨(R Z1147 u88 88),Z5042,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,Z6024,Z2156,Z2156⟩,⟨Z2946,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z477,(R Z4336 u102 102),Z477,Z477⟩,⟨Z1359,Z5222,Z1359,Z1359⟩,⟨(R u124 Z2284 124),(R Z6200 u35 35),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3333,(R (R Z6935 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z599,Z4652,Z599,Z599⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5385 u20 20) u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2473,Z6384,Z2473,Z2473⟩,⟨Z3574,Z7250,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R (R Z7447 u16 16) u80 80),Z141⟩,⟨Z1017,(R (R (R Z4875 u63 63) u102 102) u127 127),Z1017,Z1017⟩,⟨Z1937,Z5733,Z1937,Z1937⟩,⟨(R u49 Z2688 49),Z6608,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z340,Z4163,(R Z7698 u35 35),Z340⟩,⟨Z1193,(R (R Z5079 u20 20) u102 102),Z1193,Z1193⟩,⟨Z2182,(R Z6068 u35 35),Z2182,Z2182⟩,⟨(R (R Z3051 u91 91) u127 127),(R Z6818 u88 88),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z503,(R (R Z4418 u63 63) u127 127),Z503,Z503⟩,⟨(R u27 Z1419 27),Z5262,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2316 109),Z6262,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3397,(R Z7008 u35 35),Z3397,Z3397⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4736,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1582 93),(R Z5433 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z6422,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3641,(R (R Z7304 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,Z7371,(R u65 Z29 65)⟩,⟨(R Z748 u16 16),(R Z4774 u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5512 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6476 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4016 u102 102),(R (R Z7469 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),Z4931,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2039 39),Z5960,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2817 120),Z6696,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4251 u63 63) u127 127),Z7762,(R Z375 u16 16)⟩,⟨Z1310,Z5141,Z1310,Z1310⟩,⟨Z2235,Z6118,Z2235,Z2235⟩,⟨(R u124 Z3099 124),(R Z6850 u35 35),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z547,(R Z4520 u102 102),Z547,Z547⟩,⟨(R u29 Z1478 29),(R Z5321 u20 20),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z6316 u16 16) u35 35) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3489,Z7130,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R (R Z7413 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z883,Z4802,Z883,Z883⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5571 u63 63) u127 127),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2577 49),Z6538,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z267,Z4080,(R Z7533 u35 35),Z267⟩,⟨Z1119,(R Z4981 u100 100),Z1119,Z1119⟩,⟨(R u109 Z2122 109),(R Z5996 u35 35),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6756,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4314,Z7801,(R u65 Z441 65)⟩,⟨Z1344,(R (R Z5199 u20 20) u102 102),Z1344,Z1344⟩,⟨Z2257,Z6158,Z2257,Z2257⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6872,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z579,(R (R (R Z4588 u63 63) u100 100) u127 127),Z579,Z579⟩,⟨(R u93 Z1497 93),(R (R Z5364 u20 20) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R Z6354 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3536,(R (R Z7201 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R (R Z7434 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z934,Z4833,Z934,Z934⟩,⟨Z1836,Z5633,Z1836,Z1836⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6578 u35 35),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z299 u102 102),Z4136,(R Z7645 u88 88),(R Z299 u102 102)⟩,⟨Z1152,Z5059,Z1152,Z1152⟩,⟨Z2160,(R (R Z6042 u16 16) u80 80),Z2160,Z2160⟩,⟨(R u62 Z2965 62),(R (R Z6785 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z488,Z4351,Z488,Z488⟩,⟨(R u27 Z1369 27),Z5229,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 Z2298 45),Z6210,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,(R (R Z6941 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z607,(R (R Z4670 u63 63) u127 127),Z607,Z607⟩,⟨(R u93 Z1529 93),(R (R (R Z5402 u20 20) u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2483 u80 80),Z6392,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3595,Z7272,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3879,(R (R Z7452 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z1024,(R (R Z4897 u63 63) u127 127),Z1024,Z1024⟩,⟨Z1946,(R (R Z5746 u63 63) u127 127),Z1946,Z1946⟩,⟨(R u113 Z2714 113),Z6620,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4187 u63 63) u127 127),Z7706,(R Z349 u103 103)⟩,⟨(R Z1198 u88 88),(R (R (R Z5087 u20 20) u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2186,Z6076,Z2186,Z2186⟩,⟨(R u124 Z3083 124),(R Z6823 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z507,(R Z4430 u100 100),Z507,Z507⟩,⟨(R u124 Z1452 124),(R Z5270 u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2320 109),Z6276,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3433,(R Z7059 u35 35),Z3433,Z3433⟩⟩,⟨⟨Z671,(R Z4742 u102 102),Z671,Z671⟩,⟨Z1617,(R (R Z5442 u63 63) u127 127),Z1617,Z1617⟩,⟨(R u113 Z2512 113),Z6430,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3672,Z7313,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3680,Z7345,(R u1 Z18 1)⟩,⟨Z714,Z4753,Z714,Z714⟩,⟨(R Z1629 u16 16),(R (R Z5464 u100 100) u102 102),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2517 113),Z6444,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z175,(R Z3986 u20 20),(R (R (R Z7457 u16 16) u35 35) u80 80),Z175⟩,⟨Z1035,(R Z4912 u102 102),Z1035,Z1035⟩,⟨(R u39 Z1980 39),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u62 Z2742 62),Z6638,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z354,Z4203,(R Z7739 u35 35),Z354⟩,⟨Z1215,(R (R Z5101 u63 63) u127 127),Z1215,Z1215⟩,⟨(R Z2210 u35 35),Z6086,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u124 Z3088 124),Z6832,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z512,Z4449,Z512,Z512⟩,⟨(R u124 Z1457 124),(R Z5280 u102 102),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2325 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,(R (R (R Z7073 u16 16) u35 35) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R (R (R Z7399 u16 16) u80 80) u88 88),Z35⟩,⟨(R Z773 u80 80),(R Z4784 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1712,Z5535,Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6494,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4046 u63 63) u127 127),(R (R Z7477 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1088 93),(R Z4947 u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u120 Z2076 120),(R (R Z5972 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2869 120),(R Z6722 u35 35),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z383,(R Z4259 u20 20),(R Z7775 u35 35),Z383⟩,⟨Z1322,(R Z5150 u100 100),Z1322,Z1322⟩,⟨Z2240,(R Z6136 u35 35),Z2240,Z2240⟩,⟨(R u124 Z3104 124),Z6856,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z561 u91 91),Z4535,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1486 93),(R (R Z5331 u20 20) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3498,Z7180,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R (R Z7421 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z920,(R (R Z4812 u63 63) u127 127),Z920,Z920⟩,⟨(R (R Z1813 u100 100) u103 103),Z5601,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2604 113),Z6548,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z276,(R Z4088 u102 102),(R Z7598 u35 35),Z276⟩,⟨Z1140,(R (R Z5011 u63 63) u127 127),Z1140,Z1140⟩,⟨Z2140,Z6008,Z2140,Z2140⟩,⟨(R u113 Z2921 113),Z6769,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z460,Z4320,Z7818,Z460⟩,⟨Z1350,Z5209,Z1350,Z1350⟩,⟨(R u124 Z2271 124),(R (R Z6176 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3319,(R (R Z6886 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z587 u16 16),(R Z4602 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1502 29),(R (R (R Z5373 u20 20) u100 100) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2459 u16 16),(R Z6366 u35 35),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3550,(R Z7233 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R (R Z7439 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z968,Z4854,Z968,Z968⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5711 u100 100),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2661 120),(R Z6588 u35 35),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4150 u100 100),(R (R Z7659 u35 35) u88 88),(R u39 Z320 39)⟩,⟨Z1161,Z5066,Z1161,Z1161⟩,⟨Z2170,Z6052,Z2170,Z2170⟩,⟨(R u124 Z2987 124),(R (R Z6791 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z496,(R Z4385 u102 102),Z496,Z496⟩,⟨(R u27 Z1383 27),(R Z5238 u102 102),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2306 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3361,Z6984,Z3361,Z3361⟩⟩,⟨⟨Z615,(R (R Z4692 u63 63) u127 127),Z615,Z615⟩,⟨(R u29 (R u27 Z1554 27) 29),Z5420,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u49 Z2490 49),Z6408,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3616,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,Z7356,(R u65 Z22 65)⟩,⟨(R Z720 u80 80),Z4761,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5474 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2523 49),(R (R Z6458 u35 35) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z184,Z3999,(R (R Z7461 u16 16) u80 80),Z184⟩,⟨(R Z1040 u88 88),Z4922,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u39 Z2001 39),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2757 u56 56),Z6656,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z360,(R Z4215 u100 100),Z7746,Z360⟩,⟨(R u29 (R u27 Z1266 27) 29),(R (R Z5114 u63 63) u127 127),(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨Z2219,Z6096,Z2219,Z2219⟩,⟨(R u124 Z3092 124),Z6841,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4467 u63 63) u127 127),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u29 Z1469 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3460,(R (R Z7077 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R (R Z7404 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4789 u20 20) u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,(R (R Z5542 u100 100) u102 102),Z1733,Z1733⟩,⟨(R u113 Z2555 113),Z6502,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z251,Z4054,(R (R Z7482 u16 16) u80 80),Z251⟩,⟨Z1105,Z4960,Z1105,Z1105⟩,⟨(R u45 Z2089 45),Z5980,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2877 120),(R Z6736 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4278 u20 20) u102 102),(R Z7781 u35 35),(R Z402 u88 88)⟩,⟨Z1329,(R Z5160 u102 102),Z1329,Z1329⟩,⟨Z2244,Z6144,Z2244,Z2244⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6862,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z565,(R (R Z4554 u100 100) u102 102),Z565,Z565⟩,⟨(R u93 Z1490 93),(R Z5341 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6337 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3506,(R (R (R Z7193 u16 16) u35 35) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R (R (R (R Z7425 u16 16) u35 35) u80 80) u88 88),(R u65 Z71 65)⟩,⟨Z924,Z4819,Z924,Z924⟩,⟨Z1829,(R Z5610 u100 100),Z1829,Z1829⟩,⟨(R u113 Z2614 113),Z6558,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z287,Z4102,Z7613,Z287⟩,⟨(R Z1144 u88 88),(R Z5023 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2151,Z6018,Z2151,Z2151⟩,⟨(R u113 Z2934 113),Z6773,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z472,(R Z4330 u100 100),Z7839,Z472⟩,⟨Z1356,Z5215,Z1356,Z1356⟩,⟨(R u124 Z2278 124),Z6192,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3325,Z6925,Z3325,Z3325⟩⟩,⟨⟨Z593,(R (R (R Z4619 u63 63) u102 102) u127 127),Z593,Z593⟩,⟨(R u29 Z1506 29),(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2467,Z6378,Z2467,Z2467⟩,⟨Z3569,Z7241,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R (R (R Z7444 u16 16) u35 35) u80 80),(R u65 Z128 65)⟩,⟨Z985,(R (R (R Z4867 u63 63) u100 100) u127 127),Z985,Z985⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5720 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u124 Z2669 124),Z6602,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z331,(R Z4155 u102 102),Z7689,Z331⟩,⟨Z1169,(R Z5074 u20 20),Z1169,Z1169⟩,⟨Z2177,Z6062,Z2177,Z2177⟩,⟨(R u27 Z3019 27),Z6801,(R u27 Z3019 27),(R u27 Z3019 27)⟩⟩,⟨⟨Z500,Z4402,Z500,Z500⟩,⟨Z1413,(R Z5258 u100 100),Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6254,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,(R Z7001 u35 35),Z3393,Z3393⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4708 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 (R u27 Z1565 27) 29),Z5426,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u49 Z2505 49),(R Z6416 u35 35),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3620,(R (R Z7300 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R Z7363 u35 35),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),Z4770,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5498 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R Z6468 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4011 u100 100),(R (R Z7466 u16 16) u80 80),(R Z191 u100 100)⟩,⟨(R u29 Z1056 29),(R Z4927 u100 100),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z2034 39),Z5954,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2787,Z6680,Z2787,Z2787⟩⟩,⟨⟨Z369,Z4234,Z7754,Z369⟩,⟨(R u93 Z1299 93),Z5122,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2224,(R (R Z6112 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u124 Z3096 124),Z6847,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z542,(R Z4516 u100 100),Z542,Z542⟩,⟨(R u29 Z1474 29),(R Z5316 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,(R Z7107 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R (R Z7410 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4798 u20 20) u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,(R Z5554 u102 102),Z1737,Z1737⟩,⟨Z2574,Z6524,Z2574,Z2574⟩⟩,⟨⟨Z261,Z4066,Z7497,Z261⟩,⟨Z1114,Z4974,Z1114,Z1114⟩,⟨(R u109 Z2110 109),Z5990,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2887 120),Z6742,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4311 u20 20) u63 63) u127 127),(R Z7786 u35 35),(R u1 Z408 1)⟩,⟨Z1335,(R (R Z5186 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2251,Z6152,Z2251,Z2251⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6867,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z573,(R Z4564 u100 100),Z573,Z573⟩,⟨(R u93 Z1494 93),(R Z5347 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6348 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3531,(R (R Z7197 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z90 1)⟩,⟨Z931,(R Z4828 u100 100),Z931,Z931⟩,⟨Z1833,(R Z5620 u102 102),Z1833,Z1833⟩,⟨Z2626,(R Z6572 u35 35),Z2626,Z2626⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4120 u63 63) u127 127),(R Z7635 u88 88),(R Z296 u102 102)⟩,⟨Z1148,(R (R Z5046 u63 63) u127 127),Z1148,Z1148⟩,⟨Z2157,Z6030,Z2157,Z2157⟩,⟨(R u62 Z2952 62),(R (R Z6782 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z478,Z4342,Z478,Z478⟩,⟨(R u27 Z1362 27),Z5224,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u124 Z2287 124),Z6202,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3335,(R (R (R Z6937 u16 16) u35 35) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z600,Z4655,Z600,Z600⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R (R Z5389 u20 20) u63 63) u102 102) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2475,Z6386,Z2475,Z2475⟩,⟨Z3575,(R Z7257 u35 35),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z159,Z3876,(R (R Z7448 u16 16) u80 80),Z159⟩,⟨Z1018,Z4884,Z1018,Z1018⟩,⟨Z1940,(R (R Z5737 u63 63) u127 127),Z1940,Z1940⟩,⟨(R Z2705 u61 61),Z6612,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z343,Z4164,(R Z7699 u35 35),Z343⟩,⟨(R Z1195 u88 88),(R Z5081 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2183,Z6070,Z2183,Z2183⟩,⟨(R u124 Z3079 124),(R Z6819 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z504,(R (R Z4419 u63 63) u127 127),Z504,Z504⟩,⟨Z1425,Z5263,Z1425,Z1425⟩,⟨(R u109 Z2317 109),Z6264,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3399,Z7016,Z3399,Z3399⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4738,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5434 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),Z6424,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3653,(R (R Z7305 u16 16) u80 80),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3718,Z7377,(R u65 Z30 65)⟩,⟨Z750,(R Z4775 u102 102),Z750,Z750⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5516,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6478 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4022,(R (R Z7470 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u93 Z1076 93),Z4932,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2041,Z5962,Z2041,Z2041⟩,⟨(R u120 Z2820 120),Z6714,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4252 u63 63) u127 127),Z7767,(R Z377 u16 16)⟩,⟨Z1315,Z5142,Z1315,Z1315⟩,⟨Z2236,(R Z6122 u88 88),Z2236,Z2236⟩,⟨(R u124 Z3100 124),(R Z6851 u35 35),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z551,Z4527,Z551,Z551⟩,⟨(R u29 Z1480 29),(R Z5322 u20 20),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2338 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3491,(R Z7138 u35 35),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R (R (R Z7414 u16 16) u35 35) u80 80),(R u65 Z63 65)⟩,⟨(R Z904 u20 20),(R Z4803 u100 100),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1762 u100 100),(R (R Z5576 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2579 49),Z6540,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z268,(R Z4082 u100 100),(R Z7537 u35 35),Z268⟩,⟨Z1120,Z4986,Z1120,Z1120⟩,⟨(R u109 Z2128 109),Z5998,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6757,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4315,Z7803,(R u65 Z446 65)⟩,⟨Z1345,(R Z5202 u20 20),Z1345,Z1345⟩,⟨Z2260,Z6162,Z2260,Z2260⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6873,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z580,(R Z4594 u102 102),Z580,Z580⟩,⟨(R u93 Z1498 93),(R Z5366 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,(R Z6356 u88 88),Z2435,Z2435⟩,⟨Z3540,(R Z7203 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R (R (R Z7435 u16 16) u35 35) u80 80),(R u1 Z102 1)⟩,⟨Z936,(R (R Z4837 u63 63) u127 127),Z936,Z936⟩,⟨Z1837,(R (R Z5637 u63 63) u127 127),Z1837,Z1837⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6580 u35 35),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z300,Z4138,(R Z7646 u88 88),Z300⟩,⟨Z1154,Z5060,Z1154,Z1154⟩,⟨Z2161,(R (R Z6044 u16 16) u80 80),Z2161,Z2161⟩,⟨(R Z2970 u60 60),(R (R Z6786 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z489,(R (R Z4366 u63 63) u127 127),Z489,Z489⟩,⟨(R u27 Z1370 27),Z5230,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u45 Z2299 45),Z6218,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,(R (R Z6944 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z611,(R (R Z4671 u63 63) u127 127),Z611,Z611⟩,⟨(R u93 Z1531 93),(R Z5403 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),Z6394,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3596,Z7275,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3881,(R (R (R Z7453 u16 16) u35 35) u80 80),(R Z166 u20 20)⟩,⟨Z1025,Z4904,Z1025,Z1025⟩,⟨Z1947,(R (R Z5754 u100 100) u102 102),Z1947,Z1947⟩,⟨(R u113 Z2719 113),Z6624,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4188 u63 63) u127 127),Z7711,(R Z350 u103 103)⟩,⟨(R Z1199 u88 88),Z5088,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2187,Z6078,Z2187,Z2187⟩,⟨(R u124 Z3084 124),(R Z6828 u88 88),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z508,(R Z4434 u102 102),Z508,Z508⟩,⟨Z1453,(R Z5271 u100 100),Z1453,Z1453⟩,⟨(R u109 Z2321 109),Z6280,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3434,(R (R Z7069 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z692 u16 16),Z4744,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1621,(R Z5454 u100 100),Z1621,Z1621⟩,⟨(R u113 Z2513 113),Z6432,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3674,(R Z7332 u88 88),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3682,Z7352,(R u65 Z19 65)⟩,⟨Z715,Z4755,Z715,Z715⟩,⟨(R Z1630 u16 16),(R Z5466 u100 100),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2518 113),(R Z6452 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z178,Z3991,(R (R (R Z7458 u16 16) u35 35) u80 80),Z178⟩,⟨(R Z1036 u88 88),Z4915,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u39 Z1987 39),(R Z5796 u102 102),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u62 Z2751 62),Z6640,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z356,Z4211,(R Z7740 u35 35),Z356⟩,⟨(R (R Z1224 u20 20) u56 56),Z5104,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2211 u35 35),Z6088,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u124 Z3089 124),Z6833,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u27 Z518 27),Z4450,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u124 Z1458 124),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2326 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,(R (R Z7074 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R (R Z7401 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z774 u80 80),(R Z4785 u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1723,Z5536,Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6496,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,(R (R Z4047 u63 63) u127 127),(R (R Z7478 u16 16) u80 80),Z244⟩,⟨Z1095,(R (R (R Z4951 u20 20) u63 63) u127 127),Z1095,Z1095⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z5974,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u120 Z2871 120),Z6724,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z386,(R Z4262 u20 20),(R Z7776 u35 35),Z386⟩,⟨Z1323,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1323,Z1323⟩,⟨Z2241,Z6138,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6857,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4550 u63 63) u127 127),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1487 93),(R Z5333 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6332 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3500,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R (R Z7422 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z921,Z4815,Z921,Z921⟩,⟨(R (R Z1814 u100 100) u103 103),Z5603,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2605 113),Z6552,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z281,Z4094,(R Z7604 u35 35),Z281⟩,⟨Z1141,(R (R Z5012 u100 100) u102 102),Z1141,Z1141⟩,⟨Z2144,Z6012,Z2144,Z2144⟩,⟨(R u113 Z2927 113),(R Z6770 u35 35),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z465,Z4326,Z7819,Z465⟩,⟨Z1353,Z5211,Z1353,Z1353⟩,⟨Z2272,Z6178,Z2272,Z2272⟩,⟨Z3320,(R Z6892 u35 35),Z3320,Z3320⟩⟩,⟨⟨(R Z588 u16 16),(R Z4603 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5375 u20 20) u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2460 u16 16),(R Z6368 u35 35),(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3563,Z7238,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R (R Z7440 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z969,(R (R Z4858 u63 63) u127 127),Z969,Z969⟩,⟨(R u45 Z1879 45),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 Z2663 124),(R Z6590 u35 35),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z321,(R Z4151 u100 100),(R Z7667 u88 88),Z321⟩,⟨Z1164,Z5068,Z1164,Z1164⟩,⟨Z2171,(R Z6054 u88 88),Z2171,Z2171⟩,⟨(R u124 Z2988 124),(R (R Z6792 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z497,(R Z4386 u102 102),Z497,Z497⟩,⟨(R u27 Z1384 27),Z5241,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2308 45),Z6238,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3373,(R Z6992 u35 35),Z3373,Z3373⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4705 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5421 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2494 49),Z6410,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3617,(R (R Z7296 u16 16) u80 80),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,Z7357,(R u65 Z23 65)⟩,⟨(R Z721 u80 80),(R (R Z4767 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5475 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),(R (R Z6460 u35 35) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z188,Z4006,(R (R Z7462 u16 16) u80 80),Z188⟩,⟨(R Z1041 u88 88),Z4923,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2030,(R (R Z5842 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u120 Z2764 120),Z6658,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z363,(R Z4218 u102 102),Z7747,Z363⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5116,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨Z2220,Z6102,Z2220,Z2220⟩,⟨(R u124 Z3093 124),Z6842,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4468 u63 63) u127 127),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u29 Z1470 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3462,(R (R Z7078 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R (R Z7405 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4790 u20 20) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,(R Z5546 u100 100),Z1734,Z1734⟩,⟨(R u113 Z2556 113),Z6504,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z255,(R Z4058 u20 20),(R (R Z7484 u16 16) u80 80),Z255⟩,⟨Z1107,(R (R Z4965 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u45 Z2090 45),(R Z5984 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2878 120),Z6738,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4286 u20 20),(R Z7782 u35 35),(R (R Z403 u80 80) u88 88)⟩,⟨Z1330,(R (R (R Z5164 u63 63) u102 102) u127 127),Z1330,Z1330⟩,⟨Z2246,Z6146,Z2246,Z2246⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6863,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z567,(R (R Z4556 u100 100) u102 102),Z567,Z567⟩,⟨(R u93 Z1491 93),(R (R Z5342 u20 20) u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3525,(R (R Z7194 u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z87,Z3800,(R (R (R Z7426 u16 16) u80 80) u88 88),Z87⟩,⟨Z926,Z4821,Z926,Z926⟩,⟨Z1830,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z6560,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,(R (R Z4117 u63 63) u127 127),Z7617,Z290⟩,⟨(R Z1145 u88 88),(R (R (R Z5028 u63 63) u102 102) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2152,Z6020,Z2152,Z2152⟩,⟨(R u113 Z2939 113),Z6778,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z475,(R Z4332 u100 100),Z7842,Z475⟩,⟨Z1357,Z5216,Z1357,Z1357⟩,⟨(R u124 Z2280 124),Z6194,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3328,(R (R Z6932 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z594,(R (R (R Z4620 u63 63) u102 102) u127 127),Z594,Z594⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5383 u20 20) u102 102),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2469,Z6380,Z2469,Z2469⟩,⟨Z3570,Z7242,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R (R Z7445 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z986 u91 91),(R Z4869 u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1930,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1930,Z1930⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6604,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z332,(R Z4156 u102 102),Z7691,Z332⟩,⟨Z1172,(R Z5075 u20 20),Z1172,Z1172⟩,⟨Z2179,Z6064,Z2179,Z2179⟩,⟨(R u124 Z3028 124),Z6805,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z501,Z4403,Z501,Z501⟩,⟨(R u27 Z1414 27),(R Z5259 u102 102),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2314 109),(R Z6258 u35 35),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3394,(R Z7002 u35 35),Z3394,Z3394⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4733,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z6418,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3633,(R (R Z7301 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R Z7364 u35 35),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),Z4771,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5502 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6470 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4014 u102 102),(R (R Z7467 u16 16) u80 80),(R Z192 u100 100)⟩,⟨(R u29 Z1057 29),(R Z4928 u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z2035 39),Z5956,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2803 39),Z6692,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z372,Z4235,Z7757,Z372⟩,⟨(R Z1304 u91 91),(R (R Z5126 u63 63) u127 127),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2231,Z6114,Z2231,Z2231⟩,⟨(R u124 Z3097 124),(R Z6848 u35 35),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z543,(R Z4518 u102 102),Z543,Z543⟩,⟨(R u29 Z1475 29),(R (R Z5317 u20 20) u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6312 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3467,(R Z7108 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4799,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5558 u63 63) u102 102) u127 127),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2575,(R Z6534 u35 35),Z2575,Z2575⟩⟩,⟨⟨Z262,Z4070,Z7500,Z262⟩,⟨Z1116,(R (R Z4978 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u109 Z2116 109),Z5992,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6749 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4312 u20 20) u63 63) u127 127),(R Z7793 u35 35),(R u65 Z434 65)⟩,⟨Z1336,(R Z5194 u20 20),Z1336,Z1336⟩,⟨Z2253,Z6154,Z2253,Z2253⟩,⟨Z3264,Z6868,Z3264,Z3264⟩⟩,⟨⟨Z574,(R (R (R Z4585 u63 63) u100 100) u127 127),Z574,Z574⟩,⟨(R u93 Z1495 93),(R (R (R Z5351 u20 20) u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6350,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3533,(R (R Z7199 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u1 Z91 1)⟩,⟨Z932,(R Z4829 u102 102),Z932,Z932⟩,⟨Z1834,(R (R (R Z5624 u63 63) u102 102) u127 127),Z1834,Z1834⟩,⟨Z2628,(R Z6574 u35 35),Z2628,Z2628⟩⟩,⟨⟨(R Z297 u102 102),Z4122,(R Z7636 u88 88),(R Z297 u102 102)⟩,⟨Z1149,(R (R Z5050 u63 63) u127 127),Z1149,Z1149⟩,⟨Z2158,Z6034,Z2158,Z2158⟩,⟨(R u62 Z2953 62),(R (R Z6783 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z483,Z4343,Z483,Z483⟩,⟨(R u27 Z1363 27),(R Z5225 u100 100),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2290 u100 100),Z6206,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3337,(R (R Z6938 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z605,Z4656,Z605,Z605⟩,⟨(R u93 Z1527 93),(R Z5397 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2478,Z6388,Z2478,Z2478⟩,⟨Z3589,(R Z7258 u35 35),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3877,(R (R Z7450 u16 16) u80 80),(R Z162 u20 20)⟩,⟨Z1019,(R (R Z4888 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6614,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z347,Z4170,(R Z7703 u35 35),Z347⟩,⟨(R Z1196 u88 88),(R Z5082 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2184,Z6072,Z2184,Z2184⟩,⟨(R u124 Z3080 124),(R (R Z6820 u35 35) u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z505,Z4426,Z505,Z505⟩,⟨Z1450,(R (R Z5267 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u109 Z2318 109),Z6266,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,(R (R Z7053 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4740,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5436,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2510 113),Z6426,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3656,(R (R Z7306 u16 16) u80 80),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,Z7378,(R u65 Z31 65)⟩,⟨Z767,Z4777,Z767,Z767⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5520 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6482 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z218,Z4023,(R (R Z7472 u16 16) u80 80),Z218⟩,⟨(R u93 Z1077 93),(R (R Z4936 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2043,Z5966,Z2043,Z2043⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6716 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4254 u20 20),(R Z7769 u35 35),(R Z378 u16 16)⟩,⟨Z1316,Z5143,Z1316,Z1316⟩,⟨Z2237,Z6130,Z2237,Z2237⟩,⟨(R u124 Z3101 124),(R Z6853 u35 35),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z556,Z4528,Z556,Z556⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5326 u20 20) u63 63) u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6320 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3493,(R Z7139 u35 35),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R (R Z7416 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z905 u20 20),(R Z4804 u102 102),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1763 u102 102),(R (R Z5580 u63 63) u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2588 49),Z6542,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z270,(R Z4083 u100 100),(R Z7538 u35 35),Z270⟩,⟨Z1121,(R (R Z4990 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2133,Z6000,Z2133,Z2133⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6759,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4316,Z7806,(R u65 Z447 65)⟩,⟨Z1347,(R Z5203 u20 20),Z1347,Z1347⟩,⟨(R Z2265 u60 60),Z6165,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3309 124),Z6875,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z581,(R Z4595 u102 102),Z581,Z581⟩,⟨(R u93 Z1499 93),(R Z5367 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2456,Z6360,Z2456,Z2456⟩,⟨Z3545,Z7205,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R (R Z7436 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u27 Z953 27),(R Z4849 u100 100),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1838,(R (R Z5642 u63 63) u127 127),Z1838,Z1838⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6582 u35 35),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z308,Z4146,(R (R Z7653 u35 35) u88 88),Z308⟩,⟨Z1155,Z5062,Z1155,Z1155⟩,⟨Z2162,Z6046,Z2162,Z2162⟩,⟨(R u124 Z2975 124),(R (R Z6787 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z491,(R (R Z4367 u63 63) u127 127),Z491,Z491⟩,⟨(R u27 Z1380 27),(R (R Z5234 u63 63) u127 127),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u45 Z2301 45),Z6220,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3353,(R (R Z6945 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4672 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1532 93),(R (R (R Z5407 u20 20) u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2485 u80 80),Z6396,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3613,Z7277,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3974,(R (R (R Z7454 u16 16) u35 35) u80 80),(R Z167 u20 20)⟩,⟨Z1029,Z4907,Z1029,Z1029⟩,⟨Z1948,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z1948,Z1948⟩,⟨(R u113 Z2720 113),Z6630,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4194,(R Z7733 u35 35),(R Z351 u103 103)⟩,⟨Z1203,Z5089,Z1203,Z1203⟩,⟨Z2188,Z6080,Z2188,Z2188⟩,⟨(R u124 Z3085 124),Z6829,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z509,(R Z4435 u102 102),Z509,Z509⟩,⟨(R u124 Z1454 124),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2322 109),Z6282,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3439,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3439,Z3439⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4750 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1624,Z5458,Z1624,Z1624⟩,⟨(R u113 Z2514 113),Z6434,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3675,(R (R Z7334 u35 35) u88 88),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35873 ok35873)
